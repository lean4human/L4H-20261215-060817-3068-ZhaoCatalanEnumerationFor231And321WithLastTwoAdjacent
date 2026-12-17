import StackMoves

open private zhaoBlocksPush zhaoPush zhaoStackSort from Target

abbrev ZhaoTrace := Relation.ReflTransGen ZhaoMove

def ZhaoState.content (s : ZhaoState) : List ℕ :=
  s.input ++ s.stack ++ s.emitted

def ZhaoState.result (s : ZhaoState) : List ℕ :=
  s.emitted.reverse ++ zhaoStackSort s.input s.stack

def ZhaoState.measure (s : ZhaoState) : ℕ :=
  2 * s.input.length + s.stack.length

theorem ZhaoMove.measure_lt {s t : ZhaoState} (h : ZhaoMove s t) : t.measure < s.measure := by
  cases h <;> simp [ZhaoState.measure] <;> omega

theorem zhaoTerminal_exists (s : ZhaoState) : ∃ out, ZhaoTrace s ⟨[], [], out⟩ := by
  by_cases h : ∃ t, ZhaoMove s t
  · obtain ⟨t, ht⟩ := h
    obtain ⟨out, endTrace⟩ := zhaoTerminal_exists t
    exact ⟨out, endTrace.head ht⟩
  · obtain ⟨input, stack, out⟩ := s
    cases input with
    | nil =>
      cases stack with
      | nil => exact ⟨out, Relation.ReflTransGen.refl⟩
      | cons y ys => exact (h ⟨_, ZhaoMove.drain y ys out⟩).elim
    | cons x xs =>
      by_cases guard : zhaoClassicalGuard x stack
      · cases stack with
        | nil => exact guard.elim
        | cons y ys => exact (h ⟨_, ZhaoMove.pop x y xs ys out guard⟩).elim
      · exact (h ⟨_, ZhaoMove.push x xs stack out guard⟩).elim
termination_by s.measure
decreasing_by exact ZhaoMove.measure_lt ht

theorem zhaoTrace_reverse {s t : ZhaoState} (trace : ZhaoTrace s t)
    (ready : s.ready) : t.ready ∧ ZhaoTrace t.flip s.flip := by
  induction trace with
  | refl => exact ⟨ready, Relation.ReflTransGen.refl⟩
  | tail trace move ih => exact ⟨move.ready ih.1, ih.2.head (move.reverse ih.1)⟩

theorem zhaoMove_content {s t : ZhaoState} (move : ZhaoMove s t) :
    s.content.Perm t.content := by
  cases move with
  | push x xs stack out _ =>
    simpa only [ZhaoState.content, List.cons_append, List.append_assoc] using
      (List.perm_middle.symm : (x :: (xs ++ (stack ++ out))).Perm (xs ++ x :: (stack ++ out)))
  | pop x y xs stack out _ =>
    simp only [ZhaoState.content, List.cons_append, List.append_assoc]
    exact List.Perm.cons _ ((List.perm_middle.symm : (y :: (stack ++ out)).Perm
      (stack ++ y :: out)).append_left xs)
  | drain y stack out =>
    simpa only [ZhaoState.content, List.nil_append, List.cons_append] using
      (List.perm_middle.symm : (y :: (stack ++ out)).Perm (stack ++ y :: out))

theorem zhaoMove_result {s t : ZhaoState} (move : ZhaoMove s t) (distinct : s.content.Nodup) :
    s.result = t.result := by
  cases move with
  | push x xs stack out guard =>
    have hn : x ∉ stack := by
      simp only [ZhaoState.content, List.cons_append, List.append_assoc, List.nodup_cons,
        List.mem_append, not_or] at distinct
      exact distinct.1.2.1
    have hallow : zhaoBlocksPush x stack = false :=
      Bool.eq_false_iff.mpr (fun h => guard ((zhaoAdjacent_iff_classical x stack hn).mp h))
    cases stack with
    | nil => simp [ZhaoState.result, zhaoStackSort, zhaoPush]
    | cons y ys => simp [ZhaoState.result, zhaoStackSort, zhaoPush, hallow]
  | pop x y xs stack out guard =>
    have hn : x ∉ y :: stack := by
      simp only [ZhaoState.content, List.cons_append, List.append_assoc, List.nodup_cons,
        List.mem_append, not_or] at distinct
      intro hx
      apply distinct.1.2
      rcases List.mem_cons.mp hx with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (List.mem_append_left _ h))
    have hblock : zhaoBlocksPush x (y :: stack) = true :=
      (zhaoAdjacent_iff_classical x (y :: stack) hn).mpr guard
    obtain ⟨st, pop⟩ := zhaoPush x stack
    simp [ZhaoState.result, zhaoStackSort, zhaoPush, List.append_assoc, *]
  | drain y stack out => simp [ZhaoState.result, zhaoStackSort, List.append_assoc]

theorem zhaoTrace_result {s t : ZhaoState} (trace : ZhaoTrace s t) (distinct : s.content.Nodup) :
    s.result = t.result ∧ s.content.Perm t.content := by
  induction trace with
  | refl => exact ⟨rfl, List.Perm.refl _⟩
  | tail trace move ih =>
    exact ⟨ih.1.trans (zhaoMove_result move (ih.2.nodup_iff.mp distinct)),
      ih.2.trans (zhaoMove_content move)⟩

theorem zhaoStack_reverse_inverse (input : List ℕ) (distinct : input.Nodup) :
    zhaoStackSort ((zhaoStackSort input []).reverse) [] = input.reverse := by
  let s : ZhaoState := ⟨input, [], []⟩
  obtain ⟨out, trace⟩ := zhaoTerminal_exists s
  have initialDistinct : s.content.Nodup := by simpa [s, ZhaoState.content] using distinct
  have sorted := zhaoTrace_result trace initialDistinct
  have reverseTrace := (zhaoTrace_reverse trace (zhaoReady_initial input)).2
  have outDistinct : out.Nodup := by
    simpa [s, ZhaoState.content] using sorted.2.nodup_iff.mp initialDistinct
  have converse := zhaoTrace_result reverseTrace (by simpa [ZhaoState.flip, ZhaoState.content]
    using outDistinct)
  have hf : zhaoStackSort input [] = out.reverse := by simpa [s, ZhaoState.result, zhaoStackSort]
    using sorted.1
  have hb : zhaoStackSort out [] = input.reverse := by
    simpa [s, ZhaoState.flip, ZhaoState.result, zhaoStackSort] using converse.1
  simpa [hf] using hb
