import Target

open private zhaoBlocksPush from Target

def zhaoClassicalGuard (x : ℕ) : List ℕ → Prop
  | [] => False
  | b :: rest => (∃ c ∈ rest, c < x ∧ c < b) ∨ zhaoClassicalGuard x rest

theorem zhaoAdjacent_recurrence (x b c : ℕ) (l : List ℕ) :
    zhaoBlocksPush x (b :: c :: l) = true ↔
      ((c < x ∧ x < b) ∨ (c < b ∧ b < x)) ∨ zhaoBlocksPush x (c :: l) = true := by
  simp [zhaoBlocksPush, List.zip_cons_cons]

theorem zhaoAdjacent_crossing (x : ℕ) (stack : List ℕ) (hx : x ∉ stack)
    (bound : ℕ) (hbound : bound ≤ x)
    (b : ℕ) (hb : bound ≤ b) (hbx : x ≠ b)
    (hmem : ∃ c ∈ stack, c < bound) : zhaoBlocksPush x (b :: stack) = true := by
  induction stack generalizing b with
  | nil => simp at hmem
  | cons c cs ih =>
    apply (zhaoAdjacent_recurrence x b c cs).mpr
    by_cases hc : c < bound
    · exact Or.inl (by omega)
    · refine Or.inr (ih ?_ c (by omega) ?_ ?_)
      · exact fun h => hx (List.mem_cons_of_mem _ h)
      · exact fun h => hx (by simp [h])
      · rcases hmem with ⟨w, hw, hlt⟩
        rcases List.mem_cons.mp hw with he | htail
        · exact (hc (he ▸ hlt)).elim
        · exact ⟨w, htail, hlt⟩

theorem zhaoAdjacent_iff_classical (x : ℕ) (stack : List ℕ) (hx : x ∉ stack) :
    zhaoBlocksPush x stack = true ↔ zhaoClassicalGuard x stack := by
  induction stack with
  | nil => simp [zhaoBlocksPush, zhaoClassicalGuard]
  | cons b stack ih =>
    have hb : x ≠ b := fun h => hx (by simp [h])
    have htail : x ∉ stack := fun h => hx (List.mem_cons_of_mem _ h)
    rw [zhaoClassicalGuard]
    constructor
    · intro h
      cases stack with
      | nil => simp [zhaoBlocksPush] at h
      | cons c cs =>
        rcases (zhaoAdjacent_recurrence x b c cs).mp h with hp | ht
        · exact Or.inl ⟨c, by simp, by omega⟩
        · exact Or.inr ((ih htail).mp ht)
    · rintro (⟨c, hc, hxlt, hblt⟩ | h)
      · exact zhaoAdjacent_crossing x stack htail (min x b) (min_le_left _ _)
          b (min_le_right _ _) hb ⟨c, hc, lt_min hxlt hblt⟩
      · have ht := (ih htail).mpr h
        cases stack with
        | nil => simp [zhaoBlocksPush] at ht
        | cons c cs => exact (zhaoAdjacent_recurrence x b c cs).mpr (Or.inr ht)

theorem zhaoClassicalGuard_cons {x : ℕ} {l : List ℕ} (h : zhaoClassicalGuard x l) (b : ℕ) :
    zhaoClassicalGuard x (b :: l) := Or.inr h

theorem zhaoClassicalGuard_swap {x y : ℕ} {l : List ℕ}
    (h : zhaoClassicalGuard x (y :: l)) (hbase : ¬ zhaoClassicalGuard x l) :
    zhaoClassicalGuard y (x :: l) := by
  rcases h with ⟨c, hc, hcx, hcy⟩ | h
  · exact Or.inl ⟨c, hc, hcy, hcx⟩
  · exact (hbase h).elim
