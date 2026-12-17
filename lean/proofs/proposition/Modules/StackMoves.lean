import CrossingGuard

structure ZhaoState where
  input : List ℕ
  stack : List ℕ
  emitted : List ℕ

def ZhaoState.flip (s : ZhaoState) : ZhaoState :=
  ⟨s.emitted, s.stack, s.input⟩

def ZhaoState.legal : List ℕ → Prop
  | [] => True
  | x :: l => ¬ zhaoClassicalGuard x l ∧ ZhaoState.legal l

def ZhaoState.ready (s : ZhaoState) : Prop :=
  ZhaoState.legal s.stack ∧
    ∀ x rest y previous, s.input = x :: rest → s.emitted = y :: previous →
      zhaoClassicalGuard y s.stack ∨ zhaoClassicalGuard x (y :: s.stack)

inductive ZhaoMove : ZhaoState → ZhaoState → Prop
  | push (x : ℕ) (xs stack out : List ℕ) (h : ¬ zhaoClassicalGuard x stack) :
      ZhaoMove ⟨x :: xs, stack, out⟩ ⟨xs, x :: stack, out⟩
  | pop (x y : ℕ) (xs stack out : List ℕ) (h : zhaoClassicalGuard x (y :: stack)) :
      ZhaoMove ⟨x :: xs, y :: stack, out⟩ ⟨x :: xs, stack, y :: out⟩
  | drain (y : ℕ) (stack out : List ℕ) :
      ZhaoMove ⟨[], y :: stack, out⟩ ⟨[], stack, y :: out⟩

theorem zhaoReady_initial (input : List ℕ) : ZhaoState.ready ⟨input, [], []⟩ := by
  refine ⟨trivial, ?_⟩
  intro x xs y ys _ h
  cases h

theorem zhaoReady_push_guard (x y : ℕ) (xs stack out : List ℕ)
    (ready : ZhaoState.ready ⟨x :: xs, stack, y :: out⟩)
    (legal : ¬ zhaoClassicalGuard x stack) : zhaoClassicalGuard y (x :: stack) := by
  rcases ready.2 x xs y out rfl rfl with hc | hc
  · exact zhaoClassicalGuard_cons hc x
  · exact zhaoClassicalGuard_swap hc legal

theorem ZhaoMove.ready {s t : ZhaoState} (move : ZhaoMove s t)
    (ready : ZhaoState.ready s) : ZhaoState.ready t := by
  cases move with
  | push x xs stack out legal =>
    refine ⟨⟨legal, ready.1⟩, ?_⟩
    intro z zs y ys hz hy
    cases hy
    exact Or.inl (zhaoReady_push_guard x y xs stack ys ready legal)
  | pop x y xs stack out guard =>
    refine ⟨ready.1.2, ?_⟩
    intro z zs w ws hz hw
    simp only [List.cons.injEq] at hz hw
    obtain ⟨rfl, rfl⟩ := hz
    obtain ⟨rfl, rfl⟩ := hw
    exact Or.inr guard
  | drain y stack out =>
    refine ⟨ready.1.2, ?_⟩
    intro x xs z zs h _
    cases h

theorem ZhaoMove.reverse {s t : ZhaoState} (move : ZhaoMove s t)
    (ready : ZhaoState.ready s) : ZhaoMove t.flip s.flip := by
  cases move with
  | push x xs stack out legal =>
    cases out with
    | nil => exact ZhaoMove.drain x stack xs
    | cons y ys =>
      exact ZhaoMove.pop y x ys stack xs (zhaoReady_push_guard x y xs stack ys ready legal)
  | pop x y xs stack out _ =>
    exact ZhaoMove.push y out stack (x :: xs) ready.1.1
  | drain y stack out =>
    exact ZhaoMove.push y out stack [] ready.1.1
