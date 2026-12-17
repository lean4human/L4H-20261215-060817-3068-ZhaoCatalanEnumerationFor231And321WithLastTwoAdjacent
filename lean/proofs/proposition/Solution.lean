import Target
import WordPermutations
import TreeWordUnique

open private zhaoContainsClassical231 zhaoStackSort from Target

noncomputable def zhaoTreeAvoidEquiv (n : ℕ) :
    {t : BinaryTree Unit // t ∈ BinaryTree.treesOfNumNodesEq n} ≃
      {w : ZhaoWords n // zhaoAvoid231 w.val} := by
  let encode (t : {t : BinaryTree Unit // t ∈ BinaryTree.treesOfNumNodesEq n}) :
      {w : ZhaoWords n // zhaoAvoid231 w.val} :=
    ⟨⟨zhaoTreeWord 0 t.val, by
      have ht := BinaryTree.mem_treesOfNumNodesEq.mp t.prop
      simpa only [ht, List.range_eq_range'] using zhaoTreeWord_perm t.val 0⟩,
      zhaoTreeWord_avoid t.val 0⟩
  refine Equiv.ofBijective encode ⟨?_, ?_⟩
  · intro t u h
    apply Subtype.ext
    exact zhaoTreeWord_injective 0 (congrArg (fun w => w.val.val) h)
  · rintro ⟨⟨word,hperm⟩, avoid⟩
    have hrange : word.Perm (List.range' 0 n) := by simpa only [List.range_eq_range'] using hperm
    obtain ⟨tree, size, code⟩ := zhaoTreeWord_exists n 0 word hrange avoid
    exact ⟨⟨tree,BinaryTree.mem_treesOfNumNodesEq.mpr size⟩, Subtype.ext (Subtype.ext code)⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n _
  let inputs := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p =>
    zhaoContainsClassical231 (zhaoStackSort (List.ofFn (fun i => (p i).val)) []) = false)
  let e : Equiv.Perm (Fin n) ≃ ZhaoWords n := (zhaoWordEquiv n).trans (zhaoStackWordEquiv n)
  let restricted : {p // p ∈ inputs} ≃ {w : ZhaoWords n // zhaoAvoid231 w.val} :=
    Equiv.subtypeEquiv e (fun p => by
      rw [show p ∈ inputs ↔
        zhaoContainsClassical231 (zhaoStackSort (List.ofFn (fun i => (p i).val)) []) = false by
          simp [inputs]]
      exact zhaoContains_false_iff _)
  have hc := Nat.card_congr (restricted.trans (zhaoTreeAvoidEquiv n).symm)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe, BinaryTree.treesOfNumNodesEq_card_eq_catalan] at hc
  exact hc
