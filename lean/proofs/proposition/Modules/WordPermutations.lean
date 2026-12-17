import StackTrace

open Function Equiv
open private zhaoStackSort from Target

abbrev ZhaoWords (n : ℕ) := {l : List ℕ // l.Perm (List.range n)}

theorem zhaoOfFn_perm (n : ℕ) (p : Perm (Fin n)) :
    (List.ofFn (fun i => (p i).val)).Perm (List.range n) := by
  have hi : Injective (fun i => (p i).val) := Fin.val_injective.comp p.injective
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hi) List.nodup_range).mpr
  intro a
  rw [List.mem_ofFn, List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact (p i).isLt
  · intro h
    obtain ⟨i,hi⟩ := p.surjective ⟨a,h⟩
    exact ⟨i,congrArg Fin.val hi⟩

noncomputable def zhaoWordEquiv (n : ℕ) : Perm (Fin n) ≃ ZhaoWords n :=
  Equiv.ofBijective (fun p => ⟨_, zhaoOfFn_perm n p⟩) (by
    constructor
    · intro a b h
      ext i
      exact congrFun (List.ofFn_inj.mp (congrArg Subtype.val h)) i
    · rintro ⟨word, hperm⟩
      have size : word.length = n := by simpa using hperm.length_eq
      have nodup := hperm.nodup_iff.mpr List.nodup_range
      let get (i : Fin n) : Fin n :=
        ⟨word.get (Fin.cast size.symm i), List.mem_range.mp
          (hperm.mem_iff.mp (List.getElem_mem (by simp [size])))⟩
      have getInj : Injective get := by
        intro i j h
        apply Fin.ext
        apply nodup.eq_of_getElem_eq (i := i.val) (j := j.val)
          (by rw [size]; exact i.isLt) (by rw [size]; exact j.isLt)
        exact congrArg Fin.val h
      let p := Equiv.ofBijective get ⟨getInj, Finite.surjective_of_injective getInj⟩
      refine ⟨p, Subtype.ext ?_⟩
      refine List.ext_get (by simp [size]) (fun i hi hj => ?_)
      rw [List.get_ofFn]
      rfl)

theorem zhaoStack_word_perm (input : List ℕ) (distinct : input.Nodup) :
    (zhaoStackSort input []).Perm input := by
  let s : ZhaoState := ⟨input, [], []⟩
  obtain ⟨out, trace⟩ := zhaoTerminal_exists s
  have initial : s.content.Nodup := by simpa [s,ZhaoState.content] using distinct
  have sorted := zhaoTrace_result trace initial
  have result : zhaoStackSort input [] = out.reverse := by
    simpa [s,ZhaoState.result,zhaoStackSort] using sorted.1
  have hperm : input.Perm out := by simpa [s,ZhaoState.content] using sorted.2
  rw [result]
  exact (List.reverse_perm _).trans hperm.symm

noncomputable def zhaoStackWordEquiv (n : ℕ) : Perm (ZhaoWords n) := by
  let f : ZhaoWords n → ZhaoWords n := fun x =>
    ⟨zhaoStackSort x.val [], (zhaoStack_word_perm x.val (x.prop.nodup_iff.mpr List.nodup_range)).trans x.prop⟩
  have hinj : Injective f := by
    intro a b h
    have ha := zhaoStack_reverse_inverse a.val (a.prop.nodup_iff.mpr List.nodup_range)
    have hb := zhaoStack_reverse_inverse b.val (b.prop.nodup_iff.mpr List.nodup_range)
    have he : zhaoStackSort a.val [] = zhaoStackSort b.val [] := congrArg Subtype.val h
    rw [he,hb] at ha
    exact Subtype.ext (List.reverse_inj.mp ha.symm)
  letI : Finite (ZhaoWords n) := Finite.of_equiv _ (zhaoWordEquiv n)
  exact Equiv.ofBijective f ⟨hinj, Finite.surjective_of_injective hinj⟩
