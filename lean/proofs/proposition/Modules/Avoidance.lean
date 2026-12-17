import Target

open private zhaoContainsClassical231 from Target

def zhaoBad231 (word : List ℕ) : Prop :=
  ∃ a b c, [a, b, c].Sublist word ∧ a < b ∧ c < a

def zhaoAvoid231 (word : List ℕ) : Prop := ¬ zhaoBad231 word

theorem zhaoAfter_eq (a : ℕ) (word : List ℕ) :
    (word.tails.any fun
      | [] => false
      | b :: afterB => decide (a < b) && afterB.any (fun c => decide (c < a))) = true ↔
      ∃ b c, [b, c].Sublist word ∧ a < b ∧ c < a := by
  induction word with
  | nil => simp [List.tails]
  | cons b word ih =>
    rw [List.tails_cons, List.any_cons, Bool.or_eq_true, ih]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.sublist_cons_iff, List.cons.injEq]
    constructor <;> aesop

theorem zhaoContains_iff (word : List ℕ) :
    zhaoContainsClassical231 word = true ↔ zhaoBad231 word := by
  unfold zhaoContainsClassical231
  induction word with
  | nil => simp [List.tails, zhaoBad231]
  | cons a word ih =>
    rw [List.tails_cons, List.any_cons, Bool.or_eq_true, ih]
    change ((word.tails.any fun
      | [] => false
      | b :: bs => decide (a < b) && bs.any (fun c => decide (c < a))) = true ∨
        zhaoBad231 word) ↔ zhaoBad231 (a :: word)
    rw [zhaoAfter_eq]
    simp only [zhaoBad231, List.sublist_cons_iff, List.cons.injEq]
    constructor <;> aesop

theorem zhaoContains_false_iff (word : List ℕ) :
    zhaoContainsClassical231 word = false ↔ zhaoAvoid231 word := by
  rw [Bool.eq_false_iff]
  exact not_congr (zhaoContains_iff word)

theorem zhaoAvoid_sublist {xs ys : List ℕ} (h : xs.Sublist ys) (ha : zhaoAvoid231 ys) :
    zhaoAvoid231 xs := fun ⟨a,b,c, hs, ab, ca⟩ => ha ⟨a,b,c,hs.trans h,ab,ca⟩

theorem zhaoBad_map {f : ℕ → ℕ} (hf : StrictMono f) (l : List ℕ) :
    zhaoBad231 (l.map f) ↔ zhaoBad231 l := by
  constructor
  · rintro ⟨a,b,c,h,ab,ca⟩
    obtain ⟨sub, hs, eq⟩ := List.sublist_map_iff.mp h
    obtain ⟨x,y,z, rfl, rfl, rfl, rfl⟩ : ∃ x y z, sub = [x,y,z] ∧ a = f x ∧ b = f y ∧ c = f z := by
      rcases sub with (_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, ws⟩⟩⟩⟩) <;> simp_all
    exact ⟨x,y,z,hs,(hf.lt_iff_lt).mp ab,(hf.lt_iff_lt).mp ca⟩
  · rintro ⟨a,b,c,h,ab,ca⟩
    exact ⟨f a,f b,f c,h.map f,hf ab,hf ca⟩
