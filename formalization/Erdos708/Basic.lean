import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Covering Primitives for Erdős Problem #708

We formalize the Erdős–Surányi interval product problem (`g(n)`) under the standard
"at most" convention, prove reduction from arbitrary integer intervals `Ico x (x + M)`
to positive intervals `Icc (x + 1) (x + M)`, monotonicity, the factorial budget bound `M ≤ k`,
coprime product unions, multiple-counting in intervals of length `M`, and `g(1) ≤ 1`.
-/

namespace Erdos708

open scoped BigOperators

/-- Valid `n`-element input set `A ⊆ ℤ≥2`. -/
def ValidInput (n : ℕ) (A : Finset ℕ) : Prop :=
  A.card = n ∧ ∀ a ∈ A, 2 ≤ a

/-- Positive integer interval `{x + 1, ..., x + M}` of length `M`. -/
def PosInterval (x M : ℕ) : Finset ℕ :=
  Finset.Icc (x + 1) (x + M)

/-- Arbitrary integer interval `[x, x + M)` of `M` consecutive integers. -/
def IntInterval (x : ℤ) (M : ℕ) : Finset ℤ :=
  Finset.Ico x (x + M)

/-- `A` can be product-covered inside `PosInterval x M` using at most `k` integers. -/
def Coverable (A : Finset ℕ) (x M k : ℕ) : Prop :=
  ∃ B ⊆ PosInterval x M, B.card ≤ k ∧ (∏ a ∈ A, a) ∣ ∏ b ∈ B, b

/-- Signed-integer version of `Coverable` on `IntInterval x M`. -/
def CoverableZ (A : Finset ℕ) (x : ℤ) (M k : ℕ) : Prop :=
  ∃ B ⊆ IntInterval x M, B.card ≤ k ∧ (∏ a ∈ A, (a : ℤ)) ∣ ∏ b ∈ B, b

/-- Universal positive-interval upper bound `g_+(n) ≤ k`. -/
def HasPosUpperBound (n k : ℕ) : Prop :=
  ∀ A, ValidInput n A → ∀ hne : A.Nonempty, ∀ x : ℕ, Coverable A x (A.max' hne) k

/-- Universal arbitrary-interval upper bound `g(n) ≤ k`. -/
def HasUpperBound (n k : ℕ) : Prop :=
  ∀ A, ValidInput n A → ∀ hne : A.Nonempty, ∀ x : ℤ, CoverableZ A x (A.max' hne) k

lemma posInterval_pos {x M b : ℕ} (hb : b ∈ PosInterval x M) : 1 ≤ b := by
  simp only [PosInterval, Finset.mem_Icc] at hb
  omega

lemma posInterval_prod_ne_zero {x M : ℕ} {B : Finset ℕ} (hB : B ⊆ PosInterval x M) :
    (∏ b ∈ B, b) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hb => Nat.ne_of_gt (posInterval_pos (hB hb))

lemma validInput_prod_ne_zero {n : ℕ} {A : Finset ℕ} (hA : ValidInput n A) :
    (∏ a ∈ A, a) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun a ha => Nat.ne_of_gt (lt_of_lt_of_le (by omega) (hA.2 a ha))

lemma coverable_mono_len {A : Finset ℕ} {x M M' k : ℕ} (hM : M ≤ M')
    (h : Coverable A x M k) : Coverable A x M' k := by
  rcases h with ⟨B, hBsub, hBcard, hBdvd⟩
  refine ⟨B, fun b hb => ?_, hBcard, hBdvd⟩
  have := hBsub hb
  simp only [PosInterval, Finset.mem_Icc] at this ⊢
  omega

lemma coverable_mono_budget {A : Finset ℕ} {x M k k' : ℕ} (hk : k ≤ k')
    (h : Coverable A x M k) : Coverable A x M k' := by
  rcases h with ⟨B, hBsub, hBcard, hBdvd⟩
  exact ⟨B, hBsub, le_trans hBcard hk, hBdvd⟩

lemma coverableZ_of_coverable_pos {A : Finset ℕ} {M k : ℕ} (hk : 1 ≤ k)
    (hpos : ∀ y : ℕ, Coverable A y M k) (x : ℤ) : CoverableZ A x M k := by
  by_cases hzero : (0 : ℤ) ∈ IntInterval x M
  · refine ⟨{0}, Finset.singleton_subset_iff.mpr hzero, by simpa using hk, ?_⟩
    simp
  · simp only [IntInterval, Finset.mem_Ico, not_and, not_lt] at hzero
    by_cases hx : 0 < x
    · set y : ℕ := (x - 1).toNat
      have hy : x = (y : ℤ) + 1 := by
        dsimp [y]
        omega
      rcases hpos y with ⟨B, hBsub, hBcard, hBdvd⟩
      refine ⟨B.image (fun b : ℕ => (b : ℤ)), ?_, le_trans Finset.card_image_le hBcard, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        have hbI := hBsub hb
        simp only [PosInterval, Finset.mem_Icc] at hbI
        simp only [IntInterval, Finset.mem_Ico]
        omega
      · rw [Finset.prod_image (fun a _ b _ h => Nat.cast_injective h)]
        simpa using Int.natCast_dvd_natCast.mpr hBdvd
    · have hxle : x ≤ 0 := le_of_not_gt hx
      have hxM : x + (M : ℤ) ≤ 0 := hzero hxle
      set y : ℕ := (-(x + M)).toNat
      have hy : x + (M : ℤ) = -(y : ℤ) := by
        dsimp [y]
        omega
      rcases hpos y with ⟨B, hBsub, hBcard, hBdvd⟩
      refine ⟨B.image (fun b : ℕ => -(b : ℤ)), ?_, le_trans Finset.card_image_le hBcard, ?_⟩
      · intro z hz
        rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
        have hbI := hBsub hb
        simp only [PosInterval, Finset.mem_Icc] at hbI
        simp only [IntInterval, Finset.mem_Ico]
        omega
      · have hinj : ∀ a ∈ B, ∀ b ∈ B, (-(a : ℤ) = -(b : ℤ)) → a = b := by
          intro a _ b _ h
          exact Nat.cast_injective (neg_inj.mp h)
        rw [Finset.prod_image hinj, Finset.prod_neg]
        exact dvd_mul_of_dvd_right (by simpa using Int.natCast_dvd_natCast.mpr hBdvd) _

lemma hasUpperBound_of_hasPosUpperBound {n k : ℕ} (hk : 1 ≤ k)
    (h : HasPosUpperBound n k) : HasUpperBound n k := by
  intro A hA hne x
  exact coverableZ_of_coverable_pos hk (h A hA hne) x

lemma coverable_subset {A A' : Finset ℕ} {x M k : ℕ}
    (hsub : A' ⊆ A) (hA : ∀ a ∈ A, 2 ≤ a) (hne' : A'.Nonempty)
    (hmax : A'.max' hne' ≤ M) (hup : HasPosUpperBound A'.card k) :
    Coverable A' x M k := by
  have hvalid : ValidInput A'.card A' := ⟨rfl, fun a ha => hA a (hsub ha)⟩
  exact coverable_mono_len hmax (hup A' hvalid hne' x)

private lemma descFactorial_eq_prod_Icc :
    ∀ k y : ℕ, (y + k).descFactorial k = ∏ b ∈ Finset.Icc (y + 1) (y + k), b
  | 0, y => by simp
  | k + 1, y => by
    have h1 : y + (k + 1) = (y + 1) + k := by omega
    rw [Nat.descFactorial_succ]
    have hsub : y + (k + 1) - k = y + 1 := by omega
    rw [hsub, h1, descFactorial_eq_prod_Icc k (y + 1)]
    have hsplit : Finset.Icc (y + 1) (y + 1 + k) = insert (y + 1) (Finset.Icc (y + 2) (y + 1 + k)) := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnotmem : y + 1 ∉ Finset.Icc (y + 2) (y + 1 + k) := by
      simp only [Finset.mem_Icc]
      omega
    have heq2 : (y + 1) + 1 = y + 2 := by omega
    calc
      (y + 1) * ∏ b ∈ Finset.Icc ((y + 1) + 1) (y + 1 + k), b
          = (y + 1) * ∏ b ∈ Finset.Icc (y + 2) (y + 1 + k), b := by rw [heq2]
      _ = ∏ b ∈ insert (y + 1) (Finset.Icc (y + 2) (y + 1 + k)), b := by
            rw [Finset.prod_insert hnotmem]
      _ = ∏ b ∈ Finset.Icc (y + 1) (y + 1 + k), b := by rw [← hsplit]

private lemma factorial_eq_prod_Icc (M : ℕ) : Nat.factorial M = ∏ i ∈ Finset.Icc 1 M, i := by
  rw [← Nat.descFactorial_self M]
  simpa using descFactorial_eq_prod_Icc M 0

lemma coverable_of_le_budget {A : Finset ℕ} {x M k : ℕ}
    (hvalid : ∀ a ∈ A, 2 ≤ a) (hle : ∀ a ∈ A, a ≤ M) (hMk : M ≤ k) :
    Coverable A x M k := by
  refine ⟨PosInterval x M, Finset.Subset.rfl, ?_, ?_⟩
  · simpa [PosInterval, Nat.card_Icc] using hMk
  · have hsub : A ⊆ Finset.Icc 1 M := fun a ha => by
      simp only [Finset.mem_Icc]
      exact ⟨le_trans (by omega) (hvalid a ha), hle a ha⟩
    have hdvd1 : (∏ a ∈ A, a) ∣ Nat.factorial M := by
      rw [factorial_eq_prod_Icc]
      exact Finset.prod_dvd_prod_of_subset A (Finset.Icc 1 M) (fun i => i) hsub
    have hdvd2 : Nat.factorial M ∣ ∏ b ∈ PosInterval x M, b := by
      rw [PosInterval, ← descFactorial_eq_prod_Icc M x, Nat.descFactorial_eq_factorial_mul_choose]
      exact dvd_mul_right _ _
    exact dvd_trans hdvd1 hdvd2

lemma dvd_prod_union_of_dvd_left {B₁ B₂ : Finset ℕ}
    {d : ℕ} (hd : d ∣ ∏ b ∈ B₁, b) : d ∣ ∏ b ∈ B₁ ∪ B₂, b :=
  dvd_trans hd (Finset.prod_dvd_prod_of_subset B₁ (B₁ ∪ B₂) id Finset.subset_union_left)

lemma coverable_mul_of_coprime {B₁ B₂ : Finset ℕ}
    {H₁ H₂ : ℕ} (hcop : Nat.Coprime H₁ H₂)
    (hd₁ : H₁ ∣ ∏ b ∈ B₁, b) (hd₂ : H₂ ∣ ∏ b ∈ B₂, b) :
    (H₁ * H₂) ∣ ∏ b ∈ B₁ ∪ B₂, b := by
  have hdvd1 : H₁ ∣ ∏ b ∈ B₁ ∪ B₂, b :=
    dvd_trans hd₁ (Finset.prod_dvd_prod_of_subset B₁ (B₁ ∪ B₂) id Finset.subset_union_left)
  have hdvd2 : H₂ ∣ ∏ b ∈ B₁ ∪ B₂, b :=
    dvd_trans hd₂ (Finset.prod_dvd_prod_of_subset B₂ (B₁ ∪ B₂) id Finset.subset_union_right)
  exact hcop.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2

lemma card_multiples_ge (x M d : ℕ) (hd : 1 ≤ d) :
    M / d ≤ ((PosInterval x M).filter (fun y => d ∣ y)).card := by
  let f : ℕ → ℕ := fun i => (x / d + 1 + i) * d
  have hmap : ∀ i ∈ Finset.range (M / d), f i ∈ (PosInterval x M).filter (fun y => d ∣ y) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, PosInterval, Finset.mem_Icc]
    have hxmod : x = d * (x / d) + x % d := (Nat.div_add_mod x d).symm
    have hrem : x % d < d := Nat.mod_lt x hd
    have hf : f i = d * (x / d) + d + i * d := by dsimp [f]; ring
    have hlow : x + 1 ≤ f i := by omega
    have hhi1 : d * (x / d) ≤ x := Nat.mul_div_le x d
    have hhi2 : (i + 1) * d ≤ (M / d) * d := Nat.mul_le_mul_right d hi
    have hhi3 : (M / d) * d ≤ M := Nat.div_mul_le_self M d
    have hf2 : f i = d * (x / d) + (i + 1) * d := by dsimp [f]; ring
    have hhigh : f i ≤ x + M := by omega
    exact ⟨⟨hlow, hhigh⟩, ⟨x / d + 1 + i, by dsimp [f]; ring⟩⟩
  have hinj : ∀ a ∈ Finset.range (M / d), ∀ b ∈ Finset.range (M / d), f a = f b → a = b := by
    intro a _ b _ hab
    have := mul_right_cancel₀ (Nat.ne_of_gt hd) hab
    omega
  calc
    M / d = (Finset.range (M / d)).card := (Finset.card_range _).symm
    _ ≤ ((PosInterval x M).filter (fun y => d ∣ y)).card :=
      Finset.card_le_card_of_injOn f hmap hinj

lemma exists_fresh_multiple {x M d : ℕ} {B : Finset ℕ}
    (hd : 1 ≤ d) (hcard : B.card < M / d) :
    ∃ y ∈ PosInterval x M, y ∉ B ∧ d ∣ y := by
  by_contra hnone
  push Not at hnone
  have hsub : (PosInterval x M).filter (fun y => d ∣ y) ⊆ B := by
    intro y hy
    rw [Finset.mem_filter] at hy
    by_contra hyB
    exact hnone y hy.1 hyB hy.2
  have := le_trans (card_multiples_ge x M d hd) (Finset.card_le_card hsub)
  omega

lemma exists_fresh_multiple_of_mul_le {x M d : ℕ} {B : Finset ℕ}
    (hd : 1 ≤ d) (hmul : d * (B.card + 1) ≤ M) :
    ∃ y ∈ PosInterval x M, y ∉ B ∧ d ∣ y :=
  exists_fresh_multiple hd ((Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using hmul))

theorem hasPosUpperBound_one : HasPosUpperBound 1 1 := by
  intro A hvalid hne x
  obtain ⟨a, haA⟩ := hne
  have hcard1 : A.card = 1 := hvalid.1
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard1
  have haeq : a = b := Finset.mem_singleton.mp haA
  subst haeq
  rw [Finset.max'_singleton]
  have hd : 1 ≤ a := le_trans (by omega) (hvalid.2 a (Finset.mem_singleton_self a))
  obtain ⟨y, hyI, _, hdy⟩ := exists_fresh_multiple (x := x) (M := a) (B := ∅) hd
    (by rw [Finset.card_empty, Nat.div_self hd]; omega)
  refine ⟨{y}, Finset.singleton_subset_iff.mpr hyI, by simp, ?_⟩
  simpa using hdy

end Erdos708
