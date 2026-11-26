import Erdos708.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Explicit Lower-Bound Witness (`g(7) ≥ 9`)

We machine-check without any external axioms or `native_decide` that
`A = {34, 221, 289, 299, 323, 391, 437}` on the interval `I = [96361, 96797]`
cannot be covered by 8 positions, can be covered by 9 explicit positions, and
that `g(7) = 9` is impossible under literal exact-equality (`|B| = 9`) via `{2..8}`.
-/

namespace Erdos708

open scoped BigOperators

/-- Explicit 5-digit seven-element witness with `max = 437`. -/
def witnessA : Finset ℕ := {34, 221, 289, 299, 323, 391, 437}

/-- Center element `T = 13 * 17 * 19 * 23 = 96577` inside `[96361, 96797]`. -/
def witnessT : ℕ := 96577

/-- Offsets from `witnessT` forming an explicit 9-position cover. -/
def witnessB : Finset ℕ :=
  {96577, 96590, 96596, 96554, 96600, 96526, 96560, 96594, 96611}

lemma witness_valid : ValidInput 7 witnessA := by
  dsimp [ValidInput]
  decide

lemma witness_nonempty : witnessA.Nonempty := by
  decide

lemma witness_max : witnessA.max' witness_nonempty = 437 := by
  decide

lemma witness_prod : ∏ a ∈ witnessA, a = 2 * 13 ^ 2 * 17 ^ 6 * 19 ^ 2 * 23 ^ 3 := by
  decide

private lemma no_multiple_near_T {y k : ℕ} (hy : y ∈ PosInterval 96360 437)
    (hne : y ≠ 96577) (hk : 221 ≤ k) (hkT : k ∣ 96577) : ¬ k ∣ y := by
  intro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := hkT
  simp only [PosInterval, Finset.mem_Icc] at hy
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hmul : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k hlt
    have hadd : k * (a + 1) = k * a + k := by ring
    omega
  · exact hne (by omega)
  · have hmul : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hgt
    have hadd : k * (b + 1) = k * b + k := by ring
    omega

private lemma no_pair_divides {p q y : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q)
    (hy : y ∈ PosInterval 96360 437) (hne : y ≠ 96577)
    (hle : 221 ≤ p * q) (hdvd : p * q ∣ 96577) : ¬ (p ∣ y ∧ q ∣ y) := by
  intro ⟨hpy, hqy⟩
  have hmul : p * q ∣ y := ((Nat.coprime_primes hp hq).mpr hpq).mul_dvd_of_dvd_of_dvd hpy hqy
  exact no_multiple_near_T hy hne hle hdvd hmul

private lemma factor_le_of_not_pow_dvd {p y c : ℕ} (hp : Nat.Prime p) (hy : y ≠ 0)
    (hnd : ¬ p ^ (c + 1) ∣ y) : y.factorization p ≤ c := by
  by_contra hgt
  exact hnd ((hp.pow_dvd_iff_le_factorization hy).mpr (by omega))

private lemma no_529_in_interval {y : ℕ} (hy : y ∈ PosInterval 96360 437) : ¬ 23 ^ 2 ∣ y := by
  intro ⟨a, ha⟩
  simp only [PosInterval, Finset.mem_Icc] at hy
  omega

private lemma only_96526_div_289 {y : ℕ} (hy : y ∈ PosInterval 96360 437)
    (hne : y ≠ 96526) : ¬ 17 ^ 2 ∣ y := by
  intro ⟨a, ha⟩
  simp only [PosInterval, Finset.mem_Icc] at hy
  omega

private lemma sum_factorization_erase_eq {B : Finset ℕ} {p : ℕ} (hBne : ∀ b ∈ B, b ≠ 0) :
    (∏ b ∈ B, b).factorization p =
      (if 96577 ∈ B then (96577 : ℕ).factorization p else 0) +
        ∑ b ∈ (B.erase 96577).filter (fun y => p ∣ y), b.factorization p := by
  let B' := B.erase 96577
  have hprod : (∏ b ∈ B, b).factorization p = ∑ b ∈ B, b.factorization p := by
    rw [Nat.factorization_prod hBne, Finset.sum_apply']
  have hsplit : ∑ b ∈ B, b.factorization p =
      (if 96577 ∈ B then (96577 : ℕ).factorization p else 0) + ∑ b ∈ B', b.factorization p := by
    by_cases hmem : 96577 ∈ B
    · simp [hmem, B', ← Finset.add_sum_erase B (fun b => b.factorization p) hmem]
    · simp [hmem, B']
  have hfilter : ∑ b ∈ B', b.factorization p =
      ∑ b ∈ B'.filter (fun y => p ∣ y), b.factorization p := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hbf
    rw [Finset.mem_filter] at hbf
    exact Nat.factorization_eq_zero_of_not_dvd (fun h => hbf ⟨hb, h⟩)
  dsimp only [B'] at hsplit hfilter
  omega

private lemma prod_dvd_target_exp {B : Finset ℕ} {p e : ℕ}
    (hBpos : ∀ b ∈ B, 1 ≤ b) (hdvd : ∏ a ∈ witnessA, a ∣ ∏ b ∈ B, b)
    (he : e ≤ (∏ a ∈ witnessA, a).factorization p) :
    e ≤ (∏ b ∈ B, b).factorization p := by
  have hAne : (∏ a ∈ witnessA, a) ≠ 0 := validInput_prod_ne_zero witness_valid
  have hBne : (∏ b ∈ B, b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb => Nat.ne_of_gt (hBpos b hb)
  have hle := (Nat.factorization_le_iff_dvd hAne hBne).mpr hdvd p
  omega

theorem witness_not_coverable_8 : ¬ Coverable witnessA 96360 437 8 := by
  intro ⟨B, hBsub, hBcard, hBdvd⟩
  have hBpos : ∀ b ∈ B, 1 ≤ b := fun b hb => posInterval_pos (hBsub hb)
  have hBne : ∀ b ∈ B, b ≠ 0 := fun b hb => Nat.ne_of_gt (hBpos b hb)
  let B' := B.erase 96577
  let S13 := B'.filter (fun y => 13 ∣ y)
  let S17 := B'.filter (fun y => 17 ∣ y)
  let S19 := B'.filter (fun y => 19 ∣ y)
  let S23 := B'.filter (fun y => 23 ∣ y)
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hp23 : Nat.Prime 23 := by decide
  have hdisj : ∀ p q, Nat.Prime p → Nat.Prime q → p ≠ q → 221 ≤ p * q → p * q ∣ 96577 →
      Disjoint (B'.filter (fun y => p ∣ y)) (B'.filter (fun y => q ∣ y)) := by
    intro p q hp hq hpq hle hdvd
    rw [Finset.disjoint_left]
    intro y hyp hyq
    rw [Finset.mem_filter] at hyp hyq
    have hyB : y ∈ B := Finset.mem_of_mem_erase hyp.1
    have hyne : y ≠ 96577 := Finset.ne_of_mem_erase hyp.1
    exact no_pair_divides hp hq hpq (hBsub hyB) hyne hle hdvd ⟨hyp.2, hyq.2⟩
  have d13_17 : Disjoint S13 S17 := hdisj 13 17 hp13 hp17 (by omega) (by decide) (by decide)
  have d13_19 : Disjoint S13 S19 := hdisj 13 19 hp13 hp19 (by omega) (by decide) (by decide)
  have d13_23 : Disjoint S13 S23 := hdisj 13 23 hp13 hp23 (by omega) (by decide) (by decide)
  have d17_19 : Disjoint S17 S19 := hdisj 17 19 hp17 hp19 (by omega) (by decide) (by decide)
  have d17_23 : Disjoint S17 S23 := hdisj 17 23 hp17 hp23 (by omega) (by decide) (by decide)
  have d19_23 : Disjoint S19 S23 := hdisj 19 23 hp19 hp23 (by omega) (by decide) (by decide)
  have hunion : S13 ∪ (S17 ∪ (S19 ∪ S23)) ⊆ B' := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_filter, S13, S17, S19, S23] at hy
    rcases hy with hy | hy | hy | hy <;> exact hy.1
  have hsum_card : S13.card + S17.card + S19.card + S23.card ≤ B'.card := by
    have h1 : (S19 ∪ S23).card = S19.card + S23.card := Finset.card_union_of_disjoint d19_23
    have h2 : (S17 ∪ (S19 ∪ S23)).card = S17.card + (S19 ∪ S23).card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨d17_19, d17_23⟩)
    have h3 : (S13 ∪ (S17 ∪ (S19 ∪ S23))).card = S13.card + (S17 ∪ (S19 ∪ S23)).card :=
      Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
        ⟨d13_17, Finset.disjoint_union_right.mpr ⟨d13_19, d13_23⟩⟩)
    have hle := Finset.card_le_card hunion
    omega
  have h13 : 1 ≤ S13.card := by
    have hT13 : (96577 : ℕ).factorization 13 ≤ 1 :=
      factor_le_of_not_pow_dvd hp13 (by decide) (by decide)
    have hw13 : 2 ≤ (∏ a ∈ witnessA, a).factorization 13 :=
      (hp13.pow_dvd_iff_le_factorization (validInput_prod_ne_zero witness_valid)).mp (by decide)
    have hprod := prod_dvd_target_exp hBpos hBdvd hw13
    rw [sum_factorization_erase_eq hBne] at hprod
    by_contra hlt
    have hempty : (B.erase 96577).filter (fun y => 13 ∣ y) = ∅ :=
      Finset.card_eq_zero.mp (by dsimp [S13, B'] at hlt; omega)
    rw [hempty] at hprod
    simp only [Finset.sum_empty, add_zero] at hprod
    split_ifs at hprod <;> omega
  have h19 : 1 ≤ S19.card := by
    have hT19 : (96577 : ℕ).factorization 19 ≤ 1 :=
      factor_le_of_not_pow_dvd hp19 (by decide) (by decide)
    have hw19 : 2 ≤ (∏ a ∈ witnessA, a).factorization 19 :=
      (hp19.pow_dvd_iff_le_factorization (validInput_prod_ne_zero witness_valid)).mp (by decide)
    have hprod := prod_dvd_target_exp hBpos hBdvd hw19
    rw [sum_factorization_erase_eq hBne] at hprod
    by_contra hlt
    have hempty : (B.erase 96577).filter (fun y => 19 ∣ y) = ∅ :=
      Finset.card_eq_zero.mp (by dsimp [S19, B'] at hlt; omega)
    rw [hempty] at hprod
    simp only [Finset.sum_empty, add_zero] at hprod
    split_ifs at hprod <;> omega
  have hsum23 : ∑ b ∈ S23, b.factorization 23 ≤ S23.card := by
    calc
      ∑ b ∈ S23, b.factorization 23 ≤ ∑ _b ∈ S23, 1 := by
        apply Finset.sum_le_sum
        intro b hb
        rw [Finset.mem_filter] at hb
        exact factor_le_of_not_pow_dvd hp23 (hBne b (Finset.mem_of_mem_erase hb.1))
          (no_529_in_interval (hBsub (Finset.mem_of_mem_erase hb.1)))
      _ = S23.card := by simp
  have hsum17 : ∑ b ∈ S17, b.factorization 17 ≤ S17.card + 1 := by
    have hf : ∀ b ∈ S17, b.factorization 17 ≤ 1 + if b = 96526 then 1 else 0 := by
      intro b hb
      rw [Finset.mem_filter] at hb
      by_cases hb9 : b = 96526
      · subst hb9
        have h2 : (96526 : ℕ).factorization 17 ≤ 2 :=
          factor_le_of_not_pow_dvd hp17 (by decide) (by decide)
        simp only [↓reduceIte]
        omega
      · simp only [hb9, ↓reduceIte, add_zero]
        exact factor_le_of_not_pow_dvd hp17 (hBne b (Finset.mem_of_mem_erase hb.1))
          (only_96526_div_289 (hBsub (Finset.mem_of_mem_erase hb.1)) hb9)
    have h1 := Finset.sum_le_sum hf
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ b ∈ S17, (if b = 96526 then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> omega
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    omega
  have hT23 : (96577 : ℕ).factorization 23 ≤ 1 :=
    factor_le_of_not_pow_dvd hp23 (by decide) (by decide)
  have hw23 : 3 ≤ (∏ a ∈ witnessA, a).factorization 23 :=
    (hp23.pow_dvd_iff_le_factorization (validInput_prod_ne_zero witness_valid)).mp (by decide)
  have hprod23 := prod_dvd_target_exp hBpos hBdvd hw23
  rw [sum_factorization_erase_eq hBne] at hprod23
  change 3 ≤ (if 96577 ∈ B then (96577 : ℕ).factorization 23 else 0) +
    ∑ b ∈ S23, b.factorization 23 at hprod23
  have hT17 : (96577 : ℕ).factorization 17 ≤ 1 :=
    factor_le_of_not_pow_dvd hp17 (by decide) (by decide)
  have hw17 : 6 ≤ (∏ a ∈ witnessA, a).factorization 17 :=
    (hp17.pow_dvd_iff_le_factorization (validInput_prod_ne_zero witness_valid)).mp (by decide)
  have hprod17 := prod_dvd_target_exp hBpos hBdvd hw17
  rw [sum_factorization_erase_eq hBne] at hprod17
  change 6 ≤ (if 96577 ∈ B then (96577 : ℕ).factorization 17 else 0) +
    ∑ b ∈ S17, b.factorization 17 at hprod17
  by_cases hTmem : 96577 ∈ B
  · simp only [hTmem, ↓reduceIte] at hprod23 hprod17
    have hB'card : B'.card = B.card - 1 := Finset.card_erase_of_mem hTmem
    omega
  · simp only [hTmem, ↓reduceIte, zero_add] at hprod23 hprod17
    have hB'card : B'.card = B.card := by simp [B', Finset.erase_eq_of_notMem hTmem]
    omega

theorem witness_coverable_9 : Coverable witnessA 96360 437 9 := by
  refine ⟨witnessB, ?_, ?_, ?_⟩ <;> decide

theorem not_hasPosUpperBound_7_8 : ¬ HasPosUpperBound 7 8 := by
  intro h
  have := h witnessA witness_valid witness_nonempty 96360
  rw [witness_max] at this
  exact witness_not_coverable_8 this

theorem not_hasUpperBound_7_8 : ¬ HasUpperBound 7 8 := by
  intro h
  obtain ⟨B, hBsub, hBcard, hBdvd⟩ := h witnessA witness_valid witness_nonempty 96361
  rw [witness_max] at hBsub
  let B' : Finset ℕ := B.image Int.toNat
  have hB'sub : B' ⊆ PosInterval 96360 437 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    have hzI := hBsub hz
    simp only [IntInterval, Finset.mem_Ico] at hzI
    simp only [PosInterval, Finset.mem_Icc]
    omega
  have hB'dvd : (∏ a ∈ witnessA, a) ∣ ∏ y ∈ B', y := by
    have hinj : ∀ a ∈ B, ∀ b ∈ B, a.toNat = b.toNat → a = b := by
      intro a ha b hb hab
      have haI := hBsub ha
      have hbI := hBsub hb
      simp only [IntInterval, Finset.mem_Ico] at haI hbI
      omega
    have hprod_eq : (∏ y ∈ B', (y : ℤ)) = ∏ z ∈ B, z := by
      rw [Finset.prod_image hinj]
      refine Finset.prod_congr rfl fun z hz => ?_
      have hzI := hBsub hz
      simp only [IntInterval, Finset.mem_Ico] at hzI
      omega
    rw [← Int.natCast_dvd_natCast]
    simpa [hprod_eq] using hBdvd
  exact witness_not_coverable_8 ⟨B', hB'sub, le_trans Finset.card_image_le hBcard, hB'dvd⟩

/-- Literal exact-equality (`|B| = 9`) fails on `{2, ..., 8}` over `[1, 8]`. -/
theorem exact_equality_impossible : ∀ B ⊆ PosInterval 0 8, B.card ≤ 8 := by
  intro B hB
  simpa [PosInterval, Nat.card_Icc] using Finset.card_le_card hB

end Erdos708
