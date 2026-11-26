import Erdos708.Tools
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Global Six-Modulus Upper Bound `g(6) ≤ 8`

Using only the external bounds `g(3) ≤ 4`, `g(4) ≤ 5`, `g(5) ≤ 6` (`SmallOrderInputs`),
together with `g(1) ≤ 1`, `g(2) ≤ 2` proved in `Basic`/`Tools` and the finite `M ≤ 512`
certificate for six moduli (`hSmallSix`), we prove `g(6) ≤ 8` globally across all `M ≥ 513`
(`six_bound_large`) and across all positive and arbitrary integer intervals.
-/

namespace Erdos708

open scoped BigOperators

/-- External small-order upper bounds (`g(3) ≤ 4`, `g(4) ≤ 5`, `g(5) ≤ 6`);
`g(1) ≤ 1` and `g(2) ≤ 2` are proved internally in this project. -/
structure SmallOrderInputs : Prop where
  g3 : HasPosUpperBound 3 4
  g4 : HasPosUpperBound 4 5
  g5 : HasPosUpperBound 5 6

private lemma exists_divisor_8_to_49 :
    ∀ a : ℕ, 8 ≤ a → (∀ p, Nat.Prime p → p ∣ a → p ≤ 7) → ∃ u, 8 ≤ u ∧ u ≤ 49 ∧ u ∣ a
  | a, ha8, hprimes => by
    by_cases ha49 : a ≤ 49
    · exact ⟨a, ha8, ha49, dvd_rfl⟩
    · have ha50 : 50 ≤ a := by omega
      let p := a.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ a := Nat.minFac_dvd a
      have hp7 : p ≤ 7 := hprimes p hp hpdvd
      have hp2 : 2 ≤ p := hp.two_le
      let a' := a / p
      have hpa : p * a' = a := Nat.mul_div_cancel' hpdvd
      have ha'lt : a' < a := Nat.div_lt_self (by omega) hp2
      have ha'8 : 8 ≤ a' := by
        by_contra hlt
        have hmul : p * a' ≤ 7 * 7 := Nat.mul_le_mul hp7 (by omega)
        omega
      have ha'primes : ∀ q, Nat.Prime q → q ∣ a' → q ≤ 7 :=
        fun q hq hqdvd => hprimes q hq (dvd_trans hqdvd (Nat.div_dvd_of_dvd hpdvd))
      obtain ⟨u, hu8, hu49, hudvd⟩ := exists_divisor_8_to_49 a' ha'8 ha'primes
      exact ⟨u, hu8, hu49, dvd_trans hudvd (Nat.div_dvd_of_dvd hpdvd)⟩
termination_by a => a

/-- For `M ≥ 513`, any `a ∈ [2, M]` whose prime divisors are all `≤ M / 8` factors as `u * v`
with `1 ≤ u, v ≤ M / 8`. -/
lemma factor_le_eighth {M a : ℕ} (hM : 513 ≤ M) (ha2 : 2 ≤ a) (haM : a ≤ M)
    (hprimes : ∀ p, Nat.Prime p → p ∣ a → p ≤ M / 8) :
    ∃ u v, 1 ≤ u ∧ u ≤ M / 8 ∧ 1 ≤ v ∧ v ≤ M / 8 ∧ a = u * v := by
  by_cases haC : a ≤ M / 8
  · exact ⟨a, 1, by omega, haC, by omega, by omega, by ring⟩
  · have h64 : 64 ≤ M / 8 := by omega
    by_cases hbig : ∃ p, Nat.Prime p ∧ p ∣ a ∧ 8 ≤ p
    · rcases hbig with ⟨p, hp, hpdvd, hp8⟩
      have hpC : p ≤ M / 8 := hprimes p hp hpdvd
      let v := a / p
      have hmul : p * v = a := Nat.mul_div_cancel' hpdvd
      have hv1 : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hvC : v ≤ M / 8 := by
        have h8v : 8 * v ≤ M := by
          calc
            8 * v ≤ p * v := Nat.mul_le_mul_right v hp8
            _ = a := hmul
            _ ≤ M := haM
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h8v)
      exact ⟨p, v, by omega, hpC, hv1, hvC, hmul.symm⟩
    · push Not at hbig
      have hsmall : ∀ p, Nat.Prime p → p ∣ a → p ≤ 7 := fun p hp hpdvd => by
        have := hbig p hp hpdvd
        omega
      obtain ⟨u, hu8, hu49, hudvd⟩ := exists_divisor_8_to_49 a (by omega) hsmall
      have huC : u ≤ M / 8 := by omega
      let v := a / u
      have hmul : u * v = a := Nat.mul_div_cancel' hudvd
      have hv1 : 1 ≤ v := Nat.div_pos (Nat.le_of_dvd (by omega) hudvd) (by omega)
      have hvC : v ≤ M / 8 := by
        have h8v : 8 * v ≤ M := by
          calc
            8 * v ≤ u * v := Nat.mul_le_mul_right v hu8
            _ = a := hmul
            _ ≤ M := haM
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h8v)
      exact ⟨u, v, by omega, huC, hv1, hvC, hmul.symm⟩

private lemma prod_Icc1_4_le_24 {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 4) : ∏ c ∈ S, c ≤ 24 := by
  have hdvd : (∏ c ∈ S, c) ∣ ∏ c ∈ Finset.Icc 1 4, c :=
    Finset.prod_dvd_prod_of_subset S (Finset.Icc 1 4) id hS
  have h24 : ∏ c ∈ Finset.Icc 1 4, c = 24 := by decide
  rw [h24] at hdvd
  exact Nat.le_of_dvd (by omega) hdvd

private lemma prod_Icc5_6_le_30 {S : Finset ℕ} (hS : S ⊆ Finset.Icc 5 6) : ∏ c ∈ S, c ≤ 30 := by
  have hdvd : (∏ c ∈ S, c) ∣ ∏ c ∈ Finset.Icc 5 6, c :=
    Finset.prod_dvd_prod_of_subset S (Finset.Icc 5 6) id hS
  have h30 : ∏ c ∈ Finset.Icc 5 6, c = 30 := by decide
  rw [h30] at hdvd
  exact Nat.le_of_dvd (by omega) hdvd

private lemma prod_card_le_2_Icc1_6 {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 6) (hcard : S.card ≤ 2) :
    ∏ c ∈ S, c ≤ 30 := by
  by_cases h0 : S.card = 0
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · by_cases h1 : S.card = 1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have ha := hS (Finset.mem_singleton_self a)
      simp only [Finset.mem_Icc] at ha
      simpa using (by omega : a ≤ 30)
    · have h2 : S.card = 2 := by omega
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have ha := hS (Finset.mem_insert_self a {b})
      have hb := hS (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      simp only [Finset.mem_Icc] at ha hb
      rw [Finset.prod_pair hab]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hmul : a * b ≤ 5 * 6 := Nat.mul_le_mul (by omega) hb.2
        omega
      · have hmul : a * b ≤ 6 * 5 := Nat.mul_le_mul ha.2 (by omega)
        omega

private def g6_rem : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 4
  | 4 => 5
  | _ => 6

private lemma g6_rem_add_le : ∀ d, 1 ≤ d → d ≤ 6 → g6_rem (6 - d) + d ≤ 7 := by
  intro d hd1 hd6
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma cover_outside_six (hSmall : SmallOrderInputs) {A O : Finset ℕ} {x M : ℕ}
    (hsub : O ⊆ A) (hA : ∀ a ∈ A, 2 ≤ a) (hle : ∀ a ∈ A, a ≤ M) (hOcard : O.card ≤ 5) :
    ∃ B₀ ⊆ PosInterval x M, B₀.card ≤ g6_rem O.card ∧ (∏ z ∈ O, z) ∣ ∏ b ∈ B₀, b := by
  by_cases hOne : O.Nonempty
  · have hmax : O.max' hOne ≤ M := Finset.max'_le O hOne M fun z hz => hle z (hsub hz)
    rcases Nat.lt_trichotomy O.card 3 with hlt | h3 | hgt
    · have hc : O.card = 1 ∨ O.card = 2 := by
        have hpos : 1 ≤ O.card := Finset.card_pos.mpr hOne
        omega
      rcases hc with h1 | h2
      · obtain ⟨B, hBsub, hBcard, hBdvd⟩ :=
          coverable_subset hsub hA hOne hmax (by rw [h1]; exact hasPosUpperBound_one) (x := x)
        refine ⟨B, hBsub, ?_, hBdvd⟩
        rw [h1]
        simpa [g6_rem] using hBcard
      · obtain ⟨B, hBsub, hBcard, hBdvd⟩ :=
          coverable_subset hsub hA hOne hmax (by rw [h2]; exact hasPosUpperBound_two) (x := x)
        refine ⟨B, hBsub, ?_, hBdvd⟩
        rw [h2]
        simpa [g6_rem] using hBcard
    · obtain ⟨B, hBsub, hBcard, hBdvd⟩ :=
        coverable_subset hsub hA hOne hmax (by rw [h3]; exact hSmall.g3) (x := x)
      refine ⟨B, hBsub, ?_, hBdvd⟩
      rw [h3]
      simpa [g6_rem] using hBcard
    · have hc : O.card = 4 ∨ O.card = 5 := by omega
      rcases hc with h4 | h5
      · obtain ⟨B, hBsub, hBcard, hBdvd⟩ :=
          coverable_subset hsub hA hOne hmax (by rw [h4]; exact hSmall.g4) (x := x)
        refine ⟨B, hBsub, ?_, hBdvd⟩
        rw [h4]
        simpa [g6_rem] using hBcard
      · obtain ⟨B, hBsub, hBcard, hBdvd⟩ :=
          coverable_subset hsub hA hOne hmax (by rw [h5]; exact hSmall.g5) (x := x)
        refine ⟨B, hBsub, ?_, hBdvd⟩
        rw [h5]
        simpa [g6_rem] using hBcard
  · rw [Finset.not_nonempty_iff_eq_empty] at hOne
    subst hOne
    exact ⟨∅, Finset.empty_subset _, by simp [g6_rem], by simp⟩

private lemma prime_dvd_finset_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ S : Finset ℕ, p ∣ ∏ z ∈ S, z → ∃ z ∈ S, p ∣ z := by
  intro S h
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hpS
    · exact ⟨a, Finset.mem_insert_self a S, hpa⟩
    · obtain ⟨z, hz, hzp⟩ := ih hpS
      exact ⟨z, Finset.mem_insert_of_mem hz, hzp⟩

/-- Analytic proof of `g(6) ≤ 8` for all `M ≥ 513`, given only `g(3), g(4), g(5)`. -/
theorem six_bound_large (hSmall : SmallOrderInputs) {A : Finset ℕ}
    (hvalid : ValidInput 6 A) (hne : A.Nonempty) (hM513 : 513 ≤ A.max' hne) (x : ℕ) :
    Coverable A x (A.max' hne) 8 := by
  set M := A.max' hne
  have hAleM : ∀ a ∈ A, a ≤ M := fun a ha => Finset.le_max' A a ha
  by_cases hhigh : ∃ p, Nat.Prime p ∧ M / 8 < p ∧ ∃ a ∈ A, p ∣ a
  · rcases hhigh with ⟨p, hp, hpC, ha_exists⟩
    let G := A.filter (fun a => p ∣ a)
    let O := A \ G
    have hGne : G.Nonempty := by
      rcases ha_exists with ⟨a, haA, hpa⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨haA, hpa⟩⟩
    have hGsub : G ⊆ A := Finset.filter_subset _ _
    have hOsub : O ⊆ A := Finset.sdiff_subset
    have hDisj : Disjoint G O := disjoint_sdiff_self_right
    have hUnion : G ∪ O = A := by
      ext a
      simp only [Finset.mem_union, Finset.mem_sdiff, G, O, Finset.mem_filter]
      tauto
    let d := G.card
    have hd1 : 1 ≤ d := Finset.card_pos.mpr hGne
    have hcard_sum : d + O.card = 6 := by
      rw [← hvalid.1, ← hUnion, Finset.card_union_of_disjoint hDisj]
    have hd6 : d ≤ 6 := by omega
    have hOcard : O.card ≤ 5 := by omega
    obtain ⟨B₀, hB₀sub, hB₀card, hH₀dvd⟩ :=
      cover_outside_six hSmall hOsub hvalid.2 hAleM hOcard (x := x)
    have hp_lt : M < 8 * p := by
      have hdiv := Nat.div_add_mod M 8
      have hmod := Nat.mod_lt M (by omega : 0 < 8)
      omega
    have hp65 : 65 ≤ p := by omega
    have hp2_gt : M < p * p := by
      have : 8 * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
      omega
    have hG_bound : d ≤ M / p := by
      let qmap : ℕ → ℕ := fun a => a / p
      have hmap : ∀ a ∈ G, qmap a ∈ Finset.Icc 1 (M / p) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        have ha1 : 1 ≤ a := by have := hvalid.2 a ha.1; omega
        have hmul : p * qmap a = a := Nat.mul_div_cancel' ha.2
        have hqpos : 1 ≤ qmap a := by
          by_contra h0
          have : qmap a = 0 := by omega
          rw [this, mul_zero] at hmul
          omega
        have hqle : qmap a ≤ M / p :=
          (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.mul_comm, hmul]; exact hAleM a ha.1)
        exact Finset.mem_Icc.mpr ⟨hqpos, hqle⟩
      have hinj : ∀ a ∈ G, ∀ b ∈ G, qmap a = qmap b → a = b := by
        intro a ha b hb hab
        rw [Finset.mem_filter] at ha hb
        calc
          a = p * qmap a := (Nat.mul_div_cancel' ha.2).symm
          _ = p * qmap b := by rw [hab]
          _ = b := Nat.mul_div_cancel' hb.2
      calc
        d = G.card := rfl
        _ ≤ (Finset.Icc 1 (M / p)).card := Finset.card_le_card_of_injOn qmap hmap hinj
        _ = M / p := by simp [Nat.card_Icc]
    let amax := G.max' hGne
    have hamaxG : amax ∈ G := Finset.max'_mem G hGne
    have hamax_dvd_p : p ∣ amax := (Finset.mem_filter.mp hamaxG).2
    have hamax_le_M : amax ≤ M := hAleM amax ((Finset.mem_filter.mp hamaxG).1)
    have hamax_pos : 1 ≤ amax := by have := hvalid.2 amax ((Finset.mem_filter.mp hamaxG).1); omega
    let cmax := amax / p
    have hcm_eq : p * cmax = amax := Nat.mul_div_cancel' hamax_dvd_p
    have hcmax1 : 1 ≤ cmax := Nat.div_pos (Nat.le_of_dvd hamax_pos hamax_dvd_p) hp.pos
    have hcmax7 : cmax ≤ 7 := by
      by_contra hlt
      have hmul8 : p * 8 ≤ amax := by
        rw [← hcm_eq]
        exact Nat.mul_le_mul_left p (by omega)
      have hcomm : 8 * p ≤ M := by
        rw [Nat.mul_comm]
        exact le_trans hmul8 hamax_le_M
      omega
    have hmult_amax : ∃ y₀ ∈ PosInterval x M, amax ∣ y₀ := by
      have hpos_card : 1 ≤ ((PosInterval x M).filter (fun y => amax ∣ y)).card :=
        le_trans (Nat.div_pos hamax_le_M hamax_pos) (card_multiples_ge x M amax hamax_pos)
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos_card
      rw [Finset.mem_filter] at hy₀
      exact ⟨y₀, hy₀.1, hy₀.2⟩
    rcases hmult_amax with ⟨y₀, hy₀I, hy₀_dvd⟩
    let MultP := (PosInterval x M).filter (fun y => p ∣ y)
    have hy₀MultP : y₀ ∈ MultP := Finset.mem_filter.mpr ⟨hy₀I, dvd_trans hamax_dvd_p hy₀_dvd⟩
    have hMultP_card : d ≤ MultP.card := le_trans hG_bound (card_multiples_ge x M p hp.pos)
    have hrest_card : d - 1 ≤ (MultP.erase y₀).card := by
      rw [Finset.card_erase_of_mem hy₀MultP]
      omega
    obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq hrest_card
    let D := insert y₀ D'
    have hy₀_not_D' : y₀ ∉ D' := fun h => Finset.notMem_erase y₀ MultP (hD'sub h)
    have hDsub : D ⊆ PosInterval x M := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact hy₀I
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hD'sub hy))).1
    have hDcard : D.card = d := by
      rw [Finset.card_insert_of_notMem hy₀_not_D', hD'card]
      omega
    have hD_p : ∀ y ∈ D, p ∣ y := by
      intro y hy
      rw [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact (Finset.mem_filter.mp hy₀MultP).2
      · exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hD'sub hy))).2
    have hpd_dvd_D : p ^ d ∣ ∏ y ∈ D, y := by
      have : ∏ _y ∈ D, p ∣ ∏ y ∈ D, y := Finset.prod_dvd_prod_of_dvd _ _ fun y hy => hD_p y hy
      simpa [hDcard] using this
    let H₀ := ∏ z ∈ O, z
    have hcop_H₀_pd : Nat.Coprime H₀ (p ^ d) := by
      refine Nat.Coprime.pow_right d ?_
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hpdvd
      obtain ⟨z, hzO, hzp⟩ := prime_dvd_finset_prod hp O hpdvd
      exact (Finset.mem_sdiff.mp hzO).2 (Finset.mem_filter.mpr ⟨hOsub hzO, hzp⟩)
    have hcmax_lt_p : cmax < p := by omega
    have hcop_cmax_pd : Nat.Coprime cmax (p ^ d) :=
      (Nat.coprime_comm.mp (hp.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hcmax1 hcmax_lt_p))).pow_right d
    have hB2 : ∃ B₂ ⊆ PosInterval x M, B₂.card ≤ B₀.card + d ∧
        (H₀ * cmax * p ^ d) ∣ ∏ b ∈ B₂, b := by
      by_cases hy₀B₀ : y₀ ∈ B₀
      · let B₁ := B₀ ∪ D
        have hB₁sub : B₁ ⊆ PosInterval x M := Finset.union_subset hB₀sub hDsub
        have hB₁card : B₁.card ≤ B₀.card + d - 1 := by
          have hsub_sdiff : D \ B₀ ⊆ D' := by
            intro y hy
            rw [Finset.mem_sdiff] at hy
            rcases Finset.mem_insert.mp hy.1 with rfl | hyD'
            · exact False.elim (hy.2 hy₀B₀)
            · exact hyD'
          have hsdiff_le : (D \ B₀).card ≤ d - 1 :=
            le_trans (Finset.card_le_card hsub_sdiff) (le_of_eq hD'card)
          have hu : B₁.card = B₀.card + (D \ B₀).card := by
            dsimp only [B₁]
            rw [show B₀ ∪ D = B₀ ∪ (D \ B₀) from Finset.union_sdiff_self_eq_union.symm]
            exact Finset.card_union_of_disjoint disjoint_sdiff_self_right
          omega
        have hH₀pd_dvd : (H₀ * p ^ d) ∣ ∏ b ∈ B₁, b :=
          coverable_mul_of_coprime hcop_H₀_pd hH₀dvd hpd_dvd_D
        have hB₁_small : B₁.card ≤ 7 := by
          have hB₀' : B₀.card ≤ g6_rem (6 - d) := by
            rw [show 6 - d = O.card from by omega]
            exact hB₀card
          have hsum7 : g6_rem (6 - d) + d ≤ 7 := g6_rem_add_le d hd1 hd6
          omega
        have hcmax_cap : cmax * (B₁.card + 1) ≤ M := by
          have hmul : 7 * 8 ≤ M := by omega
          exact le_trans (Nat.mul_le_mul hcmax7 (by omega)) hmul
        obtain ⟨z, hzI, hzB₁, hzcmax⟩ :=
          exists_fresh_multiple_of_mul_le (x := x) (M := M) (B := B₁) hcmax1 hcmax_cap
        refine ⟨insert z B₁, Finset.insert_subset_iff.mpr ⟨hzI, hB₁sub⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hzB₁]
          omega
        · rw [Finset.prod_insert hzB₁, Nat.mul_comm z]
          have h1 : (H₀ * p ^ d) * cmax ∣ (∏ b ∈ B₁, b) * z :=
            Nat.mul_dvd_mul hH₀pd_dvd hzcmax
          simpa [Nat.mul_assoc, Nat.mul_comm cmax (p ^ d)] using h1
      · let B₂ := B₀ ∪ D
        have hB₂sub : B₂ ⊆ PosInterval x M := Finset.union_subset hB₀sub hDsub
        have hB₂card : B₂.card ≤ B₀.card + d := by
          dsimp only [B₂]
          have := Finset.card_union_le B₀ D
          omega
        have hB₀y_sub : insert y₀ B₀ ⊆ B₂ := by
          intro z hz
          rw [Finset.mem_insert] at hz
          rcases hz with hzy | hz
          · rw [hzy]
            exact Finset.mem_union_right B₀ (Finset.mem_insert_self y₀ D')
          · exact Finset.mem_union_left D hz
        have hH₀c_dvd : (H₀ * cmax) ∣ ∏ b ∈ B₂, b := by
          have hc_dvd_y₀ : cmax ∣ y₀ := dvd_trans ⟨p, by rw [Nat.mul_comm, hcm_eq]⟩ hy₀_dvd
          have h1 : (H₀ * cmax) ∣ ∏ b ∈ insert y₀ B₀, b := by
            rw [Finset.prod_insert hy₀B₀, Nat.mul_comm H₀ cmax]
            exact Nat.mul_dvd_mul hc_dvd_y₀ hH₀dvd
          exact dvd_trans h1 (Finset.prod_dvd_prod_of_subset _ _ id hB₀y_sub)
        have hpd_dvd_B₂ : p ^ d ∣ ∏ b ∈ B₂, b :=
          dvd_trans hpd_dvd_D (Finset.prod_dvd_prod_of_subset D B₂ id Finset.subset_union_right)
        exact ⟨B₂, hB₂sub, hB₂card, (hcop_H₀_pd.mul_left hcop_cmax_pd).mul_dvd_of_dvd_of_dvd hH₀c_dvd hpd_dvd_B₂⟩
    rcases hB2 with ⟨B₂, hB₂sub, hB₂card, hB₂dvd⟩
    let G' := G.erase amax
    have hprod_split : ∏ a ∈ A, a = (H₀ * cmax * p ^ d) * ∏ a ∈ G', (a / p) := by
      have hA_split : ∏ a ∈ A, a = (∏ z ∈ O, z) * ∏ a ∈ G, a := by
        rw [← hUnion, Finset.prod_union hDisj, Nat.mul_comm]
      have hG_split : ∏ a ∈ G, a = amax * ∏ a ∈ G', a :=
        (Finset.mul_prod_erase G id hamaxG).symm
      have hG'_prod : ∏ a ∈ G', a = ∏ a ∈ G', (p * (a / p)) :=
        Finset.prod_congr rfl fun a ha =>
          (Nat.mul_div_cancel' (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2).symm
      rw [hG'_prod, Finset.prod_mul_distrib, Finset.prod_const] at hG_split
      have hG'card : G'.card = d - 1 := Finset.card_erase_of_mem hamaxG
      have hp_pow : p * p ^ G'.card = p ^ d := by
        rw [hG'card, ← pow_succ']
        congr 1
        omega
      calc
        ∏ a ∈ A, a = H₀ * (amax * (p ^ G'.card * ∏ a ∈ G', (a / p))) := by
          rw [hA_split, hG_split]
        _ = H₀ * ((p * cmax) * (p ^ G'.card * ∏ a ∈ G', (a / p))) := by rw [hcm_eq]
        _ = (H₀ * cmax * (p * p ^ G'.card)) * ∏ a ∈ G', (a / p) := by ring
        _ = (H₀ * cmax * p ^ d) * ∏ a ∈ G', (a / p) := by rw [hp_pow]
    let C' := G'.image (fun a => a / p)
    have hC'eq : ∏ a ∈ G', (a / p) = ∏ c ∈ C', c := by
      symm
      refine Finset.prod_image fun a ha b hb hab => ?_
      have hpa := (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
      have hpb := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
      calc
        a = p * (a / p) := (Nat.mul_div_cancel' hpa).symm
        _ = p * (b / p) := by rw [hab]
        _ = b := Nat.mul_div_cancel' hpb
    have hC'sub : C' ⊆ Finset.Icc 1 6 := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨a, haG', rfl⟩
      have haG : a ∈ G := Finset.mem_of_mem_erase haG'
      have hane : a ≠ amax := Finset.ne_of_mem_erase haG'
      have hale : a ≤ amax := Finset.le_max' G a haG
      have halt : a < amax := lt_of_le_of_ne hale hane
      have hpa : p ∣ a := (Finset.mem_filter.mp haG).2
      have ha1 : 1 ≤ a := by have := hvalid.2 a ((Finset.mem_filter.mp haG).1); omega
      have hqp : p * (a / p) = a := Nat.mul_div_cancel' hpa
      have hq1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd ha1 hpa) hp.pos
      have hqlt : a / p < cmax := by
        by_contra hge
        have hle_prod : amax ≤ a := by
          calc
            amax = p * cmax := hcm_eq.symm
            _ ≤ p * (a / p) := Nat.mul_le_mul_left p (by omega)
            _ = a := Nat.mul_div_cancel' hpa
        omega
      exact Finset.mem_Icc.mpr ⟨hq1, by omega⟩
    have hC'card : C'.card ≤ d - 1 := by
      have : C'.card ≤ G'.card := Finset.card_image_le
      have hG'c : G'.card = d - 1 := Finset.card_erase_of_mem hamaxG
      omega
    have h64 : 64 ≤ M / 8 := by omega
    by_cases hd1_case : d = 1
    · have hG'empty : G' = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem hamaxG]; omega)
      refine ⟨B₂, hB₂sub, ?_, ?_⟩
      · have hO5 : O.card = 5 := by omega
        have : B₀.card ≤ 6 := by simpa [hO5, g6_rem] using hB₀card
        omega
      · rw [hprod_split, hG'empty, Finset.prod_empty, mul_one]
        exact hB₂dvd
    · by_cases hd23 : d ≤ 3
      · have hC'2 : C'.card ≤ 2 := by omega
        have hC'le30 : ∏ c ∈ C', c ≤ 30 := prod_card_le_2_Icc1_6 hC'sub hC'2
        have hB₂_7 : B₂.card ≤ 7 := by
          have hd23' : d = 2 ∨ d = 3 := by omega
          rcases hd23' with hd2 | hd3
          · have hO4 : O.card = 4 := by omega
            have : B₀.card ≤ 5 := by simpa [hO4, g6_rem] using hB₀card
            omega
          · have hO3 : O.card = 3 := by omega
            have : B₀.card ≤ 4 := by simpa [hO3, g6_rem] using hB₀card
            omega
        have hC'pos : 1 ≤ ∏ c ∈ C', c :=
          Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun c hc => by
            have := hC'sub hc
            simp only [Finset.mem_Icc] at this
            omega)
        have hcap : (∏ c ∈ C', c) * (B₂.card + 1) ≤ M := by
          have : 30 * 8 ≤ M := by omega
          exact le_trans (Nat.mul_le_mul hC'le30 (by omega)) this
        obtain ⟨w, hwI, hwB₂, hwdvd⟩ :=
          exists_fresh_multiple_of_mul_le (x := x) (M := M) (B := B₂) hC'pos hcap
        refine ⟨insert w B₂, Finset.insert_subset_iff.mpr ⟨hwI, hB₂sub⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hwB₂]
          omega
        · rw [hprod_split, hC'eq, Finset.prod_insert hwB₂, Nat.mul_comm w]
          exact Nat.mul_dvd_mul hB₂dvd hwdvd
      · have hB₂_6 : B₂.card ≤ 6 := by
          have hd456 : d = 4 ∨ d = 5 ∨ d = 6 := by omega
          rcases hd456 with hd4 | hd5 | hd6'
          · have hO2 : O.card = 2 := by omega
            have : B₀.card ≤ 2 := by simpa [hO2, g6_rem] using hB₀card
            omega
          · have hO1 : O.card = 1 := by omega
            have : B₀.card ≤ 1 := by simpa [hO1, g6_rem] using hB₀card
            omega
          · have hO0 : O.card = 0 := by omega
            have : B₀.card ≤ 0 := by simpa [hO0, g6_rem] using hB₀card
            omega
        let C₁ := C'.filter (fun c => c ≤ 4)
        let C₂ := C'.filter (fun c => 5 ≤ c)
        have hC₁sub : C₁ ⊆ Finset.Icc 1 4 := fun c hc => by
          have hmem := Finset.mem_filter.mp hc
          have hicc := hC'sub hmem.1
          simp only [Finset.mem_Icc] at hicc ⊢
          exact ⟨hicc.1, hmem.2⟩
        have hC₂sub : C₂ ⊆ Finset.Icc 5 6 := fun c hc => by
          have hmem := Finset.mem_filter.mp hc
          have hicc := hC'sub hmem.1
          simp only [Finset.mem_Icc] at hicc ⊢
          exact ⟨hmem.2, hicc.2⟩
        have hf₁pos : 1 ≤ ∏ c ∈ C₁, c :=
          Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun c hc => by
            have := hC₁sub hc; simp only [Finset.mem_Icc] at this; omega)
        have hf₂pos : 1 ≤ ∏ c ∈ C₂, c :=
          Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun c hc => by
            have := hC₂sub hc; simp only [Finset.mem_Icc] at this; omega)
        have hC_disj : Disjoint C₁ C₂ := Finset.disjoint_left.mpr fun c h1 h2 => by
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          omega
        have hC_union : C₁ ∪ C₂ = C' := by
          ext c
          simp only [Finset.mem_union, Finset.mem_filter, C₁, C₂]
          constructor
          · rintro (h | h) <;> exact h.1
          · intro h
            by_cases hc4 : c ≤ 4 <;> [left; right] <;> exact ⟨h, by omega⟩
        have hf₁_le : ∏ c ∈ C₁, c ≤ 24 := prod_Icc1_4_le_24 hC₁sub
        have hf₂_le : ∏ c ∈ C₂, c ≤ 30 := prod_Icc5_6_le_30 hC₂sub
        have hcap_list : ∀ r, (hr : r < ([∏ c ∈ C₁, c, ∏ c ∈ C₂, c] : List ℕ).length) →
            ([∏ c ∈ C₁, c, ∏ c ∈ C₂, c] : List ℕ)[r] ≤ M / (B₂.card + 1 + r) := by
          intro r hr
          simp only [List.length_cons, List.length_nil] at hr
          have hr01 : r = 0 ∨ r = 1 := by omega
          rcases hr01 with rfl | rfl
          · have hden : B₂.card + 1 + 0 ≤ 7 := by omega
            have : 24 ≤ M / 7 := by omega
            calc
              ([∏ c ∈ C₁, c, ∏ c ∈ C₂, c] : List ℕ)[0] = ∏ c ∈ C₁, c := rfl
              _ ≤ 24 := hf₁_le
              _ ≤ M / 7 := this
              _ ≤ M / (B₂.card + 1 + 0) := Nat.div_le_div_left hden (by omega)
          · have hden : B₂.card + 1 + 1 ≤ 8 := by omega
            have : 30 ≤ M / 8 := by omega
            calc
              ([∏ c ∈ C₁, c, ∏ c ∈ C₂, c] : List ℕ)[1] = ∏ c ∈ C₂, c := rfl
              _ ≤ 30 := hf₂_le
              _ ≤ M / 8 := this
              _ ≤ M / (B₂.card + 1 + 1) := Nat.div_le_div_left hden (by omega)
        obtain ⟨B₃, hB₃sub, hB₃card, hB₃dvd⟩ :=
          coverable_mul_list [∏ c ∈ C₁, c, ∏ c ∈ C₂, c] hB₂sub hB₂dvd
            (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> assumption)
            hcap_list
        refine ⟨B₃, hB₃sub, ?_, ?_⟩
        · simp only [List.length_cons, List.length_nil] at hB₃card
          omega
        · have hC'_mul : (∏ c ∈ C₁, c) * ∏ c ∈ C₂, c = ∏ c ∈ C', c := by
            rw [← Finset.prod_union hC_disj, hC_union]
          rw [hprod_split, hC'eq, ← hC'_mul]
          simpa [List.prod_cons, List.prod_nil, mul_one, Nat.mul_assoc] using hB₃dvd
  · push Not at hhigh
    obtain ⟨a, haA⟩ := hne
    have hM5 : (A.erase a).card = 5 := by
      rw [Finset.card_erase_of_mem haA, hvalid.1]
    have hAne' : (A.erase a).Nonempty := Finset.card_pos.mp (by omega)
    have hmax' : (A.erase a).max' hAne' ≤ M :=
      Finset.max'_le _ hAne' M fun z hz => hAleM z (Finset.mem_of_mem_erase hz)
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀dvd⟩ :=
      coverable_subset (Finset.erase_subset a A) hvalid.2 hAne' hmax' (by rw [hM5]; exact hSmall.g5) (x := x)
    have haprimes : ∀ p, Nat.Prime p → p ∣ a → p ≤ M / 8 := fun p hp hpdvd => by
      by_contra hlt
      exact hhigh p hp (by omega) a haA hpdvd
    obtain ⟨u, v, hu1, huC, hv1, hvC, hauv⟩ :=
      factor_le_eighth hM513 (hvalid.2 a haA) (hAleM a haA) haprimes
    have hcap : ∀ r, (hr : r < ([u, v] : List ℕ).length) → ([u, v] : List ℕ)[r] ≤ M / (B₀.card + 1 + r) := by
      intro r hr
      simp only [List.length_cons, List.length_nil] at hr
      have hr01 : r = 0 ∨ r = 1 := by omega
      rcases hr01 with rfl | rfl
      · have hden : B₀.card + 1 + 0 ≤ 8 := by omega
        calc
          ([u, v] : List ℕ)[0] = u := rfl
          _ ≤ M / 8 := huC
          _ ≤ M / (B₀.card + 1 + 0) := Nat.div_le_div_left hden (by omega)
      · have hden : B₀.card + 1 + 1 ≤ 8 := by omega
        calc
          ([u, v] : List ℕ)[1] = v := rfl
          _ ≤ M / 8 := hvC
          _ ≤ M / (B₀.card + 1 + 1) := Nat.div_le_div_left hden (by omega)
    obtain ⟨B₁, hB₁sub, hB₁card, hB₁dvd⟩ :=
      coverable_mul_list [u, v] hB₀sub hB₀dvd
        (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> assumption)
        hcap
    refine ⟨B₁, hB₁sub, ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil] at hB₁card
      omega
    · have hprodA : ∏ z ∈ A, z = (∏ z ∈ A.erase a, z) * a := by
        rw [Nat.mul_comm]
        exact (Finset.mul_prod_erase A id haA).symm
      rw [hprodA]
      simpa [hauv, List.prod_cons, List.prod_nil, mul_one, Nat.mul_assoc] using hB₁dvd

/-- Global positive-interval bound `g_+(6) ≤ 8`. -/
theorem hasPosUpperBound_six_eight (hSmall : SmallOrderInputs)
    (hSmallSix : ∀ A, ValidInput 6 A → ∀ hne : A.Nonempty, 9 ≤ A.max' hne → A.max' hne ≤ 512 →
      ∀ x, Coverable A x (A.max' hne) 8) :
    HasPosUpperBound 6 8 := by
  intro A hvalid hne x
  by_cases hM8 : A.max' hne ≤ 8
  · exact coverable_of_le_budget hvalid.2 (fun a ha => Finset.le_max' A a ha) hM8
  · by_cases hM512 : A.max' hne ≤ 512
    · exact hSmallSix A hvalid hne (by omega) hM512 x
    · exact six_bound_large hSmall hvalid hne (by omega) x

/-- Global bound `g(6) ≤ 8` across arbitrary integer intervals. -/
theorem hasUpperBound_six_eight (hSmall : SmallOrderInputs)
    (hSmallSix : ∀ A, ValidInput 6 A → ∀ hne : A.Nonempty, 9 ≤ A.max' hne → A.max' hne ≤ 512 →
      ∀ x, Coverable A x (A.max' hne) 8) :
    HasUpperBound 6 8 :=
  hasUpperBound_of_hasPosUpperBound (by omega) (hasPosUpperBound_six_eight hSmall hSmallSix)

end Erdos708
