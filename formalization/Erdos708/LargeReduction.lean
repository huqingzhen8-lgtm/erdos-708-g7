import Erdos708.SixBound
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Large-Interval Structural Reduction and 792-Multiset Cofactor Verification

For `M ≥ 513` (assuming no prime `p > M / 9` divides any element of `A`):
1. Every prime `p ≥ 11` divides at least `3` elements of `A`, and no two distinct elements
   have product packable into `⌊M/7⌋, ⌊M/8⌋, ⌊M/9⌋` (`PacksThreeBins`).
2. Hence every prime `p ≥ 11` dividing any `a ∈ A` satisfies `M < 7 * p^2`, and each element
   contains at most two prime factors `≥ 11` counted with multiplicity (`largePrimeCount a ≤ 2`).
3. Using the greedy descending prime-factor packing inequality (`24696 * ab ≤ M^3` when
   `largePrimeCount (ab) ≤ 3`) for `M ≥ 24696` and the finite pair certificate for
   `12348 ≤ M ≤ 24695`, every element of `A` for `M ≥ 12348` has the exact form
   `a_i = c_i * u_i * v_i` with `1 ≤ c_i ≤ 6` and large primes `u_i, v_i`.
4. Using `3600`-scaled pure-`Nat` arithmetic, we prove order-statistic domination for the
   top 4 bounds out of 14 and machine-verify inside Lean's kernel via `decide` that all `792`
   cofactor multisets pack into the final four slots (`cofactor_four_slots_verified`).
-/

namespace Erdos708

open scoped BigOperators

/-- Predicate that `n` factors into three positive divisors fitting in `⌊M/7⌋, ⌊M/8⌋, ⌊M/9⌋`. -/
def PacksThreeBins (M n : ℕ) : Prop :=
  ∃ x y z, 1 ≤ x ∧ x ≤ M / 7 ∧ 1 ≤ y ∧ y ≤ M / 8 ∧ 1 ≤ z ∧ z ≤ M / 9 ∧ n = x * y * z

/-- Number of prime factors `≥ 11` of `n` counted with multiplicity. -/
def largePrimeCount (n : ℕ) : ℕ :=
  (n.primeFactorsList.filter (fun p => decide (11 ≤ p))).length

lemma largePrimeCount_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    largePrimeCount (a * b) = largePrimeCount a + largePrimeCount b := by
  dsimp [largePrimeCount]
  have hperm := Nat.perm_primeFactorsList_mul ha hb
  rw [(hperm.filter _).length_eq, List.filter_append, List.length_append]

private lemma sublist_prod_dvd : ∀ {l₁ l₂ : List ℕ}, l₁.Sublist l₂ → l₁.prod ∣ l₂.prod
  | _, _, .slnil => dvd_refl _
  | _, _, .cons a h => dvd_mul_of_dvd_right (sublist_prod_dvd h) a
  | _, _, .cons_cons a h => Nat.mul_dvd_mul_left a (sublist_prod_dvd h)

private lemma filter_length_le_filter {α : Type*} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = true → q x = true) →
      (l.filter p).length ≤ (l.filter q).length
  | [], _ => le_rfl
  | x :: xs, hpq => by
    have ih := filter_length_le_filter p q xs fun y hy => hpq y (List.mem_cons_of_mem x hy)
    simp only [List.filter_cons]
    by_cases hp : p x = true <;> by_cases hq : q x = true <;> simp_all <;> omega

private lemma prod_dvd_target_prime_coprime {p : ℕ} (hp : Nat.Prime p) {S : Finset ℕ}
    (hnp : ∀ z ∈ S, ¬ p ∣ z) (e : ℕ) : Nat.Coprime (∏ z ∈ S, z) (p ^ e) := by
  refine Nat.Coprime.pow_right e ?_
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at hdvd; exact hp.not_dvd_one hdvd
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hpS
    · exact hnp a (Finset.mem_insert_self a S) hpa
    · exact ih (fun z hz => hnp z (Finset.mem_insert_of_mem hz)) hpS

private lemma large_c_le_ninth {M a p e : ℕ} (haM : a ≤ M) (hp11 : 11 ≤ p) (he1 : 1 ≤ e)
    (hpe : p ^ e ∣ a) : a / p ^ e ≤ M / 9 := by
  have h11pe : 11 ≤ p ^ e := le_trans hp11 (Nat.le_self_pow (by omega) p)
  have hmul : 9 * (a / p ^ e) ≤ M := by
    calc
      9 * (a / p ^ e) ≤ 11 * (a / p ^ e) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ p ^ e * (a / p ^ e) := Nat.mul_le_mul_right _ h11pe
      _ = a := Nat.mul_div_cancel' hpe
      _ ≤ M := haM
  exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)

/-- Any prime `p ∈ [11, M/9]` appearing in a `7`-modulus counterexample for `M ≥ 513`
must divide at least three distinct elements of `A`. -/
theorem prime_ge_11_divides_at_least_three
    (h5 : HasPosUpperBound 5 6) (h6 : HasPosUpperBound 6 8)
    {A : Finset ℕ} (hvalid : ValidInput 7 A) (hne : A.Nonempty) (hM513 : 513 ≤ A.max' hne)
    {x p : ℕ} (hncov : ¬ Coverable A x (A.max' hne) 9)
    (hp : Nat.Prime p) (hp11 : 11 ≤ p) (hpM9 : p ≤ A.max' hne / 9)
    (hex : ∃ a ∈ A, p ∣ a) :
    3 ≤ (A.filter (fun a => p ∣ a)).card := by
  set M := A.max' hne
  have hAleM : ∀ a ∈ A, a ≤ M := fun a ha => Finset.le_max' A a ha
  let G := A.filter (fun a => p ∣ a)
  let O := A \ G
  have hDisj : Disjoint G O := disjoint_sdiff_self_right
  have hUnion : G ∪ O = A := by
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff, G, O, Finset.mem_filter]; tauto
  have hGne : G.Nonempty := by rcases hex with ⟨a, haA, hpa⟩; exact ⟨a, Finset.mem_filter.mpr ⟨haA, hpa⟩⟩
  have hGpos : 1 ≤ G.card := Finset.card_pos.mpr hGne
  have hA7 : A.card = 7 := hvalid.1
  have hGA : G.card ≤ A.card := Finset.card_filter_le _ _
  by_contra hlt
  dsimp [G] at hlt hGpos hGA
  have hG12 : G.card = 1 ∨ G.card = 2 := by dsimp [G] at *; omega
  rcases hG12 with hG1 | hG2
  · obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp hG1
    have haG : a ∈ G := by rw [haeq]; exact Finset.mem_singleton_self a
    have haA : a ∈ A := (Finset.mem_filter.mp haG).1
    have hpa : p ∣ a := (Finset.mem_filter.mp haG).2
    have hO_eq : O = A.erase a := by
      ext z; simp only [O, Finset.mem_sdiff, haeq, Finset.mem_singleton, Finset.mem_erase]; tauto
    have hOcard : O.card = 6 := by rw [hO_eq, Finset.card_erase_of_mem haA, hvalid.1]
    have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
    have hOmax : O.max' hOne ≤ M := Finset.max'_le O hOne M fun z hz => hAleM z (Finset.sdiff_subset hz)
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀dvd⟩ :=
      coverable_subset Finset.sdiff_subset hvalid.2 hOne hOmax (by rw [hOcard]; exact h6) (x := x)
    have ha1 : 1 ≤ a := by have := hvalid.2 a haA; omega
    have haM : a ≤ M := hAleM a haA
    have hmult : ∃ y ∈ PosInterval x M, a ∣ y := by
      have hcard_pos : 1 ≤ ((PosInterval x M).filter (fun y => a ∣ y)).card :=
        le_trans (Nat.div_pos haM ha1) (card_multiples_ge x M a ha1)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard_pos
      rw [Finset.mem_filter] at hy
      exact ⟨y, hy.1, hy.2⟩
    rcases hmult with ⟨y, hyI, hya⟩
    have hprodA : ∏ z ∈ A, z = (∏ z ∈ O, z) * a := by
      rw [← hUnion, Finset.prod_union hDisj, haeq, Finset.prod_singleton, Nat.mul_comm]
    by_cases hyB₀ : y ∈ B₀
    · let e := a.factorization p
      have ha_ne : a ≠ 0 := by omega
      have he1 : 1 ≤ e := (hp.pow_dvd_iff_le_factorization ha_ne).mp (by simpa using hpa)
      have hpe : p ^ e ∣ a := (hp.pow_dvd_iff_le_factorization ha_ne).mpr le_rfl
      let c := a / p ^ e
      have hpe_c : p ^ e * c = a := Nat.mul_div_cancel' hpe
      have hc1 : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd ha1 hpe) (Nat.pow_pos hp.pos)
      have hcM9 : c ≤ M / 9 := large_c_le_ninth haM hp11 he1 hpe
      have hc9 : c * 9 ≤ M := by
        calc
          c * 9 ≤ (M / 9) * 9 := Nat.mul_le_mul_right 9 hcM9
          _ ≤ M := Nat.div_mul_le_self M 9
      have hB₀_cap : c * (B₀.card + 1) ≤ M :=
        le_trans (Nat.mul_le_mul_left c (by omega)) hc9
      obtain ⟨w, hwI, hwB₀, hwc⟩ :=
        exists_fresh_multiple_of_mul_le (x := x) (M := M) (B := B₀) hc1 hB₀_cap
      have hpe_dvd_B₀ : p ^ e ∣ ∏ b ∈ B₀, b :=
        dvd_trans hpe (dvd_trans hya (Finset.dvd_prod_of_mem _ hyB₀))
      have hcop : Nat.Coprime (∏ z ∈ O, z) (p ^ e) :=
        prod_dvd_target_prime_coprime hp (fun z hz => (Finset.mem_sdiff.mp hz).2 ∘
          fun hzp => Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz, hzp⟩) e
      have hHpe : (∏ z ∈ O, z) * p ^ e ∣ ∏ b ∈ B₀, b := hcop.mul_dvd_of_dvd_of_dvd hB₀dvd hpe_dvd_B₀
      apply hncov
      refine ⟨insert w B₀, Finset.insert_subset_iff.mpr ⟨hwI, hB₀sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hwB₀]; omega
      · rw [hprodA, ← hpe_c, Finset.prod_insert hwB₀, Nat.mul_comm w, ← Nat.mul_assoc]
        exact Nat.mul_dvd_mul hHpe hwc
    · apply hncov
      refine ⟨insert y B₀, Finset.insert_subset_iff.mpr ⟨hyI, hB₀sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hyB₀]; omega
      · rw [hprodA, Finset.prod_insert hyB₀, Nat.mul_comm y]
        exact Nat.mul_dvd_mul hB₀dvd hya
  · obtain ⟨a, b, hab, hGeq⟩ := Finset.card_eq_two.mp hG2
    have hGmem : a ∈ G ∧ b ∈ G := by
      rw [hGeq]
      exact ⟨Finset.mem_insert_self a {b}, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
    have haA : a ∈ A := (Finset.mem_filter.mp hGmem.1).1
    have hbA : b ∈ A := (Finset.mem_filter.mp hGmem.2).1
    have hpa : p ∣ a := (Finset.mem_filter.mp hGmem.1).2
    have hpb : p ∣ b := (Finset.mem_filter.mp hGmem.2).2
    have hOcard : O.card = 5 := by
      have hA7 : A.card = 7 := hvalid.1
      have h1 : G.card + O.card = A.card := by
        rw [← Finset.card_union_of_disjoint hDisj, hUnion]
      omega
    have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
    have hOmax : O.max' hOne ≤ M := Finset.max'_le O hOne M fun z hz => hAleM z (Finset.sdiff_subset hz)
    obtain ⟨B₀, hB₀sub, hB₀card, hB₀dvd⟩ :=
      coverable_subset Finset.sdiff_subset hvalid.2 hOne hOmax (by rw [hOcard]; exact h5) (x := x)
    have hG_pow : ∀ u v : ℕ, u ∈ A → v ∈ A → u ≠ v → p ∣ u → p ∣ v →
        v.factorization p ≤ u.factorization p → Coverable A x M 9 := by
      intro u v huA hvA huv hpu hpv hle_exp
      let eu := u.factorization p
      let ev := v.factorization p
      have hu1 : 1 ≤ eu := (hp.pow_dvd_iff_le_factorization (by have := hvalid.2 u huA; omega)).mp (by simpa using hpu)
      have hv1 : 1 ≤ ev := (hp.pow_dvd_iff_le_factorization (by have := hvalid.2 v hvA; omega)).mp (by simpa using hpv)
      have hpeu : p ^ eu ∣ u := (hp.pow_dvd_iff_le_factorization (by have := hvalid.2 u huA; omega)).mpr le_rfl
      have hpev : p ^ ev ∣ v := (hp.pow_dvd_iff_le_factorization (by have := hvalid.2 v hvA; omega)).mpr le_rfl
      have hpe_uv : p ^ ev ∣ u := dvd_trans (Nat.pow_dvd_pow p hle_exp) hpeu
      let cu := u / p ^ eu
      let cv := v / p ^ ev
      have hcu_mul : p ^ eu * cu = u := Nat.mul_div_cancel' hpeu
      have hcv_mul : p ^ ev * cv = v := Nat.mul_div_cancel' hpev
      have hcu1 : 1 ≤ cu := Nat.div_pos (Nat.le_of_dvd (by have := hvalid.2 u huA; omega) hpeu) (Nat.pow_pos hp.pos)
      have hcv1 : 1 ≤ cv := Nat.div_pos (Nat.le_of_dvd (by have := hvalid.2 v hvA; omega) hpev) (Nat.pow_pos hp.pos)
      have hcuM9 : cu ≤ M / 9 := large_c_le_ninth (hAleM u huA) hp11 hu1 hpeu
      have hcvM9 : cv ≤ M / 9 := large_c_le_ninth (hAleM v hvA) hp11 hv1 hpev
      have hmult_u : ∃ y₀ ∈ PosInterval x M, u ∣ y₀ := by
        have hpos : 1 ≤ ((PosInterval x M).filter (fun y => u ∣ y)).card :=
          le_trans (Nat.div_pos (hAleM u huA) (by have := hvalid.2 u huA; omega))
            (card_multiples_ge x M u (by have := hvalid.2 u huA; omega))
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hpos
        rw [Finset.mem_filter] at hy₀
        exact ⟨y₀, hy₀.1, hy₀.2⟩
      rcases hmult_u with ⟨y₀, hy₀I, hy₀u⟩
      have htwo_mult : 2 ≤ ((PosInterval x M).filter (fun y => p ^ ev ∣ y)).card := by
        have hsub : ({u, v} : Finset ℕ) ⊆ (Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z) := by
          intro z hz
          rw [Finset.mem_filter, Finset.mem_Icc]
          rcases Finset.mem_insert.mp hz with hzu | hz
          · rw [hzu]
            exact ⟨⟨by have := hvalid.2 u huA; omega, hAleM u huA⟩, hpe_uv⟩
          · rw [Finset.mem_singleton.mp hz]
            exact ⟨⟨by have := hvalid.2 v hvA; omega, hAleM v hvA⟩, hpev⟩
        have hcard2 : 2 ≤ ((Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z)).card := by
          rw [← Finset.card_pair huv]
          exact Finset.card_le_card hsub
        have hdiv_le : ((Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z)).card ≤ M / p ^ ev := by
          let f : ℕ → ℕ := fun z => z / p ^ ev
          have himg : ∀ z ∈ (Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z), f z ∈ Finset.Icc 1 (M / p ^ ev) := by
            intro z hz
            rw [Finset.mem_filter, Finset.mem_Icc] at hz
            rw [Finset.mem_Icc]
            exact ⟨Nat.div_pos (Nat.le_of_dvd hz.1.1 hz.2) (Nat.pow_pos hp.pos),
              (Nat.le_div_iff_mul_le (Nat.pow_pos hp.pos)).mpr
                (by rw [Nat.mul_comm, Nat.mul_div_cancel' hz.2]; exact hz.1.2)⟩
          have hinj : ∀ z₁ ∈ (Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z),
              ∀ z₂ ∈ (Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z), f z₁ = f z₂ → z₁ = z₂ := by
            intro z₁ h1 z₂ h2 heq
            rw [Finset.mem_filter] at h1 h2
            calc
              z₁ = p ^ ev * f z₁ := (Nat.mul_div_cancel' h1.2).symm
              _ = p ^ ev * f z₂ := by rw [heq]
              _ = z₂ := Nat.mul_div_cancel' h2.2
          calc
            ((Finset.Icc 1 M).filter (fun z => p ^ ev ∣ z)).card ≤ (Finset.Icc 1 (M / p ^ ev)).card :=
              Finset.card_le_card_of_injOn f himg hinj
            _ = M / p ^ ev := by simp [Nat.card_Icc]
        exact le_trans (le_trans hcard2 hdiv_le) (card_multiples_ge x M (p ^ ev) (Nat.one_le_pow _ _ hp.pos))
      have hy₀_mult : y₀ ∈ (PosInterval x M).filter (fun y => p ^ ev ∣ y) :=
        Finset.mem_filter.mpr ⟨hy₀I, dvd_trans hpe_uv hy₀u⟩
      have hmult_erase : (((PosInterval x M).filter (fun y => p ^ ev ∣ y)).erase y₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hy₀_mult]
        omega
      rcases hmult_erase with ⟨y₁, hy₁_mem⟩
      have hy₁_ne : y₁ ≠ y₀ := Finset.ne_of_mem_erase hy₁_mem
      have hy₁_filt := Finset.mem_filter.mp (Finset.mem_of_mem_erase hy₁_mem)
      have hy₁I : y₁ ∈ PosInterval x M := hy₁_filt.1
      have hy₁_pe : p ^ ev ∣ y₁ := hy₁_filt.2
      have hG_eq_uv : G = {u, v} := by
        have hsub : {u, v} ⊆ G := by
          intro z hz
          rcases Finset.mem_insert.mp hz with hzu | hz
          · rw [hzu]; exact Finset.mem_filter.mpr ⟨huA, hpu⟩
          · rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_filter.mpr ⟨hvA, hpv⟩
        have hc : ({u, v} : Finset ℕ).card = G.card := by rw [Finset.card_pair huv, hG2]
        exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq hc.symm)).symm
      have hprodA_uv : ∏ z ∈ A, z = (∏ z ∈ O, z) * (u * v) := by
        rw [← hUnion, Finset.prod_union hDisj, hG_eq_uv, Finset.prod_pair huv, Nat.mul_comm]
      have hcop_O_p : ∀ k, Nat.Coprime (∏ z ∈ O, z) (p ^ k) := fun k =>
        prod_dvd_target_prime_coprime hp (fun z hz => (Finset.mem_sdiff.mp hz).2 ∘
          fun hzp => Finset.mem_filter.mpr ⟨Finset.sdiff_subset hz, hzp⟩) k
      have hcu_not_dvd : ¬ p ∣ cu := by
        intro hpcu
        have hpow_succ : p ^ (eu + 1) ∣ u := by
          rw [← hcu_mul, pow_succ]
          exact Nat.mul_dvd_mul_left (p ^ eu) hpcu
        have hle := (hp.pow_dvd_iff_le_factorization (by have := hvalid.2 u huA; omega)).mp hpow_succ
        omega
      by_cases hy₀B₀ : y₀ ∈ B₀
      · let B₁ := insert y₁ B₀
        have hB₁sub : B₁ ⊆ PosInterval x M := Finset.insert_subset_iff.mpr ⟨hy₁I, hB₀sub⟩
        have hB₁card : B₁.card ≤ 7 := by
          dsimp [B₁]
          have := Finset.card_insert_le y₁ B₀
          omega
        have hpeuv_dvd : p ^ (eu + ev) ∣ ∏ b ∈ B₁, b := by
          have hy₀_B₁ : y₀ ∈ B₁ := Finset.mem_insert_of_mem hy₀B₀
          have hy₁_B₁ : y₁ ∈ B₁ := Finset.mem_insert_self y₁ B₀
          have hpair_sub : {y₀, y₁} ⊆ B₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hzy₀ | hz
            · rw [hzy₀]; exact hy₀_B₁
            · rw [Finset.mem_singleton.mp hz]; exact hy₁_B₁
          have hprod_pair : (p ^ eu * p ^ ev) ∣ ∏ z ∈ {y₀, y₁}, z := by
            rw [Finset.prod_pair hy₁_ne.symm]
            exact Nat.mul_dvd_mul (dvd_trans hpeu hy₀u) hy₁_pe
          rw [← pow_add] at hprod_pair
          exact dvd_trans hprod_pair (Finset.prod_dvd_prod_of_subset _ _ id hpair_sub)
        have hB₁_dvd : ((∏ z ∈ O, z) * p ^ (eu + ev)) ∣ ∏ b ∈ B₁, b :=
          (hcop_O_p (eu + ev)).mul_dvd_of_dvd_of_dvd
            (dvd_trans hB₀dvd (Finset.prod_dvd_prod_of_subset B₀ B₁ id (Finset.subset_insert _ _)))
            hpeuv_dvd
        have hcap : ∀ r, (hr : r < ([cu, cv] : List ℕ).length) → ([cu, cv] : List ℕ)[r] ≤ M / (B₁.card + 1 + r) := by
          intro r hr
          simp only [List.length_cons, List.length_nil] at hr
          rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
          · exact le_trans hcuM9 (Nat.div_le_div_left (by omega) (by omega))
          · exact le_trans hcvM9 (Nat.div_le_div_left (by omega) (by omega))
        obtain ⟨B₂, hB₂sub, hB₂card, hB₂dvd⟩ :=
          coverable_mul_list [cu, cv] hB₁sub hB₁_dvd
            (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> assumption)
            hcap
        refine ⟨B₂, hB₂sub, by simp only [List.length_cons, List.length_nil] at hB₂card; omega, ?_⟩
        rw [hprodA_uv, ← hcu_mul, ← hcv_mul]
        have heq : (∏ z ∈ O, z) * (p ^ eu * cu * (p ^ ev * cv)) =
            (∏ z ∈ O, z) * p ^ (eu + ev) * (cu * cv) := by
          rw [pow_add]; ring
        rw [heq]
        simpa [List.prod_cons, List.prod_nil, mul_one, Nat.mul_assoc] using hB₂dvd
      · let B₁ := insert y₀ (insert y₁ B₀)
        have hB₁sub : B₁ ⊆ PosInterval x M :=
          Finset.insert_subset_iff.mpr ⟨hy₀I, Finset.insert_subset_iff.mpr ⟨hy₁I, hB₀sub⟩⟩
        have hB₁card : B₁.card ≤ 8 := by
          dsimp [B₁]
          have := Finset.card_insert_le y₀ (insert y₁ B₀)
          have := Finset.card_insert_le y₁ B₀
          omega
        have hy₀_not_B₀ : y₀ ∉ B₀ := hy₀B₀
        have hO_u_dvd : ((∏ z ∈ O, z) * u) ∣ ∏ b ∈ B₁, b := by
          have hsub1 : insert y₀ B₀ ⊆ B₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hzy₀ | hz
            · rw [hzy₀]; exact Finset.mem_insert_self y₀ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
          have hd : ((∏ z ∈ O, z) * u) ∣ ∏ b ∈ insert y₀ B₀, b := by
            rw [Finset.prod_insert hy₀_not_B₀, Nat.mul_comm y₀]
            exact Nat.mul_dvd_mul hB₀dvd hy₀u
          exact dvd_trans hd (Finset.prod_dvd_prod_of_subset _ _ id hsub1)
        have hpeuv_dvd : p ^ (eu + ev) ∣ ∏ b ∈ B₁, b := by
          have hy₀_B₁ : y₀ ∈ B₁ := Finset.mem_insert_self y₀ _
          have hy₁_B₁ : y₁ ∈ B₁ := Finset.mem_insert_of_mem (Finset.mem_insert_self y₁ B₀)
          have hsub2 : {y₀, y₁} ⊆ B₁ := by
            intro z hz
            rcases Finset.mem_insert.mp hz with hzy₀ | hz
            · rw [hzy₀]; exact hy₀_B₁
            · rw [Finset.mem_singleton.mp hz]; exact hy₁_B₁
          have hprod_pair : (p ^ eu * p ^ ev) ∣ ∏ z ∈ {y₀, y₁}, z := by
            rw [Finset.prod_pair hy₁_ne.symm]
            exact Nat.mul_dvd_mul (dvd_trans hpeu hy₀u) hy₁_pe
          rw [← pow_add] at hprod_pair
          exact dvd_trans hprod_pair (Finset.prod_dvd_prod_of_subset _ _ id hsub2)
        have hOcu_dvd : ((∏ z ∈ O, z) * cu) ∣ ∏ b ∈ B₁, b :=
          dvd_trans (Nat.mul_dvd_mul_left _ ⟨p ^ eu, by rw [Nat.mul_comm, hcu_mul]⟩) hO_u_dvd
        have hcop_cu : Nat.Coprime cu (p ^ (eu + ev)) :=
          ((hp.coprime_iff_not_dvd.mpr hcu_not_dvd).symm).pow_right _
        have hB₁_dvd : ((∏ z ∈ O, z) * cu * p ^ (eu + ev)) ∣ ∏ b ∈ B₁, b :=
          ((hcop_O_p (eu + ev)).mul_left hcop_cu).mul_dvd_of_dvd_of_dvd hOcu_dvd hpeuv_dvd
        have hcap : cv * (B₁.card + 1) ≤ M := by
          calc
            cv * (B₁.card + 1) ≤ (M / 9) * 9 := Nat.mul_le_mul hcvM9 (by omega)
            _ ≤ M := Nat.div_mul_le_self M 9
        obtain ⟨w, hwI, hwB₁, hwc⟩ :=
          exists_fresh_multiple_of_mul_le (x := x) (M := M) (B := B₁) hcv1 hcap
        refine ⟨insert w B₁, Finset.insert_subset_iff.mpr ⟨hwI, hB₁sub⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hwB₁]; omega
        · rw [hprodA_uv, ← hcu_mul, ← hcv_mul, Finset.prod_insert hwB₁, Nat.mul_comm w]
          have heq : (∏ z ∈ O, z) * (p ^ eu * cu * (p ^ ev * cv)) =
              ((∏ z ∈ O, z) * cu * p ^ (eu + ev)) * cv := by
            rw [pow_add]; ring
          rw [heq]
          exact Nat.mul_dvd_mul hB₁_dvd hwc
    rcases le_total (b.factorization p) (a.factorization p) with hle | hle
    · exact hncov (hG_pow a b haA hbA hab hpa hpb hle)
    · exact hncov (hG_pow b a hbA haA hab.symm hpb hpa hle)

/-- If two distinct elements `a ≠ b` satisfy `PacksThreeBins M (a * b)`, `A` is 9-coverable. -/
theorem coverable_of_three_bin_pair (h5 : HasPosUpperBound 5 6)
    {A : Finset ℕ} (hvalid : ValidInput 7 A) (hne : A.Nonempty)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hpack : PacksThreeBins (A.max' hne) (a * b)) (x : ℕ) :
    Coverable A x (A.max' hne) 9 := by
  set M := A.max' hne
  have hAleM : ∀ z ∈ A, z ≤ M := fun z hz => Finset.le_max' A z hz
  let G : Finset ℕ := {a, b}
  let O := A \ G
  have hGsub : G ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hza | hz
    · rw [hza]; exact ha
    · rw [Finset.mem_singleton.mp hz]; exact hb
  have hOcard : O.card = 5 := by
    have hA7 : A.card = 7 := hvalid.1
    have h1 : G.card + O.card = A.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
        show G ∪ O = A from by ext z; simp only [G, O, Finset.mem_union, Finset.mem_sdiff]; tauto]
    have hGc : G.card = 2 := Finset.card_pair hab
    omega
  have hOne : O.Nonempty := Finset.card_pos.mp (by omega)
  have hOmax : O.max' hOne ≤ M := Finset.max'_le O hOne M fun z hz => hAleM z (Finset.sdiff_subset hz)
  obtain ⟨B₀, hB₀sub, hB₀card, hB₀dvd⟩ :=
    coverable_subset Finset.sdiff_subset hvalid.2 hOne hOmax (by rw [hOcard]; exact h5) (x := x)
  rcases hpack with ⟨u₁, u₂, u₃, hu₁, hu₁M, hu₂, hu₂M, hu₃, hu₃M, hmul⟩
  have hcap : ∀ r, (hr : r < ([u₁, u₂, u₃] : List ℕ).length) →
      ([u₁, u₂, u₃] : List ℕ)[r] ≤ M / (B₀.card + 1 + r) := by
    intro r hr
    simp only [List.length_cons, List.length_nil] at hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl
    · exact le_trans hu₁M (Nat.div_le_div_left (by omega) (by omega))
    · exact le_trans hu₂M (Nat.div_le_div_left (by omega) (by omega))
    · exact le_trans hu₃M (Nat.div_le_div_left (by omega) (by omega))
  obtain ⟨B₁, hB₁sub, hB₁card, hB₁dvd⟩ :=
    coverable_mul_list [u₁, u₂, u₃] hB₀sub hB₀dvd
      (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> assumption)
      hcap
  refine ⟨B₁, hB₁sub, by simp only [List.length_cons, List.length_nil] at hB₁card; omega, ?_⟩
  have hprodA : ∏ z ∈ A, z = (∏ z ∈ O, z) * (a * b) := by
    have hdisj : Disjoint O G := disjoint_sdiff_self_left
    have hunion : O ∪ G = A := by ext z; simp only [G, O, Finset.mem_union, Finset.mem_sdiff]; tauto
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_pair hab]
  rw [hprodA, hmul]
  simpa [List.prod_cons, List.prod_nil, mul_one, Nat.mul_assoc] using hB₁dvd

/-- In a `513 ≤ M` counterexample with all prime divisors `≤ M/9`, every prime factor `p ≥ 11`
satisfies `M < 7 * p^2` and every `a ∈ A` has `largePrimeCount a ≤ 2`. -/
theorem large_prime_bounds
    (h5 : HasPosUpperBound 5 6) (h6 : HasPosUpperBound 6 8)
    {A : Finset ℕ} (hvalid : ValidInput 7 A) (hne : A.Nonempty) (hM513 : 513 ≤ A.max' hne)
    (hle9 : ∀ a ∈ A, ∀ p, Nat.Prime p → p ∣ a → p ≤ A.max' hne / 9)
    {x : ℕ} (hncov : ¬ Coverable A x (A.max' hne) 9) :
    (∀ a ∈ A, ∀ p, Nat.Prime p → 11 ≤ p → p ∣ a → A.max' hne < 7 * p ^ 2) ∧
    (∀ a ∈ A, largePrimeCount a ≤ 2) := by
  set M := A.max' hne
  have hsq : ∀ a ∈ A, ∀ p, Nat.Prime p → 11 ≤ p → p ∣ a → M < 7 * p ^ 2 := by
    intro a haA p hp hp11 hpa
    by_contra hle7
    have hp2_le : p * p ≤ M / 7 := by
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; linarith [show p ^ 2 = p * p by ring])
    have hpM9 : p ≤ M / 9 := hle9 a haA p hp hpa
    have h3 := prime_ge_11_divides_at_least_three h5 h6 hvalid hne hM513 hncov hp hp11 hpM9 ⟨a, haA, hpa⟩
    have hnot_eq : ∃ b ∈ A, b ≠ a ∧ p ∣ b := by
      have h3' : 3 ≤ (A.filter (Dvd.dvd p)).card := h3
      have herase : 2 ≤ ((A.filter (fun z => p ∣ z)).erase a).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨haA, hpa⟩)]
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((A.filter (fun z => p ∣ z)).erase a).card)
      exact ⟨b, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1,
        Finset.ne_of_mem_erase hb, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2⟩
    rcases hnot_eq with ⟨b, hbA, hba, hpb⟩
    have haM : a ≤ M := Finset.le_max' A a haA
    have hbM : b ≤ M := Finset.le_max' A b hbA
    have ha1 : 1 ≤ a := by have := hvalid.2 a haA; omega
    have hb1 : 1 ≤ b := by have := hvalid.2 b hbA; omega
    have hap1 : 1 ≤ a / p := Nat.div_pos (Nat.le_of_dvd ha1 hpa) hp.pos
    have hbp1 : 1 ≤ b / p := Nat.div_pos (Nat.le_of_dvd hb1 hpb) hp.pos
    have hap9 : a / p ≤ M / 9 := by simpa using large_c_le_ninth (e := 1) haM hp11 le_rfl (by simpa using hpa)
    have hap8 : a / p ≤ M / 8 := le_trans hap9
      (Nat.div_le_div_left (by omega : 8 ≤ 9) (by omega : 0 < 8))
    have hbp9 : b / p ≤ M / 9 := by simpa using large_c_le_ninth (e := 1) hbM hp11 le_rfl (by simpa using hpb)
    have hpack : PacksThreeBins M (a * b) := by
      refine ⟨p * p, a / p, b / p, Nat.mul_pos hp.pos hp.pos, hp2_le, hap1, hap8, hbp1, hbp9, ?_⟩
      calc
        a * b = (p * (a / p)) * (p * (b / p)) := by rw [Nat.mul_div_cancel' hpa, Nat.mul_div_cancel' hpb]
        _ = (p * p) * (a / p) * (b / p) := by ring
    exact hncov (coverable_of_three_bin_pair h5 hvalid hne haA hbA hba.symm hpack x)
  refine ⟨hsq, ?_⟩
  intro a haA
  by_contra h3
  let ps := a.primeFactorsList.filter (fun p => decide (11 ≤ p))
  have hplen : 3 ≤ ps.length := by simpa [largePrimeCount, ps] using Nat.succ_le_of_lt (Nat.lt_of_not_ge h3)
  rcases List.exists_cons_of_length_pos (by omega : 0 < ps.length) with ⟨p₁, r₁, hr₁⟩
  have hr₁len : 2 ≤ r₁.length := by rw [hr₁, List.length_cons] at hplen; omega
  rcases List.exists_cons_of_length_pos (by omega : 0 < r₁.length) with ⟨p₂, r₂, hr₂⟩
  have hr₂len : 1 ≤ r₂.length := by rw [hr₂, List.length_cons] at hr₁len; omega
  rcases List.exists_cons_of_length_pos (by omega : 0 < r₂.length) with ⟨p₃, r₃, hr₃⟩
  have hsub : ([p₁, p₂, p₃] : List ℕ).Sublist ps := by
    rw [hr₁, hr₂, hr₃]
    exact List.Sublist.cons_cons p₁ (List.Sublist.cons_cons p₂ (List.Sublist.cons_cons p₃ (List.nil_sublist _)))
  have hps_sub : ps.Sublist a.primeFactorsList := List.filter_sublist
  have h3sub : ([p₁, p₂, p₃] : List ℕ).Sublist a.primeFactorsList := hsub.trans hps_sub
  have ha_ne : a ≠ 0 := by have := hvalid.2 a haA; omega
  have hdvd : p₁ * p₂ * p₃ ∣ a := by
    have hp := sublist_prod_dvd h3sub
    rw [Nat.prod_primeFactorsList ha_ne] at hp
    simpa [List.prod_cons, Nat.mul_assoc] using hp
  have hmem_info : ∀ p ∈ [p₁, p₂, p₃], Nat.Prime p ∧ 11 ≤ p ∧ p ∣ a := by
    intro p hp_in
    have hmem_ps : p ∈ ps := hsub.subset hp_in
    rw [List.mem_filter] at hmem_ps
    have hmem_pfl := (Nat.mem_primeFactorsList ha_ne).mp hmem_ps.1
    exact ⟨hmem_pfl.1, decide_eq_true_eq.mp hmem_ps.2, hmem_pfl.2⟩
  obtain ⟨hp₁, h11_1, hda_1⟩ := hmem_info p₁ (by simp)
  obtain ⟨hp₂, h11_2, hda_2⟩ := hmem_info p₂ (by simp)
  obtain ⟨hp₃, h11_3, hda_3⟩ := hmem_info p₃ (by simp)
  have hm₁ : M < 7 * p₁ ^ 2 := hsq a haA p₁ hp₁ h11_1 hda_1
  have hm₂ : M < 7 * p₂ ^ 2 := hsq a haA p₂ hp₂ h11_2 hda_2
  have hm₃ : M < 7 * p₃ ^ 2 := hsq a haA p₃ hp₃ h11_3 hda_3
  have haM : a ≤ M := Finset.le_max' A a haA
  have hprod_le : p₁ * p₂ * p₃ ≤ M := le_trans (Nat.le_of_dvd (by omega) hdvd) haM
  have hM3 : M ^ 3 < 343 * (p₁ * p₂ * p₃) ^ 2 := by
    have h12 : M * M < (7 * p₁ ^ 2) * (7 * p₂ ^ 2) := by nlinarith
    have h123 : M * M * M < (7 * p₁ ^ 2) * (7 * p₂ ^ 2) * (7 * p₃ ^ 2) := by nlinarith
    linarith [show M ^ 3 = M * M * M by ring,
      show (7 * p₁ ^ 2) * (7 * p₂ ^ 2) * (7 * p₃ ^ 2) = 343 * (p₁ * p₂ * p₃) ^ 2 by ring]
  have h343 : 343 * (p₁ * p₂ * p₃) ^ 2 ≤ 343 * M ^ 2 :=
    Nat.mul_le_mul_left 343 (Nat.pow_le_pow_left hprod_le 2)
  nlinarith [show M ^ 3 = M * M ^ 2 by ring]

private def greedyStep (M : ℕ) (b7 b8 b9 : List ℕ) : List ℕ → Option (List ℕ × List ℕ × List ℕ)
  | [] => some (b7, b8, b9)
  | r :: rest =>
    if b7.prod * r ≤ M / 7 then greedyStep M (r :: b7) b8 b9 rest
    else if b8.prod * r ≤ M / 8 then greedyStep M b7 (r :: b8) b9 rest
    else if b9.prod * r ≤ M / 9 then greedyStep M b7 b8 (r :: b9) rest
    else none

private lemma greedyStep_some {M : ℕ} :
    ∀ rest b7 b8 b9 q7 q8 q9,
      greedyStep M b7 b8 b9 rest = some (q7, q8, q9) →
      1 ≤ b7.prod → b7.prod ≤ M / 7 →
      1 ≤ b8.prod → b8.prod ≤ M / 8 →
      1 ≤ b9.prod → b9.prod ≤ M / 9 →
      (∀ p ∈ rest, Nat.Prime p) →
      1 ≤ q7.prod ∧ q7.prod ≤ M / 7 ∧ 1 ≤ q8.prod ∧ q8.prod ≤ M / 8 ∧
      1 ≤ q9.prod ∧ q9.prod ≤ M / 9 ∧ q7.prod * q8.prod * q9.prod = b7.prod * b8.prod * b9.prod * rest.prod
  | [], b7, b8, b9, q7, q8, q9, h, h71, h7M, h81, h8M, h91, h9M, _ => by
    simp only [greedyStep, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    refine ⟨h71, h7M, h81, h8M, h91, h9M, by simp⟩
  | r :: rest, b7, b8, b9, q7, q8, q9, h, h71, h7M, h81, h8M, h91, h9M, hprimes => by
    have hr_prime : Nat.Prime r := hprimes r (by simp)
    have hr1 : 1 ≤ r := hr_prime.one_lt.le
    have hrest_primes : ∀ p ∈ rest, Nat.Prime p := fun p hp => hprimes p (by simp [hp])
    dsimp [greedyStep] at h
    split_ifs at h with c7 c8 c9
    · obtain ⟨a1, a2, a3, a4, a5, a6, heq⟩ :=
        greedyStep_some rest (r :: b7) b8 b9 q7 q8 q9 h
          (by simp only [List.prod_cons]; exact Nat.mul_pos hr1 h71)
          (by simpa [List.prod_cons, Nat.mul_comm r] using c7)
          h81 h8M h91 h9M hrest_primes
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      rw [heq, List.prod_cons, List.prod_cons]
      ring
    · obtain ⟨a1, a2, a3, a4, a5, a6, heq⟩ :=
        greedyStep_some rest b7 (r :: b8) b9 q7 q8 q9 h
          h71 h7M
          (by simp only [List.prod_cons]; exact Nat.mul_pos hr1 h81)
          (by simpa [List.prod_cons, Nat.mul_comm r] using c8)
          h91 h9M hrest_primes
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      rw [heq, List.prod_cons, List.prod_cons]
      ring
    · obtain ⟨a1, a2, a3, a4, a5, a6, heq⟩ :=
        greedyStep_some rest b7 b8 (r :: b9) q7 q8 q9 h
          h71 h7M h81 h8M
          (by simp only [List.prod_cons]; exact Nat.mul_pos hr1 h91)
          (by simpa [List.prod_cons, Nat.mul_comm r] using c9)
          hrest_primes
      refine ⟨a1, a2, a3, a4, a5, a6, ?_⟩
      rw [heq, List.prod_cons, List.prod_cons]
      ring

/-- Descending insertion into a sorted list. -/
def insDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insDesc x ys

/-- Structural descending insertion sort (computable inside Lean's kernel). -/
def sortDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insDesc x (sortDesc xs)

/-- Total `n`-th element of a `List ℕ` defaulting to `0`. -/
def nthOr0 : ℕ → List ℕ → ℕ
  | _, [] => 0
  | 0, x :: _ => x
  | n + 1, _ :: xs => nthOr0 n xs

lemma insDesc_perm (x : ℕ) : ∀ xs : List ℕ, (insDesc x xs).Perm (x :: xs)
  | [] => .refl _
  | y :: ys => by
    dsimp [insDesc]
    split_ifs
    · exact .refl _
    · exact (List.Perm.cons y (insDesc_perm x ys)).trans (List.Perm.swap x y ys)

lemma sortDesc_perm : ∀ xs : List ℕ, (sortDesc xs).Perm xs
  | [] => .refl _
  | x :: xs => (insDesc_perm x (sortDesc xs)).trans (List.Perm.cons x (sortDesc_perm xs))

lemma insDesc_sorted (x : ℕ) : ∀ {xs : List ℕ}, xs.Pairwise (· ≥ ·) → (insDesc x xs).Pairwise (· ≥ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    dsimp [insDesc]
    split_ifs with hxy
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, List.pairwise_cons.mpr ⟨h.1, h.2⟩⟩
      rcases List.mem_cons.mp hz with rfl | hzy
      · exact hxy
      · exact le_trans (h.1 z hzy) hxy
    · rw [List.pairwise_cons] at h ⊢
      refine ⟨fun z hz => ?_, insDesc_sorted x h.2⟩
      have hz' := (insDesc_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hzy
      · omega
      · exact h.1 z hzy

lemma sortDesc_sorted : ∀ xs : List ℕ, (sortDesc xs).Pairwise (· ≥ ·)
  | [] => .nil
  | x :: xs => insDesc_sorted x (sortDesc_sorted xs)

private lemma list_prod_pos : ∀ {l : List ℕ}, (∀ p ∈ l, 1 ≤ p) → 1 ≤ l.prod
  | [], _ => le_rfl
  | x :: xs, hx => by
    rw [List.prod_cons]
    exact Nat.mul_pos (hx x (by simp)) (list_prod_pos fun q hq => hx q (by simp [hq]))

private lemma mul_lt_prod_lt_M3 {M p7 p8 p9 r : ℕ}
    (h7 : M < 7 * (p7 * r)) (h8 : M < 8 * (p8 * r)) (h9 : M < 9 * (p9 * r)) :
    M ^ 3 < 504 * r ^ 2 * (p7 * p8 * p9 * r) := by
  have h12 : M * M < (7 * (p7 * r)) * (8 * (p8 * r)) := by nlinarith
  have h123 : M * M * M < (7 * (p7 * r)) * (8 * (p8 * r)) * (9 * (p9 * r)) := by nlinarith
  linarith [show M ^ 3 = M * M * M by ring,
    show (7 * (p7 * r)) * (8 * (p8 * r)) * (9 * (p9 * r)) = 504 * r ^ 2 * (p7 * p8 * p9 * r) by ring]

private lemma greedyStep_none_absurd {M : ℕ} :
    ∀ rest b7 b8 b9 : List ℕ,
      greedyStep M b7 b8 b9 rest = none →
      rest.Pairwise (· ≥ ·) →
      (∀ p ∈ b7 ++ b8 ++ b9, ∀ q ∈ rest, q ≤ p) →
      (∀ p ∈ b7 ++ b8 ++ b9 ++ rest, Nat.Prime p ∧ p ≤ M / 9) →
      ((b7 ++ b8 ++ b9 ++ rest).filter (fun p => decide (11 ≤ p))).length ≤ 3 →
      513 ≤ M →
      24696 * (b7.prod * b8.prod * b9.prod * rest.prod) ≤ M ^ 3 →
      False
  | [], b7, b8, b9, h, _, _, _, _, _, _ => by simp [greedyStep] at h
  | r :: rest, b7, b8, b9, h, hpair, hdom, hprimes, hcnt, hM513, hineq => by
    dsimp [greedyStep] at h
    have hr_info : Nat.Prime r ∧ r ≤ M / 9 := hprimes r (by simp)
    have hr_prime := hr_info.1
    have hrM9 := hr_info.2
    rw [List.pairwise_cons] at hpair
    have hrest_pair := hpair.2
    have hr_ge_rest : ∀ q ∈ rest, q ≤ r := hpair.1
    split_ifs at h with c7 c8 c9
    · have hdom' : ∀ p ∈ (r :: b7) ++ b8 ++ b9, ∀ q ∈ rest, q ≤ p := by
        intro p hp q hq
        simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with ((rfl | hp7) | hp8) | hp9
        · exact hr_ge_rest q hq
        · exact hdom p (by simp [hp7]) q (by simp [hq])
        · exact hdom p (by simp [hp8]) q (by simp [hq])
        · exact hdom p (by simp [hp9]) q (by simp [hq])
      have hperm : ((r :: b7) ++ b8 ++ b9 ++ rest).Perm (b7 ++ b8 ++ b9 ++ (r :: rest)) := by
        simpa [List.append_assoc] using (List.perm_middle (l₁ := b7 ++ b8 ++ b9) (a := r) (l₂ := rest)).symm
      have hprimes' : ∀ p ∈ (r :: b7) ++ b8 ++ b9 ++ rest, Nat.Prime p ∧ p ≤ M / 9 :=
        fun p hp => hprimes p (hperm.subset hp)
      have hcnt' : (((r :: b7) ++ b8 ++ b9 ++ rest).filter (fun p => decide (11 ≤ p))).length ≤ 3 := by
        rw [(hperm.filter _).length_eq]; exact hcnt
      have hineq' : 24696 * ((r :: b7).prod * b8.prod * b9.prod * rest.prod) ≤ M ^ 3 := by
        simp only [List.prod_cons] at hineq ⊢
        linarith [show (r * b7.prod) * b8.prod * b9.prod * rest.prod =
          b7.prod * b8.prod * b9.prod * (r * rest.prod) by ring]
      exact greedyStep_none_absurd rest (r :: b7) b8 b9 h hrest_pair hdom' hprimes' hcnt' hM513 hineq'
    · have hdom' : ∀ p ∈ b7 ++ (r :: b8) ++ b9, ∀ q ∈ rest, q ≤ p := by
        intro p hp q hq
        simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with (hp7 | (rfl | hp8)) | hp9
        · exact hdom p (by simp [hp7]) q (by simp [hq])
        · exact hr_ge_rest q hq
        · exact hdom p (by simp [hp8]) q (by simp [hq])
        · exact hdom p (by simp [hp9]) q (by simp [hq])
      have hperm : (b7 ++ (r :: b8) ++ b9 ++ rest).Perm (b7 ++ b8 ++ b9 ++ (r :: rest)) := by
        have h1 : (b7 ++ (r :: b8) ++ b9 ++ rest).Perm (r :: (b7 ++ b8 ++ b9 ++ rest)) := by
          simpa [List.append_assoc] using (List.perm_middle (l₁ := b7) (a := r) (l₂ := b8 ++ b9 ++ rest)).symm
        exact h1.trans (by simpa [List.append_assoc] using (List.perm_middle (l₁ := b7 ++ b8 ++ b9) (a := r) (l₂ := rest)).symm)
      have hprimes' : ∀ p ∈ b7 ++ (r :: b8) ++ b9 ++ rest, Nat.Prime p ∧ p ≤ M / 9 :=
        fun p hp => hprimes p (hperm.subset hp)
      have hcnt' : ((b7 ++ (r :: b8) ++ b9 ++ rest).filter (fun p => decide (11 ≤ p))).length ≤ 3 := by
        rw [(hperm.filter _).length_eq]; exact hcnt
      have hineq' : 24696 * (b7.prod * (r :: b8).prod * b9.prod * rest.prod) ≤ M ^ 3 := by
        simp only [List.prod_cons] at hineq ⊢
        linarith [show b7.prod * (r * b8.prod) * b9.prod * rest.prod =
          b7.prod * b8.prod * b9.prod * (r * rest.prod) by ring]
      exact greedyStep_none_absurd rest b7 (r :: b8) b9 h hrest_pair hdom' hprimes' hcnt' hM513 hineq'
    · have hdom' : ∀ p ∈ b7 ++ b8 ++ (r :: b9), ∀ q ∈ rest, q ≤ p := by
        intro p hp q hq
        simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with (hp7 | hp8) | (rfl | hp9)
        · exact hdom p (by simp [hp7]) q (by simp [hq])
        · exact hdom p (by simp [hp8]) q (by simp [hq])
        · exact hr_ge_rest q hq
        · exact hdom p (by simp [hp9]) q (by simp [hq])
      have hperm : (b7 ++ b8 ++ (r :: b9) ++ rest).Perm (b7 ++ b8 ++ b9 ++ (r :: rest)) := by
        have h1 : (b7 ++ b8 ++ (r :: b9) ++ rest).Perm (r :: (b7 ++ b8 ++ b9 ++ rest)) := by
          rw [List.append_assoc (b7 ++ b8) (r :: b9) rest, List.cons_append,
            List.append_assoc (b7 ++ b8) b9 rest]
          exact List.perm_middle (l₁ := b7 ++ b8) (a := r) (l₂ := b9 ++ rest)
        exact h1.trans (by simpa [List.append_assoc] using (List.perm_middle (l₁ := b7 ++ b8 ++ b9) (a := r) (l₂ := rest)).symm)
      have hprimes' : ∀ p ∈ b7 ++ b8 ++ (r :: b9) ++ rest, Nat.Prime p ∧ p ≤ M / 9 :=
        fun p hp => hprimes p (hperm.subset hp)
      have hcnt' : ((b7 ++ b8 ++ (r :: b9) ++ rest).filter (fun p => decide (11 ≤ p))).length ≤ 3 := by
        rw [(hperm.filter _).length_eq]; exact hcnt
      have hineq' : 24696 * (b7.prod * b8.prod * (r :: b9).prod * rest.prod) ≤ M ^ 3 := by
        simp only [List.prod_cons] at hineq ⊢
        linarith [show b7.prod * b8.prod * (r * b9.prod) * rest.prod =
          b7.prod * b8.prod * b9.prod * (r * rest.prod) by ring]
      exact greedyStep_none_absurd rest b7 b8 (r :: b9) h hrest_pair hdom' hprimes' hcnt' hM513 hineq'
    · have hb7ne : b7 ≠ [] := by intro h0; subst h0; simp at c7; omega
      have hb8ne : b8 ≠ [] := by intro h0; subst h0; simp at c8; omega
      have hb9ne : b9 ≠ [] := by intro h0; subst h0; simp at c9; omega
      have hb7len : 1 ≤ b7.length := List.length_pos_of_ne_nil hb7ne
      have hb8len : 1 ≤ b8.length := List.length_pos_of_ne_nil hb8ne
      have hb9len : 1 ≤ b9.length := List.length_pos_of_ne_nil hb9ne
      have hr7 : r ≤ 7 := by
        by_contra hr8
        have hr11 : 11 ≤ r := by
          have : r = 8 ∨ r = 9 ∨ r = 10 ∨ 11 ≤ r := by omega
          rcases this with rfl | rfl | rfl | h11
          · exact absurd hr_prime (by decide)
          · exact absurd hr_prime (by decide)
          · exact absurd hr_prime (by decide)
          · exact h11
        have hsub : (b7 ++ b8 ++ b9 ++ [r]).Sublist (b7 ++ b8 ++ b9 ++ (r :: rest)) :=
          (List.Sublist.refl _).append (List.singleton_sublist.mpr (by simp))
        have hall11 : ∀ p ∈ b7 ++ b8 ++ b9 ++ [r], decide (11 ≤ p) = true := by
          intro p hp
          rw [decide_eq_true_eq]
          simp only [List.mem_append, List.mem_singleton] at hp
          rcases hp with ((hp | hp) | hp) | rfl
          · exact le_trans hr11 (hdom p (by simp [hp]) r (by simp))
          · exact le_trans hr11 (hdom p (by simp [hp]) r (by simp))
          · exact le_trans hr11 (hdom p (by simp [hp]) r (by simp))
          · exact hr11
        have hfilt_eq : (b7 ++ b8 ++ b9 ++ [r]).filter (fun p => decide (11 ≤ p)) =
            b7 ++ b8 ++ b9 ++ [r] := List.filter_eq_self.mpr hall11
        have hle3 : (b7 ++ b8 ++ b9 ++ [r]).length ≤ 3 := by
          rw [← hfilt_eq]
          exact le_trans (hsub.filter _).length_le hcnt
        simp only [List.length_append, List.length_cons, List.length_nil] at hle3
        omega
      have hM7 : M < 7 * (b7.prod * r) := by
        have h1 : M / 7 + 1 ≤ b7.prod * r := Nat.lt_of_not_ge c7
        have hdiv := Nat.div_add_mod M 7
        have hmod := Nat.mod_lt M (by omega : 0 < 7)
        omega
      have hM8 : M < 8 * (b8.prod * r) := by
        have h1 : M / 8 + 1 ≤ b8.prod * r := Nat.lt_of_not_ge c8
        have hdiv := Nat.div_add_mod M 8
        have hmod := Nat.mod_lt M (by omega : 0 < 8)
        omega
      have hM9 : M < 9 * (b9.prod * r) := by
        have h1 : M / 9 + 1 ≤ b9.prod * r := Nat.lt_of_not_ge c9
        have hdiv := Nat.div_add_mod M 9
        have hmod := Nat.mod_lt M (by omega : 0 < 9)
        omega
      have hM3_lt := mul_lt_prod_lt_M3 hM7 hM8 hM9
      have hr2_49 : r ^ 2 ≤ 49 := by nlinarith
      have hrest1 : 1 ≤ rest.prod := list_prod_pos fun p hp => (hprimes p (by simp [hp])).1.pos
      have hbig : 504 * r ^ 2 * (b7.prod * b8.prod * b9.prod * r) ≤
          24696 * (b7.prod * b8.prod * b9.prod * (r :: rest).prod) := by
        have h1 : 504 * r ^ 2 ≤ 24696 := by linarith
        have h2 : b7.prod * b8.prod * b9.prod * r ≤
            b7.prod * b8.prod * b9.prod * (r * rest.prod) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right r hrest1)
        simpa [List.prod_cons] using Nat.mul_le_mul h1 h2
      rw [List.prod_cons] at hbig hineq
      omega

/-- Greedy descending prime-factor 3-bin packing soundness theorem (`24696 * n ≤ M^3`). -/
theorem greedy_three_bin_pack {M a b : ℕ} (hM513 : 513 ≤ M)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (hle9 : ∀ p, Nat.Prime p → p ∣ a * b → p ≤ M / 9)
    (hlarge : largePrimeCount (a * b) ≤ 3)
    (hineq : 24696 * (a * b) ≤ M ^ 3) :
    PacksThreeBins M (a * b) := by
  let L := sortDesc (a * b).primeFactorsList
  have hab_ne : a * b ≠ 0 := Nat.ne_of_gt (Nat.mul_pos ha1 hb1)
  have hLperm : L.Perm (a * b).primeFactorsList := sortDesc_perm _
  have hLprod : L.prod = a * b := by
    rw [hLperm.prod_eq, Nat.prod_primeFactorsList hab_ne]
  have hLprimes : ∀ p ∈ L, Nat.Prime p ∧ p ≤ M / 9 := by
    intro p hp
    have hmem := (Nat.mem_primeFactorsList hab_ne).mp (hLperm.subset hp)
    exact ⟨hmem.1, hle9 p hmem.1 hmem.2⟩
  have hLcnt : (L.filter (fun p => decide (11 ≤ p))).length ≤ 3 := by
    dsimp [largePrimeCount] at hlarge
    rw [(hLperm.filter _).length_eq]
    exact hlarge
  cases hres : greedyStep M [] [] [] L with
  | none =>
    exact False.elim (greedyStep_none_absurd L [] [] [] hres (sortDesc_sorted _)
      (fun _ hp => False.elim (List.not_mem_nil hp)) (by simpa using hLprimes) (by simpa using hLcnt)
      hM513 (by simpa [hLprod] using hineq))
  | some q =>
    rcases q with ⟨q7, q8, q9⟩
    obtain ⟨a1, a2, a3, a4, a5, a6, heq⟩ :=
      greedyStep_some L [] [] [] q7 q8 q9 hres (by simp) (Nat.div_pos (by omega) (by omega))
        (by simp) (Nat.div_pos (by omega) (by omega)) (by simp) (Nat.div_pos (by omega) (by omega))
        (fun p hp => (hLprimes p hp).1)
    refine ⟨q7.prod, q8.prod, q9.prod, a1, a2, a3, a4, a5, a6, ?_⟩
    simpa [hLprod] using heq.symm

/-- For `M ≥ 12348`, assuming the `12348 ≤ M ≤ 24695` pair certificate, every element
`a ∈ A` in a counterexample factors as `c * u * v` with `1 ≤ c ≤ 6` and large primes `u, v`. -/
theorem two_large_primes_per_element
    (h5 : HasPosUpperBound 5 6) (h6 : HasPosUpperBound 6 8)
    (hPairMid : ∀ M a b : ℕ, 12348 ≤ M → M ≤ 24695 → 2 ≤ a → a ≤ M → 2 ≤ b → b ≤ M → a ≠ b →
      (∀ p, Nat.Prime p → p ∣ a * b → p ≤ M / 9) →
      (∀ p, Nat.Prime p → 11 ≤ p → p ∣ a * b → M < 7 * p ^ 2) →
      largePrimeCount (a * b) ≤ 3 → PacksThreeBins M (a * b))
    {A : Finset ℕ} (hvalid : ValidInput 7 A) (hne : A.Nonempty) (hM12348 : 12348 ≤ A.max' hne)
    (hle9 : ∀ a ∈ A, ∀ p, Nat.Prime p → p ∣ a → p ≤ A.max' hne / 9)
    {x : ℕ} (hncov : ¬ Coverable A x (A.max' hne) 9) :
    ∀ a ∈ A, ∃ c u v, 1 ≤ c ∧ c ≤ 6 ∧ Nat.Prime u ∧ Nat.Prime v ∧
      11 ≤ u ∧ 11 ≤ v ∧ u ≤ A.max' hne / 9 ∧ v ≤ A.max' hne / 9 ∧
      A.max' hne < 7 * u ^ 2 ∧ A.max' hne < 7 * v ^ 2 ∧ u ≤ v ∧ a = c * u * v := by
  set M := A.max' hne
  have hM513 : 513 ≤ M := by omega
  obtain ⟨hsq, hcnt2⟩ := large_prime_bounds h5 h6 hvalid hne hM513 hle9 hncov
  have ha_eq2 : ∀ a ∈ A, largePrimeCount a = 2 := by
    intro a haA
    by_contra hne2
    have hle1 : largePrimeCount a ≤ 1 := by have := hcnt2 a haA; omega
    have hother : ∃ b ∈ A, b ≠ a := by
      have herase : 6 = (A.erase a).card := by rw [Finset.card_erase_of_mem haA, hvalid.1]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a).card)
      exact ⟨b, Finset.mem_of_mem_erase hb, Finset.ne_of_mem_erase hb⟩
    rcases hother with ⟨b, hbA, hba⟩
    have ha_ne : a ≠ 0 := by have := hvalid.2 a haA; omega
    have hb_ne : b ≠ 0 := by have := hvalid.2 b hbA; omega
    have hcnt3 : largePrimeCount (a * b) ≤ 3 := by
      rw [largePrimeCount_mul ha_ne hb_ne]
      have := hcnt2 b hbA
      omega
    have hle9_ab : ∀ p, Nat.Prime p → p ∣ a * b → p ≤ M / 9 := by
      intro p hp hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hpb
      · exact hle9 a haA p hp hpa
      · exact hle9 b hbA p hp hpb
    have hsq_ab : ∀ p, Nat.Prime p → 11 ≤ p → p ∣ a * b → M < 7 * p ^ 2 := by
      intro p hp hp11 hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hpb
      · exact hsq a haA p hp hp11 hpa
      · exact hsq b hbA p hp hp11 hpb
    have haM : a ≤ M := Finset.le_max' A a haA
    have hbM : b ≤ M := Finset.le_max' A b hbA
    have hpack : PacksThreeBins M (a * b) := by
      by_cases hbig : 24696 ≤ M
      · have hineq : 24696 * (a * b) ≤ M ^ 3 := by
          have habM2 : a * b ≤ M ^ 2 := by nlinarith
          nlinarith [show M ^ 3 = M * M ^ 2 by ring]
        exact greedy_three_bin_pack hM513 (by omega) (by omega) hle9_ab hcnt3 hineq
      · exact hPairMid M a b hM12348 (by omega) (hvalid.2 a haA) haM (hvalid.2 b hbA) hbM hba.symm
          hle9_ab hsq_ab hcnt3
    exact hncov (coverable_of_three_bin_pair h5 hvalid hne haA hbA hba.symm hpack x)
  intro a haA
  have h2 := ha_eq2 a haA
  let ps := a.primeFactorsList.filter (fun p => decide (11 ≤ p))
  have hplen : ps.length = 2 := h2
  rcases List.exists_cons_of_length_pos (by omega : 0 < ps.length) with ⟨p₁, r₁, hr₁⟩
  have hr₁len : r₁.length = 1 := by rw [hr₁, List.length_cons] at hplen; omega
  rcases List.exists_cons_of_length_pos (by omega : 0 < r₁.length) with ⟨p₂, r₂, hr₂⟩
  have hr₂_nil : r₂ = [] := List.length_eq_zero_iff.mp (by rw [hr₂, List.length_cons] at hr₁len; omega)
  subst hr₂_nil
  have hsub : ([p₁, p₂] : List ℕ).Sublist a.primeFactorsList := by
    have : ps = [p₁, p₂] := by rw [hr₁, hr₂]
    rw [← this]
    exact List.filter_sublist
  have ha_ne : a ≠ 0 := by have := hvalid.2 a haA; omega
  have hdvd : p₁ * p₂ ∣ a := by
    have hp := sublist_prod_dvd hsub
    rw [Nat.prod_primeFactorsList ha_ne] at hp
    simpa [List.prod_cons, Nat.mul_assoc] using hp
  have hp₁_mem : p₁ ∈ ps := by rw [hr₁]; simp
  have hp₂_mem : p₂ ∈ ps := by rw [hr₁, hr₂]; simp
  rw [List.mem_filter] at hp₁_mem hp₂_mem
  have h1 := (Nat.mem_primeFactorsList ha_ne).mp hp₁_mem.1
  have h2' := (Nat.mem_primeFactorsList ha_ne).mp hp₂_mem.1
  have h11_1 : 11 ≤ p₁ := decide_eq_true_eq.mp hp₁_mem.2
  have h11_2 : 11 ≤ p₂ := decide_eq_true_eq.mp hp₂_mem.2
  have hle9_1 := hle9 a haA p₁ h1.1 h1.2
  have hle9_2 := hle9 a haA p₂ h2'.1 h2'.2
  have hsq1 := hsq a haA p₁ h1.1 h11_1 h1.2
  have hsq2 := hsq a haA p₂ h2'.1 h11_2 h2'.2
  let c := a / (p₁ * p₂)
  have hcmul : (p₁ * p₂) * c = a := Nat.mul_div_cancel' hdvd
  have hc1 : 1 ≤ c := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.mul_pos h1.1.pos h2'.1.pos)
  have haM : a ≤ M := Finset.le_max' A a haA
  have hM_lt_7uv : M ^ 2 < 49 * (p₁ * p₂) ^ 2 := by
    have : M * M < (7 * p₁ ^ 2) * (7 * p₂ ^ 2) := by nlinarith
    linarith [show M ^ 2 = M * M by ring, show (7 * p₁ ^ 2) * (7 * p₂ ^ 2) = 49 * (p₁ * p₂) ^ 2 by ring]
  have hM_lt_7 : M < 7 * (p₁ * p₂) := by
    nlinarith
  have hc6 : c ≤ 6 := by
    by_contra h7
    have : 7 * (p₁ * p₂) ≤ a := by
      rw [← hcmul, Nat.mul_comm 7 (p₁ * p₂)]
      exact Nat.mul_le_mul_left (p₁ * p₂) (by omega)
    omega
  rcases le_total p₁ p₂ with hp_le | hp_le
  · exact ⟨c, p₁, p₂, hc1, hc6, h1.1, h2'.1, h11_1, h11_2, hle9_1, hle9_2, hsq1, hsq2, hp_le, by rw [← hcmul]; ring⟩
  · exact ⟨c, p₂, p₁, hc1, hc6, h2'.1, h1.1, h11_2, h11_1, hle9_2, hle9_1, hsq2, hsq1, hp_le, by rw [← hcmul]; ring⟩

/-- `3600`-scaled upper bound `R_i`. -/
def scaledR (c c3 : ℕ) : ℕ := 25200 / (max c c3 * max c c3)

/-- `3600`-scaled upper bound `S_i`. -/
def scaledS (c c3 : ℕ) : ℕ := min (scaledR c c3) (3600 / c)

/-- Top 4 scaled upper bounds out of 14, sorted descending. -/
def top4Bounds (cs : List ℕ) : List ℕ :=
  let c3 := nthOr0 2 cs
  let all := cs.flatMap fun c => [scaledR c c3, scaledS c c3]
  (sortDesc all).take 4

/-- Precomputed verified table of conservative integer slot capacities for each `(k, B)` pair. -/
def capTable (k B : ℕ) : ℕ :=
  match k, B with
  | 6, 25200 => 7 | 6, 6300 => 14 | 6, 3600 => 18 | 6, 2800 => 21 | 6, 1800 => 26
  | 6, 1575 => 28 | 6, 1200 => 32 | 6, 1008 => 35 | 6, 900 => 37 | 6, 720 => 41
  | 6, 700 => 42 | 6, 600 => 45
  | 7, 25200 => 6 | 7, 6300 => 12 | 7, 3600 => 15 | 7, 2800 => 18 | 7, 1800 => 22
  | 7, 1575 => 24 | 7, 1200 => 27 | 7, 1008 => 30 | 7, 900 => 31 | 7, 720 => 35
  | 7, 700 => 36 | 7, 600 => 38
  | 8, 25200 => 5 | 8, 6300 => 10 | 8, 3600 => 13 | 8, 2800 => 15 | 8, 1800 => 19
  | 8, 1575 => 21 | 8, 1200 => 24 | 8, 1008 => 26 | 8, 900 => 27 | 8, 720 => 31
  | 8, 700 => 31 | 8, 600 => 34
  | 9, 25200 => 4 | 9, 6300 => 9 | 9, 3600 => 12 | 9, 2800 => 14 | 9, 1800 => 17
  | 9, 1575 => 18 | 9, 1200 => 21 | 9, 1008 => 23 | 9, 900 => 24 | 9, 720 => 27
  | 9, 700 => 28 | 9, 600 => 30
  | _, _ => 0

private lemma capTable_sound : ∀ k B, 1 ≤ capTable k B →
    (capTable k B) ^ 2 * (k * k * B) ≤ 44452800 ∧ 1 ≤ B := by
  intro k B h
  rcases (by omega : k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k < 6 ∨ 10 ≤ k) with
    rfl | rfl | rfl | rfl | hk | hk
  · all_goals
    rcases (by omega : B = 25200 ∨ B = 6300 ∨ B = 3600 ∨ B = 2800 ∨ B = 1800 ∨ B = 1575 ∨
      B = 1200 ∨ B = 1008 ∨ B = 900 ∨ B = 720 ∨ B = 700 ∨ B = 600 ∨
      (B ≠ 25200 ∧ B ≠ 6300 ∧ B ≠ 3600 ∧ B ≠ 2800 ∧ B ≠ 1800 ∧ B ≠ 1575 ∧ B ≠ 1200 ∧
       B ≠ 1008 ∧ B ≠ 900 ∧ B ≠ 720 ∧ B ≠ 700 ∧ B ≠ 600)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    all_goals try exact by decide
    all_goals (simp [capTable, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] at h)
  · all_goals
    rcases (by omega : B = 25200 ∨ B = 6300 ∨ B = 3600 ∨ B = 2800 ∨ B = 1800 ∨ B = 1575 ∨
      B = 1200 ∨ B = 1008 ∨ B = 900 ∨ B = 720 ∨ B = 700 ∨ B = 600 ∨
      (B ≠ 25200 ∧ B ≠ 6300 ∧ B ≠ 3600 ∧ B ≠ 2800 ∧ B ≠ 1800 ∧ B ≠ 1575 ∧ B ≠ 1200 ∧
       B ≠ 1008 ∧ B ≠ 900 ∧ B ≠ 720 ∧ B ≠ 700 ∧ B ≠ 600)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    all_goals try exact by decide
    all_goals (simp [capTable, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] at h)
  · all_goals
    rcases (by omega : B = 25200 ∨ B = 6300 ∨ B = 3600 ∨ B = 2800 ∨ B = 1800 ∨ B = 1575 ∨
      B = 1200 ∨ B = 1008 ∨ B = 900 ∨ B = 720 ∨ B = 700 ∨ B = 600 ∨
      (B ≠ 25200 ∧ B ≠ 6300 ∧ B ≠ 3600 ∧ B ≠ 2800 ∧ B ≠ 1800 ∧ B ≠ 1575 ∧ B ≠ 1200 ∧
       B ≠ 1008 ∧ B ≠ 900 ∧ B ≠ 720 ∧ B ≠ 700 ∧ B ≠ 600)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    all_goals try exact by decide
    all_goals (simp [capTable, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] at h)
  · all_goals
    rcases (by omega : B = 25200 ∨ B = 6300 ∨ B = 3600 ∨ B = 2800 ∨ B = 1800 ∨ B = 1575 ∨
      B = 1200 ∨ B = 1008 ∨ B = 900 ∨ B = 720 ∨ B = 700 ∨ B = 600 ∨
      (B ≠ 25200 ∧ B ≠ 6300 ∧ B ≠ 3600 ∧ B ≠ 2800 ∧ B ≠ 1800 ∧ B ≠ 1575 ∧ B ≠ 1200 ∧
       B ≠ 1008 ∧ B ≠ 900 ∧ B ≠ 720 ∧ B ≠ 700 ∧ B ≠ 600)) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
    all_goals try exact by decide
    all_goals (simp [capTable, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12] at h)
  · simp [capTable, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega] at h
  · simp [capTable, show k ≠ 6 by omega, show k ≠ 7 by omega, show k ≠ 8 by omega, show k ≠ 9 by omega] at h

/-- Pure-`Nat` soundness of a `3600`-scaled slot bound (`w * f ≤ M / k`) for `M ≥ 12348`. -/
theorem four_slot_capacity_sound {M w B f k : ℕ}
    (hM : 12348 ≤ M) (hk : 1 ≤ k) (hB : 1 ≤ B)
    (hw : w ^ 2 * 3600 ≤ M * B) (hf : f ^ 2 * (k * k * B) ≤ 44452800) :
    w * f ≤ M / k := by
  have h444 : (44452800 : ℕ) = 3600 * 12348 := by decide
  have hf' : f ^ 2 * (k * k * B) ≤ 3600 * M := by
    have : 3600 * 12348 ≤ 3600 * M := Nat.mul_le_mul_left 3600 hM
    omega
  have hmul : (w * f * k) ^ 2 * (3600 * B) ≤ M ^ 2 * (3600 * B) := by
    calc
      (w * f * k) ^ 2 * (3600 * B)
          = (w ^ 2 * 3600) * (f ^ 2 * (k * k * B)) := by ring
      _ ≤ (M * B) * (3600 * M) := Nat.mul_le_mul hw hf'
      _ = M ^ 2 * (3600 * B) := by ring
  have hpos : 0 < 3600 * B := by omega
  have hsq_le : (w * f * k) ^ 2 ≤ M ^ 2 := Nat.le_of_mul_le_mul_right hmul hpos
  have hlin : w * f * k ≤ M := by
    by_contra hlt
    have h1 : M + 1 ≤ w * f * k := by omega
    have h2 : (M + 1) ^ 2 ≤ (w * f * k) ^ 2 := Nat.pow_le_pow_left h1 2
    nlinarith
  exact (Nat.le_div_iff_mul_le hk).mpr hlin

private lemma insDesc_count_ge (x y : ℕ) (hy : 1 ≤ y) :
    ∀ s : List ℕ, ((insDesc x s).filter (fun z => decide (y ≤ z))).length =
      (s.filter (fun z => decide (y ≤ z))).length + (if decide (y ≤ x) then 1 else 0) := by
  intro s
  have hp := (insDesc_perm x s).filter (fun z => decide (y ≤ z))
  rw [hp.length_eq, List.filter_cons]
  split_ifs with h <;> simp

private lemma nthOr0_ge_iff_count :
    ∀ (s : List ℕ) (_hs : s.Pairwise (· ≥ ·)) (k y : ℕ), 1 ≤ y →
      (y ≤ nthOr0 k s ↔ k + 1 ≤ (s.filter (fun z => decide (y ≤ z))).length)
  | [], _, k, y, hy => by
    simp only [nthOr0, List.filter_nil, List.length_nil]
    omega
  | x :: xs, hs, 0, y, hy => by
    rw [List.pairwise_cons] at hs
    simp only [nthOr0, Nat.zero_add, List.filter_cons]
    by_cases hyx : y ≤ x
    · simp [hyx]
    · have hxs_empty : xs.filter (fun z => decide (y ≤ z)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        simp only [decide_eq_true_eq]
        have := hs.1 z hz
        omega
      simp [hyx, hxs_empty]
  | x :: xs, hs, k + 1, y, hy => by
    rw [List.pairwise_cons] at hs
    have ih := nthOr0_ge_iff_count xs hs.2 k y hy
    simp only [nthOr0, List.filter_cons]
    by_cases hyx : y ≤ x
    · simp only [decide_eq_true hyx, ↓reduceIte, List.length_cons]
      rw [ih]
      omega
    · have hxs_empty : xs.filter (fun z => decide (y ≤ z)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro z hz
        simp only [decide_eq_true_eq]
        have := hs.1 z hz
        omega
      simp [hyx, hxs_empty] at ih ⊢
      exact ih

/-- Sublist monotonicity for descending sorted lists (`nthOr0 k (sortDesc sub) ≤ nthOr0 k (sortDesc full)`). -/
lemma sublist_sortDesc_le {sub full : List ℕ} (hsub : sub.Sublist full) (k : ℕ) :
    nthOr0 k (sortDesc sub) ≤ nthOr0 k (sortDesc full) := by
  set y := nthOr0 k (sortDesc sub)
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
    have hsub_ge := (nthOr0_ge_iff_count (sortDesc sub) (sortDesc_sorted sub) k y hy1).mp le_rfl
    rw [((sortDesc_perm sub).filter _).length_eq] at hsub_ge
    have hfilt_le : (sub.filter (fun z => decide (y ≤ z))).length ≤
        (full.filter (fun z => decide (y ≤ z))).length := (hsub.filter _).length_le
    have hfull_ge := le_trans hsub_ge hfilt_le
    rw [← ((sortDesc_perm full).filter _).length_eq] at hfull_ge
    exact (nthOr0_ge_iff_count (sortDesc full) (sortDesc_sorted full) k y hy1).mpr hfull_ge

/-- Order-statistic bound linking sorted left elements `ws` with sorted right bounds `bs`. -/
lemma pair_sortDesc_bound {ps : List (ℕ × ℕ)} {M C : ℕ}
    (hM : 1 ≤ M) (hC : 1 ≤ C) (hall : ∀ p ∈ ps, p.1 ^ 2 * C ≤ M * p.2)
    (k : ℕ) :
    (nthOr0 k (sortDesc (ps.map Prod.fst))) ^ 2 * C ≤
      M * nthOr0 k (sortDesc (ps.map Prod.snd)) := by
  set y := nthOr0 k (sortDesc (ps.map Prod.fst))
  by_cases hy0 : y = 0
  · simp [hy0]
  · have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
    have hyc : 1 ≤ y ^ 2 * C := Nat.mul_pos (Nat.pow_pos hy1) hC
    let needB := (y ^ 2 * C + M - 1) / M
    have hneedB_pos : 1 ≤ needB := Nat.div_pos (by omega) hM
    have hneedB_iff : ∀ B, y ^ 2 * C ≤ M * B ↔ needB ≤ B := by
      intro B
      constructor
      · intro h
        exact (Nat.div_le_iff_le_mul hM).mpr (by
          rw [Nat.mul_comm B M]
          omega)
      · intro h
        have h1 : M * needB ≤ M * B := Nat.mul_le_mul_left M h
        dsimp [needB] at h1
        have hdiv := Nat.div_add_mod (y ^ 2 * C + M - 1) M
        have hmod := Nat.mod_lt (y ^ 2 * C + M - 1) hM
        omega
    have hcnt1 : k + 1 ≤ ((sortDesc (ps.map Prod.fst)).filter (fun z => decide (y ≤ z))).length :=
      (nthOr0_ge_iff_count _ (sortDesc_sorted _) k y hy1).mp le_rfl
    rw [((sortDesc_perm _).filter _).length_eq, List.filter_map, List.length_map] at hcnt1
    have hfilt_sub : (ps.filter (fun p => decide (y ≤ p.1))).length ≤
        (ps.filter (fun p => decide (needB ≤ p.2))).length := by
      apply filter_length_le_filter
      intro p hp hpy
      have h1 : y ≤ p.1 := decide_eq_true_eq.mp hpy
      have h2 : y ^ 2 * C ≤ p.1 ^ 2 * C := Nat.mul_le_mul_right C (Nat.pow_le_pow_left h1 2)
      exact decide_eq_true_eq.mpr ((hneedB_iff p.2).mp (le_trans h2 (hall p hp)))
    have hcnt2 : k + 1 ≤ ((sortDesc (ps.map Prod.snd)).filter (fun z => decide (needB ≤ z))).length := by
      rw [((sortDesc_perm _).filter _).length_eq, List.filter_map, List.length_map]
      exact le_trans hcnt1 hfilt_sub
    have hbound := (nthOr0_ge_iff_count _ (sortDesc_sorted _) k needB hneedB_pos).mpr hcnt2
    exact (hneedB_iff _).mpr hbound

/-- Combined 4-of-14 order-statistic domination for `top4Bounds`. -/
theorem order_stat_domination {allPairs remPairs : List (ℕ × ℕ)} {cs : List ℕ} {M : ℕ}
    (hM : 1 ≤ M)
    (hsub : remPairs.Sublist allPairs)
    (hall : ∀ p ∈ allPairs, p.1 ^ 2 * 3600 ≤ M * p.2)
    (hbnds : allPairs.map Prod.snd = cs.flatMap fun c => [scaledR c (nthOr0 2 cs), scaledS c (nthOr0 2 cs)])
    (k : ℕ) (hk : k < 4) :
    (nthOr0 k (sortDesc (remPairs.map Prod.fst))) ^ 2 * 3600 ≤ M * nthOr0 k (top4Bounds cs) := by
  have h1 := pair_sortDesc_bound hM (by omega : 1 ≤ 3600)
    (fun p hp => hall p (hsub.subset hp)) k
  have h2 : nthOr0 k (sortDesc (remPairs.map Prod.snd)) ≤
      nthOr0 k (sortDesc (allPairs.map Prod.snd)) :=
    sublist_sortDesc_le (hsub.map Prod.snd) k
  have h3 : nthOr0 k (sortDesc (allPairs.map Prod.snd)) = nthOr0 k (top4Bounds cs) := by
    dsimp [top4Bounds]
    rw [← hbnds]
    clear h1 h2 hsub hall hbnds
    set s := sortDesc (allPairs.map Prod.snd)
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
      · cases s with
        | nil => rfl
        | cons a0 s1 =>
          cases s1 with
          | nil => rfl
          | cons a1 s2 =>
            cases s2 with
            | nil => rfl
            | cons a2 s3 =>
              cases s3 with
              | nil => rfl
              | cons a3 s4 => rfl
  exact le_trans h1 (by rw [← h3]; exact Nat.mul_le_mul_left M h2)

/-- Prime factorization list for cofactors `c ∈ {1, ..., 6}`. -/
def cPrimes : ℕ → List ℕ
  | 2 => [2]
  | 3 => [3]
  | 4 => [2, 2]
  | 5 => [5]
  | 6 => [3, 2]
  | _ => []

lemma cPrimes_prod : ∀ c, 1 ≤ c → c ≤ 6 → (cPrimes c).prod = c := by
  intro c hc1 hc6
  rcases (by omega : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Structural recursive 4-bin prime-factor packer with symmetry breaking. -/
def fits4 : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | p :: ps, c0, c1, c2, c3 =>
    (decide (p ≤ c0) && fits4 ps (c0 / p) c1 c2 c3) ||
    (decide (c1 ≠ c0 ∧ p ≤ c1) && fits4 ps c0 (c1 / p) c2 c3) ||
    (decide (c2 ≠ c0 ∧ c2 ≠ c1 ∧ p ≤ c2) && fits4 ps c0 c1 (c2 / p) c3) ||
    (decide (c3 ≠ c0 ∧ c3 ≠ c1 ∧ c3 ≠ c2 ∧ p ≤ c3) && fits4 ps c0 c1 c2 (c3 / p))

lemma fits4_sound :
    ∀ ps c0 c1 c2 c3, fits4 ps c0 c1 c2 c3 = true →
      1 ≤ c0 → 1 ≤ c1 → 1 ≤ c2 → 1 ≤ c3 →
      (∀ p ∈ ps, 1 ≤ p) →
      ∃ f0 f1 f2 f3, 1 ≤ f0 ∧ f0 ≤ c0 ∧ 1 ≤ f1 ∧ f1 ≤ c1 ∧ 1 ≤ f2 ∧ f2 ≤ c2 ∧
        1 ≤ f3 ∧ f3 ≤ c3 ∧ ps.prod = f0 * f1 * f2 * f3
  | [], c0, c1, c2, c3, _, h0, h1, h2, h3, _ =>
    ⟨1, 1, 1, 1, by omega, h0, by omega, h1, by omega, h2, by omega, h3, by simp⟩
  | p :: ps, c0, c1, c2, c3, hfits, h0, h1, h2, h3, hppos => by
    have hp1 : 1 ≤ p := hppos p (by simp)
    have hpspos : ∀ q ∈ ps, 1 ≤ q := fun q hq => hppos q (by simp [hq])
    dsimp [fits4] at hfits
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfits
    rcases hfits with ((⟨hp0, hr⟩ | ⟨⟨_, hp1'⟩, hr⟩) | ⟨⟨_, _, hp2⟩, hr⟩) | ⟨⟨_, _, _, hp3⟩, hr⟩
    · obtain ⟨f0, f1, f2, f3, hf0, hf0c, hf1, hf1c, hf2, hf2c, hf3, hf3c, heq⟩ :=
        fits4_sound ps (c0 / p) c1 c2 c3 hr (Nat.div_pos hp0 hp1) h1 h2 h3 hpspos
      have hp0_mul : p * f0 ≤ c0 :=
        le_trans (Nat.mul_le_mul_left p hf0c) (Nat.mul_div_le c0 p)
      exact ⟨p * f0, f1, f2, f3, Nat.mul_pos hp1 hf0, hp0_mul, hf1, hf1c, hf2, hf2c, hf3, hf3c,
        by rw [List.prod_cons, heq]; ring⟩
    · obtain ⟨f0, f1, f2, f3, hf0, hf0c, hf1, hf1c, hf2, hf2c, hf3, hf3c, heq⟩ :=
        fits4_sound ps c0 (c1 / p) c2 c3 hr h0 (Nat.div_pos hp1' hp1) h2 h3 hpspos
      have hp1_mul : p * f1 ≤ c1 :=
        le_trans (Nat.mul_le_mul_left p hf1c) (Nat.mul_div_le c1 p)
      exact ⟨f0, p * f1, f2, f3, hf0, hf0c, Nat.mul_pos hp1 hf1, hp1_mul, hf2, hf2c, hf3, hf3c,
        by rw [List.prod_cons, heq]; ring⟩
    · obtain ⟨f0, f1, f2, f3, hf0, hf0c, hf1, hf1c, hf2, hf2c, hf3, hf3c, heq⟩ :=
        fits4_sound ps c0 c1 (c2 / p) c3 hr h0 h1 (Nat.div_pos hp2 hp1) h3 hpspos
      have hp2_mul : p * f2 ≤ c2 :=
        le_trans (Nat.mul_le_mul_left p hf2c) (Nat.mul_div_le c2 p)
      exact ⟨f0, f1, p * f2, f3, hf0, hf0c, hf1, hf1c, Nat.mul_pos hp1 hf2, hp2_mul, hf3, hf3c,
        by rw [List.prod_cons, heq]; ring⟩
    · obtain ⟨f0, f1, f2, f3, hf0, hf0c, hf1, hf1c, hf2, hf2c, hf3, hf3c, heq⟩ :=
        fits4_sound ps c0 c1 c2 (c3 / p) hr h0 h1 h2 (Nat.div_pos hp3 hp1) hpspos
      have hp3_mul : p * f3 ≤ c3 :=
        le_trans (Nat.mul_le_mul_left p hf3c) (Nat.mul_div_le c3 p)
      exact ⟨f0, f1, f2, p * f3, hf0, hf0c, hf1, hf1c, hf2, hf2c, Nat.mul_pos hp1 hf3, hp3_mul,
        by rw [List.prod_cons, heq]; ring⟩

/-- All 24 permutations of `[0, 1, 2, 3]`. -/
def permIdx4 : List (List ℕ) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1],
   [1, 0, 2, 3], [1, 0, 3, 2], [1, 2, 0, 3], [1, 2, 3, 0], [1, 3, 0, 2], [1, 3, 2, 0],
   [2, 0, 1, 3], [2, 0, 3, 1], [2, 1, 0, 3], [2, 1, 3, 0], [2, 3, 0, 1], [2, 3, 1, 0],
   [3, 0, 1, 2], [3, 0, 2, 1], [3, 1, 0, 2], [3, 1, 2, 0], [3, 2, 0, 1], [3, 2, 1, 0]]

private lemma permIdx4_valid : ∀ idx ∈ permIdx4, idx.Perm [0, 1, 2, 3] := by
  decide

/-- Check a single nondecreasing 7-tuple `cs` in `{1..6}^7`. -/
def checkOneCofactor (cs : List ℕ) : Bool :=
  let fs := sortDesc (cs.flatMap cPrimes)
  let t4 := top4Bounds cs
  permIdx4.any fun idx =>
    match idx with
    | [i0, i1, i2, i3] =>
      let c0 := capTable 6 (nthOr0 i0 t4)
      let c1 := capTable 7 (nthOr0 i1 t4)
      let c2 := capTable 8 (nthOr0 i2 t4)
      let c3 := capTable 9 (nthOr0 i3 t4)
      decide (1 ≤ c0 ∧ 1 ≤ c1 ∧ 1 ≤ c2 ∧ 1 ≤ c3) && fits4 fs c0 c1 c2 c3
    | _ => false

/-- Tree-structured exhaustive checker over all `792` nondecreasing 7-tuples in `{1..6}^7`. -/
def checkAllCofactors : ℕ → ℕ → List ℕ → Bool
  | 0, _, revAcc => checkOneCofactor revAcc.reverse
  | len + 1, minC, revAcc =>
    [1, 2, 3, 4, 5, 6].all fun c =>
      if minC ≤ c then checkAllCofactors len c (c :: revAcc) else true

/-- Machine-checked kernel proof over all `792` unordered cofactor multisets in `{1..6}^7`. -/
theorem cofactor_792_kernel_check : checkAllCofactors 7 1 [] = true := by
  decide

private lemma checkAllCofactors_sound_aux :
    ∀ (len minC : ℕ) (revAcc cs : List ℕ),
      checkAllCofactors len minC revAcc = true →
      1 ≤ minC →
      cs.length = len →
      (∀ c ∈ cs, minC ≤ c ∧ c ≤ 6) →
      cs.Pairwise (· ≤ ·) →
      checkOneCofactor (revAcc.reverse ++ cs) = true
  | 0, _, revAcc, cs, h, _, hlen, _, _ => by
    have hnil : cs = [] := List.length_eq_zero_iff.mp hlen
    subst hnil
    simpa [checkAllCofactors] using h
  | len + 1, minC, revAcc, cs, h, hmin, hlen, hmem, hpair => by
    rcases List.exists_cons_of_length_pos (by omega : 0 < cs.length) with ⟨c, rest, rfl⟩
    rw [List.pairwise_cons] at hpair
    have hc_info := hmem c (by simp)
    have hc_in : c ∈ [1, 2, 3, 4, 5, 6] := by
      have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    change ([1, 2, 3, 4, 5, 6].all fun d =>
      if minC ≤ d then checkAllCofactors len d (d :: revAcc) else true) = true at h
    rw [List.all_eq_true] at h
    have hstep := h c hc_in
    simp only [hc_info.1, ↓reduceIte] at hstep
    have ih := checkAllCofactors_sound_aux len c (c :: revAcc) rest hstep (by omega)
      (by simpa using hlen)
      (fun d hd => ⟨hpair.1 d hd, (hmem d (by simp [hd])).2⟩)
      hpair.2
    simpa [List.reverse_cons, List.append_assoc] using ih

private lemma flatMap_cPrimes_prod :
    ∀ cs : List ℕ, (∀ c ∈ cs, 1 ≤ c ∧ c ≤ 6) → (cs.flatMap cPrimes).prod = cs.prod
  | [], _ => by simp
  | c :: rest, h => by
    simp only [List.flatMap_cons, List.prod_append, List.prod_cons]
    rw [cPrimes_prod c (h c (by simp)).1 (h c (by simp)).2,
      flatMap_cPrimes_prod rest fun d hd => h d (by simp [hd])]

private lemma nthOr0_mem_of_lt : ∀ (s : List ℕ) (i : ℕ), i < s.length → nthOr0 i s ∈ s
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [nthOr0]
  | _ :: xs, i + 1, hi => List.mem_cons_of_mem _ (nthOr0_mem_of_lt xs i (by simp at hi; omega))

/-- Combined four-slot cofactor packing theorem proved via kernel `decide` and order statistics. -/
theorem cofactor_four_slots_verified
    {M : ℕ} (hM : 12348 ≤ M)
    {cs : List ℕ} (hcs_len : cs.length = 7) (hcs_rng : ∀ c ∈ cs, 1 ≤ c ∧ c ≤ 6)
    (hcs_sorted : cs.Pairwise (· ≤ ·))
    {allPairs remPairs : List (ℕ × ℕ)}
    (hsub : remPairs.Sublist allPairs) (hrem_len : remPairs.length = 4)
    (hall : ∀ p ∈ allPairs, p.1 ^ 2 * 3600 ≤ M * p.2)
    (hall_pos : ∀ p ∈ allPairs, 1 ≤ p.1)
    (hbnds : allPairs.map Prod.snd = cs.flatMap fun c => [scaledR c (nthOr0 2 cs), scaledS c (nthOr0 2 cs)]) :
    ∃ ws fs : List ℕ, ∃ (_ : ws.length = 4) (_ : fs.length = 4),
      ws.Perm (remPairs.map Prod.fst) ∧ fs.prod = cs.prod ∧
        (∀ j, (hj : j < 4) → 1 ≤ ws[j]'(by omega) * fs[j]'(by omega) ∧
          ws[j]'(by omega) * fs[j]'(by omega) ≤ M / (6 + j)) := by
  have hone : checkOneCofactor cs = true := by
    simpa using checkAllCofactors_sound_aux 7 1 [] cs cofactor_792_kernel_check (by omega) hcs_len hcs_rng hcs_sorted
  dsimp [checkOneCofactor] at hone
  rw [List.any_eq_true] at hone
  rcases hone with ⟨idx, hidx_in, hmatch⟩
  rcases permIdx4_valid idx hidx_in with hperm_idx
  have hlen_idx : idx.length = 4 := hperm_idx.length_eq.trans rfl
  rcases List.exists_cons_of_length_pos (by omega : 0 < idx.length) with ⟨i0, r1, rfl⟩
  have hr1_len : r1.length = 3 := by simp only [List.length_cons] at hlen_idx; omega
  rcases List.exists_cons_of_length_pos (by omega : 0 < r1.length) with ⟨i1, r2, rfl⟩
  have hr2_len : r2.length = 2 := by simp only [List.length_cons] at hr1_len; omega
  rcases List.exists_cons_of_length_pos (by omega : 0 < r2.length) with ⟨i2, r3, rfl⟩
  have hr3_len : r3.length = 1 := by simp only [List.length_cons] at hr2_len; omega
  rcases List.exists_cons_of_length_pos (by omega : 0 < r3.length) with ⟨i3, r4, rfl⟩
  have hr4 : r4 = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hr3_len; omega)
  subst hr4
  dsimp only at hmatch
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
  rcases hmatch with ⟨⟨hc0, hc1, hc2, hc3⟩, hfits⟩
  have hfs_pos : ∀ p ∈ sortDesc (cs.flatMap cPrimes), 1 ≤ p := by
    intro p hp
    have hmem := (sortDesc_perm _).subset hp
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨c, hccs, hpc⟩
    have hc_info := hcs_rng c hccs
    have : ∀ d, 1 ≤ d → d ≤ 6 → ∀ q ∈ cPrimes d, 1 ≤ q := by
      intro d hd1 hd6 q hq
      rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · simp [cPrimes] at hq
      · simp [cPrimes] at hq; omega
      · simp [cPrimes] at hq; omega
      · simp [cPrimes] at hq; omega
      · simp [cPrimes] at hq; omega
      · simp [cPrimes] at hq; omega
    exact this c hc_info.1 hc_info.2 p hpc
  obtain ⟨f0, f1, f2, f3, hf0, hf0c, hf1, hf1c, hf2, hf2c, hf3, hf3c, hfs_eq⟩ :=
    fits4_sound _ _ _ _ _ hfits hc0 hc1 hc2 hc3 hfs_pos
  have hprod_cs : (sortDesc (cs.flatMap cPrimes)).prod = cs.prod := by
    rw [(sortDesc_perm _).prod_eq]
    exact flatMap_cPrimes_prod cs hcs_rng
  let wsRaw := sortDesc (remPairs.map Prod.fst)
  have hwsRaw_len : wsRaw.length = 4 := by
    dsimp [wsRaw]
    rw [(sortDesc_perm _).length_eq, List.length_map, hrem_len]
  have hi_lt : i0 < 4 ∧ i1 < 4 ∧ i2 < 4 ∧ i3 < 4 := by
    have hmem : ∀ i ∈ [i0, i1, i2, i3], i < 4 := fun i hi => by
      have := hperm_idx.subset hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    exact ⟨hmem i0 (by simp), hmem i1 (by simp), hmem i2 (by simp), hmem i3 (by simp)⟩
  let ws := [nthOr0 i0 wsRaw, nthOr0 i1 wsRaw, nthOr0 i2 wsRaw, nthOr0 i3 wsRaw]
  have hnth_eq : ∀ s : List ℕ, s.length = 4 →
      ([nthOr0 i0 s, nthOr0 i1 s, nthOr0 i2 s, nthOr0 i3 s]).Perm s := by
    intro s hs4
    rcases List.exists_cons_of_length_pos (by omega : 0 < s.length) with ⟨x0, t1, rfl⟩
    have ht1 : t1.length = 3 := by simp only [List.length_cons] at hs4; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < t1.length) with ⟨x1, t2, rfl⟩
    have ht2 : t2.length = 2 := by simp only [List.length_cons] at ht1; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < t2.length) with ⟨x2, t3, rfl⟩
    have ht3 : t3.length = 1 := by simp only [List.length_cons] at ht2; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < t3.length) with ⟨x3, t4, rfl⟩
    have ht4 : t4 = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at ht3; omega)
    subst ht4
    have hmap : [nthOr0 i0 [x0, x1, x2, x3], nthOr0 i1 [x0, x1, x2, x3],
        nthOr0 i2 [x0, x1, x2, x3], nthOr0 i3 [x0, x1, x2, x3]] =
        ([i0, i1, i2, i3].map fun i => nthOr0 i [x0, x1, x2, x3]) := rfl
    rw [hmap]
    exact (hperm_idx.map _).trans (by simp [nthOr0])
  have hws_perm : ws.Perm (remPairs.map Prod.fst) :=
    (hnth_eq wsRaw hwsRaw_len).trans (sortDesc_perm _)
  have hdom : ∀ k, k < 4 → nthOr0 k wsRaw ^ 2 * 3600 ≤ M * nthOr0 k (top4Bounds cs) :=
    fun k hk => order_stat_domination (by omega) hsub hall hbnds k hk
  have hws_pos : ∀ i, i < 4 → 1 ≤ nthOr0 i wsRaw := fun i hi => by
    have hmem : nthOr0 i wsRaw ∈ wsRaw := nthOr0_mem_of_lt wsRaw i (by omega)
    have hmem_rem : nthOr0 i wsRaw ∈ remPairs.map Prod.fst := (sortDesc_perm _).subset hmem
    rcases List.mem_map.mp hmem_rem with ⟨p, hp_rem, hp_eq⟩
    rw [← hp_eq]
    exact hall_pos p (hsub.subset hp_rem)
  have hslot : ∀ j f i, 6 ≤ j → j ≤ 9 → i < 4 →
      1 ≤ capTable j (nthOr0 i (top4Bounds cs)) →
      1 ≤ f → f ≤ capTable j (nthOr0 i (top4Bounds cs)) →
      1 ≤ nthOr0 i wsRaw * f ∧ nthOr0 i wsRaw * f ≤ M / j := by
    intro j f i hj6 hj9 hi h1c h1f hfc
    obtain ⟨hcap_sq, hBpos⟩ := capTable_sound j (nthOr0 i (top4Bounds cs)) h1c
    have hf_sq : f ^ 2 * (j * j * nthOr0 i (top4Bounds cs)) ≤ 44452800 :=
      le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hfc 2)) hcap_sq
    have hle := four_slot_capacity_sound hM (by omega) hBpos (hdom i hi) hf_sq
    exact ⟨Nat.mul_pos (hws_pos i hi) h1f, hle⟩
  refine ⟨ws, [f0, f1, f2, f3], rfl, rfl, hws_perm, ?_, ?_⟩
  · simpa [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hfs_eq.symm.trans hprod_cs
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · simpa [ws] using hslot 6 f0 i0 (by omega) (by omega) hi_lt.1 hc0 hf0 hf0c
    · simpa [ws] using hslot 7 f1 i1 (by omega) (by omega) hi_lt.2.1 hc1 hf1 hf1c
    · simpa [ws] using hslot 8 f2 i2 (by omega) (by omega) hi_lt.2.2.1 hc2 hf2 hf2c
    · simpa [ws] using hslot 9 f3 i3 (by omega) (by omega) hi_lt.2.2.2 hc3 hf3 hf3c

end Erdos708

