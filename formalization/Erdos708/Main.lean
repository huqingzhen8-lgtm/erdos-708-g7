import Erdos708.LowerBound
import Erdos708.FivePairing

/-!
# Main Assembly Theorem: Erdős Problem #708 (`g(7) = 9`)

Combining the internal machine-checked lower bound `¬ HasUpperBound 7 8` (`LowerBound.lean`),
the internal global `g(6) ≤ 8` bound (`SixBound.lean`), the greedy `24696 * ab ≤ M^3` 3-bin
reduction and kernel-verified 792-multiset cofactor capacity table (`LargeReduction.lean`), and the
kernel-verified partition lower bound and connected-component multigraph pairing reduction
(`FivePairing.lean`), together with the small-order literature inputs (`SmallOrderInputs`) and
the six finite computational certificates (`FiniteCertificates`), we establish
`HasUpperBound 7 9 ∧ ¬ HasUpperBound 7 8`.
-/

namespace Erdos708

open scoped BigOperators

/-- External finite computational certificates verified in Python / C++ (`replay.py`). -/
structure FiniteCertificates : Prop where
  /-- Exhaustive / guided cover for all valid `6`-modulus inputs with `9 ≤ M ≤ 512` in `8` slots. -/
  small_six_le_eight :
    ∀ A, ValidInput 6 A → ∀ hne : A.Nonempty, 9 ≤ A.max' hne → A.max' hne ≤ 512 →
      ∀ x, Coverable A x (A.max' hne) 8
  /-- High-prime group elimination for `7`-modulus inputs with `M ≥ 513` when `∃ p > ⌊M/9⌋`. -/
  high_prime_group_elim :
    ∀ A, ValidInput 7 A → ∀ hne : A.Nonempty, 513 ≤ A.max' hne →
      (∃ a ∈ A, ∃ p, Nat.Prime p ∧ p ∣ a ∧ A.max' hne / 9 < p) →
      ∀ x, Coverable A x (A.max' hne) 9
  /-- Finite cover for all valid `7`-modulus inputs with `10 ≤ M ≤ 512` in `9` slots. -/
  small_seven_le_nine :
    ∀ A, ValidInput 7 A → ∀ hne : A.Nonempty, 10 ≤ A.max' hne → A.max' hne ≤ 512 →
      ∀ x, Coverable A x (A.max' hne) 9
  /-- Intermediate-interval finite check for `513 ≤ M ≤ 12347` when all prime factors `≤ ⌊M/9⌋`. -/
  gap_seven_le_nine :
    ∀ A, ValidInput 7 A → ∀ hne : A.Nonempty, 513 ≤ A.max' hne → A.max' hne ≤ 12347 →
      (∀ a ∈ A, ∀ p, Nat.Prime p → p ∣ a → p ≤ A.max' hne / 9) →
      ∀ x, Coverable A x (A.max' hne) 9
  /-- Pair 3-bin packing certificate across `12348 ≤ M ≤ 24695` when `largePrimeCount (a*b) ≤ 3`. -/
  pair_three_bin_intermediate :
    ∀ M a b : ℕ, 12348 ≤ M → M ≤ 24695 → 2 ≤ a → a ≤ M → 2 ≤ b → b ≤ M → a ≠ b →
      (∀ p, Nat.Prime p → p ∣ a * b → p ≤ M / 9) →
      (∀ p, Nat.Prime p → 11 ≤ p → p ∣ a * b → M < 7 * p ^ 2) →
      largePrimeCount (a * b) ≤ 3 → PacksThreeBins M (a * b)
  /-- Exhaustive connected multigraph search certificate for `1 ≤ e ≤ 7` edges and `t = pairsNeeded e`. -/
  multigraph_five_pairs :
    ∀ e v s edges, 1 ≤ e → e ≤ 7 → 1 ≤ v → v ≤ pairsNeeded e → 1 ≤ s → s ≤ v →
      edges.length = e → (∀ uv ∈ edges, uv.1 < s ∧ uv.1 ≤ uv.2 ∧ uv.2 < v) →
      (∀ u < v, 1 ≤ edgeDeg edges u) → IsConnectedGraph v edges →
      ∃ usedF, ValidPairingSteps (edgeDeg edges) (multigraphCap s edges)
        (fun _ => 0) usedF (pairsNeeded e)

private def insByC (t : ℕ × ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | [] => [t]
  | s :: ss => if t.2.1 ≤ s.2.1 then t :: s :: ss else s :: insByC t ss

private def sortByC : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | [] => []
  | t :: ts => insByC t (sortByC ts)

private lemma insByC_perm (t : ℕ × ℕ × ℕ × ℕ) :
    ∀ xs : List (ℕ × ℕ × ℕ × ℕ), (insByC t xs).Perm (t :: xs)
  | [] => .refl _
  | s :: ss => by
    dsimp [insByC]
    split_ifs
    · exact .refl _
    · exact (List.Perm.cons s (insByC_perm t ss)).trans (List.Perm.swap t s ss)

private lemma sortByC_perm : ∀ xs : List (ℕ × ℕ × ℕ × ℕ), (sortByC xs).Perm xs
  | [] => .refl _
  | t :: ts => (insByC_perm t (sortByC ts)).trans (List.Perm.cons t (sortByC_perm ts))

private lemma insByC_sorted (t : ℕ × ℕ × ℕ × ℕ) :
    ∀ {xs : List (ℕ × ℕ × ℕ × ℕ)},
      (xs.map fun s => s.2.1).Pairwise (· ≤ ·) →
      ((insByC t xs).map fun s => s.2.1).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | s :: ss, h => by
    dsimp [insByC]
    split_ifs with hts
    · rw [List.map_cons, List.pairwise_cons] at h
      rw [List.map_cons, List.map_cons, List.pairwise_cons]
      refine ⟨fun c hc => ?_, List.pairwise_cons.mpr ⟨h.1, h.2⟩⟩
      rcases List.mem_cons.mp hc with rfl | hcs
      · exact hts
      · exact le_trans hts (h.1 c hcs)
    · rw [List.map_cons, List.pairwise_cons] at h ⊢
      refine ⟨fun c hc => ?_, insByC_sorted t h.2⟩
      rw [List.mem_map] at hc
      rcases hc with ⟨u, hu, rfl⟩
      have hu' := (insByC_perm t ss).subset hu
      rcases List.mem_cons.mp hu' with rfl | huss
      · omega
      · exact h.1 u.2.1 (List.mem_map.mpr ⟨u, huss, rfl⟩)

private lemma sortByC_sorted :
    ∀ xs : List (ℕ × ℕ × ℕ × ℕ), ((sortByC xs).map fun t => t.2.1).Pairwise (· ≤ ·)
  | [] => .nil
  | t :: ts => insByC_sorted t (sortByC_sorted ts)

private lemma filter_fst_length_eq (q : ℕ → Bool) :
    ∀ xs : List (ℕ × ℕ × ℕ × ℕ),
      (xs.filter fun s => q s.1).length = ((xs.map fun s => s.1).filter q).length
  | [] => rfl
  | s :: ss => by
    simp only [List.filter_cons, List.map_cons]
    by_cases hqs : q s.1 = true
    · simp [hqs, filter_fst_length_eq q ss]
    · simp [hqs, filter_fst_length_eq q ss]

/-- Analytic `M ≥ 12348` covering theorem for seven moduli using the `5+4` reduction. -/
theorem seven_bound_large
    (hSmall : SmallOrderInputs) (hCert : FiniteCertificates)
    {A : Finset ℕ} (hvalid : ValidInput 7 A) (hne : A.Nonempty)
    (hM12348 : 12348 ≤ A.max' hne)
    (hle9 : ∀ a ∈ A, ∀ p, Nat.Prime p → p ∣ a → p ≤ A.max' hne / 9)
    (x : ℕ) :
    Coverable A x (A.max' hne) 9 := by
  set M := A.max' hne
  by_contra hncov
  have h6 : HasPosUpperBound 6 8 := hasPosUpperBound_six_eight hSmall hCert.small_six_le_eight
  have hfact :=
    two_large_primes_per_element hSmall.g5 h6 hCert.pair_three_bin_intermediate hvalid hne hM12348 hle9 hncov
  let mkTuple : ℕ → ℕ × ℕ × ℕ × ℕ := fun a =>
    if h : a ∈ A then
      (a, (hfact a h).choose, (hfact a h).choose_spec.choose,
        (hfact a h).choose_spec.choose_spec.choose)
    else (a, 1, 11, 11)
  have hmk_fst : ∀ a, (mkTuple a).1 = a := fun a => by
    dsimp [mkTuple]
    split_ifs <;> rfl
  let rawElts := A.toList.map mkTuple
  let elts := sortByC rawElts
  have helts_perm_raw : elts.Perm rawElts := sortByC_perm rawElts
  have hraw_fst : rawElts.map (fun t => t.1) = A.toList := by
    dsimp [rawElts]
    rw [List.map_map]
    simp [Function.comp_def, hmk_fst]
  have helts_perm : (elts.map fun t => t.1).Perm A.toList :=
    (helts_perm_raw.map (fun t => t.1)).trans (by rw [hraw_fst])
  have helts_len : elts.length = 7 := by
    rw [helts_perm_raw.length_eq, List.length_map, Finset.length_toList, hvalid.1]
  have helts_sorted : (elts.map fun t => t.2.1).Pairwise (· ≤ ·) := sortByC_sorted rawElts
  have helts_spec : ∀ t ∈ elts,
      1 ≤ t.2.1 ∧ t.2.1 ≤ 6 ∧ Nat.Prime t.2.2.1 ∧ Nat.Prime t.2.2.2 ∧
      11 ≤ t.2.2.1 ∧ 11 ≤ t.2.2.2 ∧ t.2.2.1 ≤ M / 9 ∧ t.2.2.2 ≤ M / 9 ∧
      M < 7 * t.2.2.1 ^ 2 ∧ M < 7 * t.2.2.2 ^ 2 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 = t.2.1 * t.2.2.1 * t.2.2.2 := by
    intro t ht
    have ht_raw : t ∈ rawElts := helts_perm_raw.subset ht
    rw [List.mem_map] at ht_raw
    rcases ht_raw with ⟨a, _, rfl⟩
    dsimp [mkTuple]
    split_ifs with h'
    · exact (hfact a h').choose_spec.choose_spec.choose_spec
    · exact absurd (Finset.mem_toList.mp (by assumption)) h'
  have hp_three : ∀ t ∈ elts, ∀ p ∈ [t.2.2.1, t.2.2.2],
      3 ≤ (elts.filter fun s => decide (p ∣ s.1)).length := by
    intro t ht p hp_mem
    have hts := helts_spec t ht
    have ht1A : t.1 ∈ A := Finset.mem_toList.mp (helts_perm.subset (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have hinfo : Nat.Prime p ∧ 11 ≤ p ∧ p ≤ M / 9 ∧ p ∣ t.1 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl
      · refine ⟨hts.2.2.1, hts.2.2.2.2.1, hts.2.2.2.2.2.2.1, ?_⟩
        rw [hts.2.2.2.2.2.2.2.2.2.2.2]
        exact ⟨t.2.1 * t.2.2.2, by ring⟩
      · refine ⟨hts.2.2.2.1, hts.2.2.2.2.2.1, hts.2.2.2.2.2.2.2.1, ?_⟩
        rw [hts.2.2.2.2.2.2.2.2.2.2.2]
        exact ⟨t.2.1 * t.2.2.1, by ring⟩
    have h3 : 3 ≤ (A.filter (fun a => p ∣ a)).card :=
      prime_ge_11_divides_at_least_three hSmall.g5 h6 hvalid hne (by omega : 513 ≤ M)
        hncov hinfo.1 hinfo.2.1 hinfo.2.2.1 ⟨t.1, ht1A, hinfo.2.2.2⟩
    have hcard_eq : (A.toList.filter (fun a => decide (p ∣ a))).length =
        (A.filter (fun a => p ∣ a)).card := by
      have hnodup : (A.toList.filter (fun a => decide (p ∣ a))).Nodup :=
        A.nodup_toList.filter _
      have hset : (A.toList.filter (fun a => decide (p ∣ a))).toFinset =
          A.filter (fun a => p ∣ a) := by
        ext a
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_filter,
          decide_eq_true_eq]
      rw [← List.toFinset_card_of_nodup hnodup, hset]
    rw [filter_fst_length_eq (fun a => decide (p ∣ a)) elts, (helts_perm.filter _).length_eq,
      hcard_eq]
    exact h3
  exact hncov (five_pairs_and_four_slots_cover (x := x) hM12348
    (fun a ha => Finset.le_max' A a ha) helts_len helts_perm helts_sorted helts_spec hp_three
    hCert.multigraph_five_pairs)

/-- Global positive-interval bound `g_+(7) ≤ 9`. -/
theorem hasPosUpperBound_seven_nine
    (hSmall : SmallOrderInputs) (hCert : FiniteCertificates) :
    HasPosUpperBound 7 9 := by
  intro A hvalid hne x
  set M := A.max' hne
  by_cases hM9 : M ≤ 9
  · exact coverable_of_le_budget hvalid.2 (fun a ha => Finset.le_max' A a ha) hM9
  · by_cases hM512 : M ≤ 512
    · exact hCert.small_seven_le_nine A hvalid hne (by omega) hM512 x
    · by_cases hhigh : ∃ a ∈ A, ∃ p, Nat.Prime p ∧ p ∣ a ∧ M / 9 < p
      · exact hCert.high_prime_group_elim A hvalid hne (by omega) hhigh x
      · have hle9 : ∀ a ∈ A, ∀ p, Nat.Prime p → p ∣ a → p ≤ M / 9 := by
          intro a ha p hp hpa
          by_contra hlt
          exact hhigh ⟨a, ha, p, hp, hpa, by omega⟩
        by_cases hMgap : M ≤ 12347
        · exact hCert.gap_seven_le_nine A hvalid hne (by omega) hMgap hle9 x
        · exact seven_bound_large hSmall hCert hvalid hne (by omega) hle9 x

/-- Global arbitrary-interval bound `g(7) ≤ 9`. -/
theorem hasUpperBound_seven_nine
    (hSmall : SmallOrderInputs) (hCert : FiniteCertificates) :
    HasUpperBound 7 9 :=
  hasUpperBound_of_hasPosUpperBound (by omega) (hasPosUpperBound_seven_nine hSmall hCert)

/-- Main result for Erdős Problem #708 (`n = 7`): `g(7) = 9`, conditional on `SmallOrderInputs`
and `FiniteCertificates`. -/
theorem erdos_708_g7_eq_9
    (hSmall : SmallOrderInputs) (hCert : FiniteCertificates) :
    HasUpperBound 7 9 ∧ ¬ HasUpperBound 7 8 :=
  ⟨hasUpperBound_seven_nine hSmall hCert, not_hasUpperBound_7_8⟩

end Erdos708
