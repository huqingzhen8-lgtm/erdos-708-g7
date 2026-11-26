import Erdos708.Basic
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Three Fundamental Covering Tools and Counterexample Closure

We formalize:
1. Factor-by-factor extension via the cumulative-GCD criterion (`coverable_mul_of_gcd_le`,
   `coverable_mul_list`, `coverable_mul_of_gcd_split`, `coverable_of_slot_seq`), and prove
   universally `Coverable A x 516 8` for the `M = 516` example from the manuscript.
2. The global two-modulus bound `g(2) ≤ 2` (`hasPosUpperBound_two`).
3. The per-prime valuation bound with pre-selected anchors (`valuation_bound_with_anchors`).
4. Reduction of any finite counterexample to an upward-closed one (`exists_upward_closed_counterexample`).
-/

namespace Erdos708

open scoped BigOperators

/-- Append one position (factor-by-factor) when `gcd H d ≤ M / j`. -/
lemma coverable_mul_of_gcd_le {x M j H d : ℕ} {B : Finset ℕ}
    (hBsub : B ⊆ PosInterval x M) (hBcard : B.card < j) (hHdvd : H ∣ ∏ b ∈ B, b)
    (hd1 : 1 ≤ d) (hdM : d ≤ M) (hgcd : Nat.gcd H d ≤ M / j) :
    ∃ B' ⊆ PosInterval x M, B'.card ≤ B.card + 1 ∧ (H * d) ∣ ∏ b ∈ B', b := by
  by_cases hfresh : ∃ y ∈ PosInterval x M, y ∉ B ∧ d ∣ y
  · rcases hfresh with ⟨y, hyI, hyB, hdy⟩
    refine ⟨insert y B, Finset.insert_subset_iff.mpr ⟨hyI, hBsub⟩, ?_, ?_⟩
    · simp [Finset.card_insert_of_notMem hyB]
    · rw [Finset.prod_insert hyB, Nat.mul_comm H d]
      exact Nat.mul_dvd_mul hdy hHdvd
  · push Not at hfresh
    have hMd : 1 ≤ M / d := Nat.div_pos hdM hd1
    have hne_mult : ((PosInterval x M).filter (fun y => d ∣ y)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hMd (card_multiples_ge x M d hd1))
    rcases hne_mult with ⟨y₀, hy₀⟩
    rw [Finset.mem_filter] at hy₀
    have hy₀B : y₀ ∈ B := by
      by_contra hnot
      exact hfresh y₀ hy₀.1 hnot hy₀.2
    have hddvd : d ∣ ∏ b ∈ B, b := dvd_trans hy₀.2 (Finset.dvd_prod_of_mem _ hy₀B)
    have hlcm : Nat.lcm H d ∣ ∏ b ∈ B, b := Nat.lcm_dvd hHdvd hddvd
    have hHpos : 1 ≤ H := Nat.pos_of_ne_zero (fun h0 => by
      subst h0
      exact posInterval_prod_ne_zero hBsub (zero_dvd_iff.mp hHdvd))
    have hgpos : 1 ≤ Nat.gcd H d := Nat.gcd_pos_of_pos_left d hHpos
    have hgj : Nat.gcd H d * j ≤ M :=
      le_trans (Nat.mul_le_mul_right j hgcd) (Nat.div_mul_le_self M j)
    have hmul_le : Nat.gcd H d * (B.card + 1) ≤ M :=
      le_trans (Nat.mul_le_mul_left _ hBcard) hgj
    obtain ⟨y, hyI, hyB, hgy⟩ := exists_fresh_multiple_of_mul_le (x := x) (M := M) (B := B) hgpos hmul_le
    refine ⟨insert y B, Finset.insert_subset_iff.mpr ⟨hyI, hBsub⟩, ?_, ?_⟩
    · simp [Finset.card_insert_of_notMem hyB]
    · rw [Finset.prod_insert hyB, ← Nat.lcm_mul_gcd H d, Nat.mul_comm (Nat.lcm H d) (Nat.gcd H d)]
      exact Nat.mul_dvd_mul hgy hlcm

/-- Append a list of divisors sequentially when each fits the remaining slot denominator. -/
lemma coverable_mul_list {x M H₀ : ℕ} {B₀ : Finset ℕ} :
    ∀ fs : List ℕ, B₀ ⊆ PosInterval x M → H₀ ∣ ∏ b ∈ B₀, b →
      (∀ f ∈ fs, 1 ≤ f) →
      (∀ r, (hr : r < fs.length) → fs[r] ≤ M / (B₀.card + 1 + r)) →
      ∃ B' ⊆ PosInterval x M, B'.card ≤ B₀.card + fs.length ∧ (H₀ * fs.prod) ∣ ∏ b ∈ B', b
  | [], hBsub, hHdvd, _, _ => ⟨B₀, hBsub, by simp, by simpa using hHdvd⟩
  | f :: rest, hBsub, hHdvd, hfpos, hcap => by
    have hf1 : 1 ≤ f := hfpos f (by simp)
    have hfM0 : f ≤ M / (B₀.card + 1) := by
      have h0 := hcap 0 (by simp)
      simp at h0
      exact h0
    have hfM : f ≤ M := le_trans hfM0 (Nat.div_le_self M _)
    have hgM : Nat.gcd H₀ f ≤ M / (B₀.card + 1) :=
      le_trans (Nat.gcd_le_right H₀ hf1) hfM0
    obtain ⟨B₁, hB₁sub, hB₁card, hH₁dvd⟩ :=
      coverable_mul_of_gcd_le hBsub (Nat.lt_succ_self _) hHdvd hf1 hfM hgM
    have hrest_cap : ∀ r, (hr : r < rest.length) → rest[r] ≤ M / (B₁.card + 1 + r) := by
      intro r hr
      have hcapr := hcap (r + 1) (by simp [hr])
      have hden : B₁.card + 1 + r ≤ B₀.card + 1 + (r + 1) := by omega
      exact le_trans hcapr (Nat.div_le_div_left hden (by omega))
    obtain ⟨B₂, hB₂sub, hB₂card, hH₂dvd⟩ :=
      coverable_mul_list rest hB₁sub hH₁dvd (fun g hg => hfpos g (by simp [hg])) hrest_cap
    refine ⟨B₂, hB₂sub, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa [List.prod_cons, Nat.mul_assoc] using hH₂dvd

/-- Split `gcd H d` into `fs.length ≥ 1` factors with adequate capacities when extending `B`. -/
lemma coverable_mul_of_gcd_split {x M H d : ℕ} {B : Finset ℕ} {fs : List ℕ}
    (hBsub : B ⊆ PosInterval x M) (hHdvd : H ∣ ∏ b ∈ B, b)
    (hd1 : 1 ≤ d) (hdM : d ≤ M) (hne : fs ≠ []) (hfs : Nat.gcd H d = fs.prod)
    (hfpos : ∀ f ∈ fs, 1 ≤ f)
    (hcap : ∀ r, (hr : r < fs.length) → fs[r] ≤ M / (B.card + 1 + r)) :
    ∃ B' ⊆ PosInterval x M, B'.card ≤ B.card + fs.length ∧ (H * d) ∣ ∏ b ∈ B', b := by
  by_cases hfresh : ∃ y ∈ PosInterval x M, y ∉ B ∧ d ∣ y
  · rcases hfresh with ⟨y, hyI, hyB, hdy⟩
    have hlen : 1 ≤ fs.length := List.length_pos_of_ne_nil hne
    refine ⟨insert y B, Finset.insert_subset_iff.mpr ⟨hyI, hBsub⟩, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hyB]
      omega
    · rw [Finset.prod_insert hyB, Nat.mul_comm H d]
      exact Nat.mul_dvd_mul hdy hHdvd
  · push Not at hfresh
    have hMd : 1 ≤ M / d := Nat.div_pos hdM hd1
    have hne_mult : ((PosInterval x M).filter (fun y => d ∣ y)).Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le hMd (card_multiples_ge x M d hd1))
    rcases hne_mult with ⟨y₀, hy₀⟩
    rw [Finset.mem_filter] at hy₀
    have hy₀B : y₀ ∈ B := by
      by_contra hnot
      exact hfresh y₀ hy₀.1 hnot hy₀.2
    have hddvd : d ∣ ∏ b ∈ B, b := dvd_trans hy₀.2 (Finset.dvd_prod_of_mem _ hy₀B)
    have hlcm : Nat.lcm H d ∣ ∏ b ∈ B, b := Nat.lcm_dvd hHdvd hddvd
    obtain ⟨B', hB'sub, hB'card, hB'dvd⟩ := coverable_mul_list fs hBsub hlcm hfpos hcap
    refine ⟨B', hB'sub, hB'card, ?_⟩
    rw [← Nat.lcm_mul_gcd H d, hfs]
    exact hB'dvd

/-- Inductive validity predicate for a universal cumulative-GCD slot sequence. -/
def SlotSeqValid (M idx paid : ℕ) : List ℕ → Prop
  | [] => True
  | d :: rest => 1 ≤ d ∧ d ≤ M ∧ Nat.gcd paid d ≤ M / idx ∧ SlotSeqValid M (idx + 1) (paid * d) rest

/-- Computable kernel checker for a cumulative-GCD slot sequence. -/
def checkSlotSeq (M idx paid : ℕ) : List ℕ → Bool
  | [] => true
  | d :: rest => decide (1 ≤ d ∧ d ≤ M ∧ Nat.gcd paid d ≤ M / idx) && checkSlotSeq M (idx + 1) (paid * d) rest

lemma checkSlotSeq_sound {M idx paid : ℕ} :
    ∀ ds : List ℕ, checkSlotSeq M idx paid ds = true → SlotSeqValid M idx paid ds
  | [], _ => trivial
  | d :: rest, h => by
    simp only [checkSlotSeq, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2.1, h.1.2.2, checkSlotSeq_sound rest h.2⟩

private lemma coverable_of_slotSeqValid_aux {x M : ℕ} :
    ∀ (ds : List ℕ) (idx paid : ℕ) (B : Finset ℕ),
      B ⊆ PosInterval x M → B.card + 1 ≤ idx → paid ∣ ∏ b ∈ B, b →
      SlotSeqValid M idx paid ds →
      ∃ B' ⊆ PosInterval x M, B'.card + 1 ≤ idx + ds.length ∧ (paid * ds.prod) ∣ ∏ b ∈ B', b
  | [], idx, paid, B, hBsub, hBcard, hBdvd, _ =>
    ⟨B, hBsub, by simpa using hBcard, by simpa using hBdvd⟩
  | d :: rest, idx, paid, B, hBsub, hBcard, hBdvd, ⟨hd1, hdM, hgcd, hrest⟩ => by
    have hj : B.card < idx := by omega
    have hdiv : M / idx ≤ M / (B.card + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hgcd' : Nat.gcd paid d ≤ M / (B.card + 1) := le_trans hgcd hdiv
    obtain ⟨B₁, hB₁sub, hB₁card, hB₁dvd⟩ :=
      coverable_mul_of_gcd_le hBsub (Nat.lt_succ_self _) hBdvd hd1 hdM hgcd'
    have hidx1 : B₁.card + 1 ≤ idx + 1 := by omega
    obtain ⟨B₂, hB₂sub, hB₂card, hB₂dvd⟩ :=
      coverable_of_slotSeqValid_aux rest (idx + 1) (paid * d) B₁ hB₁sub hidx1 hB₁dvd hrest
    refine ⟨B₂, hB₂sub, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · simpa [List.prod_cons, Nat.mul_assoc] using hB₂dvd

theorem coverable_of_slot_seq {A : Finset ℕ} {x M : ℕ} {ds : List ℕ}
    (hprod : (∏ a ∈ A, a) ∣ ds.prod) (hcheck : checkSlotSeq M 1 1 ds = true) :
    Coverable A x M ds.length := by
  obtain ⟨B, hBsub, hBcard, hBdvd⟩ :=
    coverable_of_slotSeqValid_aux ds 1 1 ∅ (Finset.empty_subset _) (by simp) (by simp)
      (checkSlotSeq_sound ds hcheck)
  refine ⟨B, hBsub, ?_, dvd_trans hprod (by simpa using hBdvd)⟩
  omega

/-- The explicit `M = 516` terminal certificate from the manuscript covers every shift in 8 slots. -/
theorem example_M516_coverable :
    ∀ x : ℕ, Coverable {387, 425, 430, 459, 500, 510, 516} x 516 8 := by
  intro x
  exact coverable_of_slot_seq (x := x) (M := 516)
    (ds := [43, 43, 215, 375, 425, 289, 480, 486]) (by decide) (by decide)

/-- Universal two-modulus bound `g(2) ≤ 2`. -/
theorem hasPosUpperBound_two : HasPosUpperBound 2 2 := by
  intro A hvalid hne x
  set M := A.max' hne
  have hMmem : M ∈ A := Finset.max'_mem A hne
  have hM2 : 2 ≤ M := hvalid.2 M hMmem
  have herase_card : (A.erase M).card = 1 := by
    rw [Finset.card_erase_of_mem hMmem, hvalid.1]
  obtain ⟨a, haeq⟩ := Finset.card_eq_one.mp herase_card
  have haA : a ∈ A := Finset.mem_of_mem_erase (by rw [haeq]; exact Finset.mem_singleton_self a)
  have hane : a ≠ M := Finset.ne_of_mem_erase (by rw [haeq]; exact Finset.mem_singleton_self a)
  have hale : a ≤ M := Finset.le_max' A a haA
  have halt : a < M := lt_of_le_of_ne hale hane
  have ha2 : 2 ≤ a := hvalid.2 a haA
  obtain ⟨y₁, hy₁I, _, ha_dvd⟩ :=
    exists_fresh_multiple (x := x) (M := M) (B := ∅) (d := a) (by omega)
      (by
        rw [Finset.card_empty]
        exact Nat.div_pos hale (by omega))
  set g := Nat.gcd a M
  have hg_lt : g < M := lt_of_le_of_lt (Nat.gcd_le_left M (by omega)) halt
  have hg_dvd : g ∣ M := Nat.gcd_dvd_right a M
  have hg_le_half : g ≤ M / 2 := by
    rcases hg_dvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := fun h0 => by subst h0; omega
    have hq1 : q ≠ 1 := fun h1 => by subst h1; omega
    have hq2 : 2 ≤ q := by omega
    have hg2 : g * 2 ≤ M := by
      calc
        g * 2 ≤ g * q := Nat.mul_le_mul_left g hq2
        _ = M := hq.symm
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hg2
  obtain ⟨B', hB'sub, hB'card, hB'dvd⟩ :=
    coverable_mul_of_gcd_le (x := x) (M := M) (j := 2) (B := {y₁})
      (Finset.singleton_subset_iff.mpr hy₁I) (by simp) (by simpa using ha_dvd)
      (by omega) le_rfl hg_le_half
  refine ⟨B', hB'sub, by simp at hB'card; omega, ?_⟩
  have hprodA : ∏ z ∈ A, z = a * M := by
    calc
      ∏ z ∈ A, z = M * ∏ z ∈ A.erase M, z := (Finset.mul_prod_erase A id hMmem).symm
      _ = M * a := by rw [haeq, Finset.prod_singleton]
      _ = a * M := Nat.mul_comm M a
  simpa [hprodA] using hB'dvd

private lemma exists_top_valuation_subset (R : Finset ℕ) (p : ℕ) :
    ∀ s, s ≤ R.card →
      ∃ S ⊆ R, S.card = s ∧ ∀ u ∈ S, ∀ v ∈ R \ S, v.factorization p ≤ u.factorization p
  | 0, _ => ⟨∅, Finset.empty_subset _, rfl, fun _ hu => False.elim (Finset.notMem_empty _ hu)⟩
  | s + 1, hs => by
    obtain ⟨S, hSR, hScard, hSdom⟩ := exists_top_valuation_subset R p s (by omega)
    have hdiff_ne : (R \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hSR]
      omega
    obtain ⟨u, huDiff, huMax⟩ := Finset.exists_max_image (R \ S) (fun z => z.factorization p) hdiff_ne
    have huR : u ∈ R := (Finset.mem_sdiff.mp huDiff).1
    have huNotS : u ∉ S := (Finset.mem_sdiff.mp huDiff).2
    refine ⟨insert u S, Finset.insert_subset_iff.mpr ⟨huR, hSR⟩, by simp [huNotS, hScard], ?_⟩
    intro x hx v hv
    rw [Finset.mem_sdiff] at hv
    have hvDiff : v ∈ R \ S := Finset.mem_sdiff.mpr ⟨hv.1, fun h => hv.2 (Finset.mem_insert_of_mem h)⟩
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact huMax v hvDiff
    · exact hSdom x hxS v hvDiff

/-- Per-prime valuation lower bound with pre-selected anchors `A₀`. -/
theorem valuation_bound_with_anchors {x M p t K : ℕ} (hp : Nat.Prime p)
    {A₀ : Finset ℕ} (hA₀ : A₀ ⊆ PosInterval x M)
    {c : ℕ → ℕ} (hc : ∀ j ∈ Finset.Icc 1 K, c j ≤ (A₀.filter (fun b => p ^ j ∣ b)).card) :
    ∃ B ⊆ PosInterval x M, B.card ≤ A₀.card + t ∧
      ∑ j ∈ Finset.Icc 1 K, max (c j) (min (c j + t) (M / p ^ j)) ≤ (∏ b ∈ B, b).factorization p := by
  let R := PosInterval x M \ A₀
  let s := min t R.card
  obtain ⟨S, hSR, hScard, hSdom⟩ := exists_top_valuation_subset R p s (Nat.min_le_right _ _)
  let B := A₀ ∪ S
  have hBsub : B ⊆ PosInterval x M := Finset.union_subset hA₀ (fun u hu => (Finset.mem_sdiff.mp (hSR hu)).1)
  have hBcard : B.card ≤ A₀.card + t := by
    calc
      B.card ≤ A₀.card + S.card := Finset.card_union_le _ _
      _ ≤ A₀.card + t := by omega
  have hdisj : Disjoint A₀ S := Finset.disjoint_left.mpr fun z hzA hzS =>
    (Finset.mem_sdiff.mp (hSR hzS)).2 hzA
  have hj_bound : ∀ j ∈ Finset.Icc 1 K,
      max (c j) (min (c j + t) (M / p ^ j)) ≤ (B.filter (fun b => p ^ j ∣ b)).card := by
    intro j hj
    have hcj := hc j hj
    have hsplit : (B.filter (fun b => p ^ j ∣ b)).card =
        (A₀.filter (fun b => p ^ j ∣ b)).card + (S.filter (fun b => p ^ j ∣ b)).card := by
      rw [show B.filter (fun b => p ^ j ∣ b) =
        A₀.filter (fun b => p ^ j ∣ b) ∪ S.filter (fun b => p ^ j ∣ b) from by
          ext b; simp [B, Finset.mem_filter, Finset.mem_union]; tauto]
      exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)
    apply max_le
    · omega
    · by_cases hall : ∀ u ∈ S, p ^ j ∣ u
      · have hSfilt : (S.filter (fun b => p ^ j ∣ b)).card = s := by
          rw [Finset.filter_true_of_mem hall, hScard]
        by_cases htR : t ≤ R.card
        · have : s = t := Nat.min_eq_left htR
          have : c j + t ≤ (B.filter (fun b => p ^ j ∣ b)).card := by omega
          exact le_trans (min_le_left _ _) this
        · have hsR : s = R.card := Nat.min_eq_right (le_of_not_ge htR)
          have hSR_eq : S = R := Finset.eq_of_subset_of_card_le hSR (by omega)
          have hBeq : B = PosInterval x M := by
            ext z
            simp only [B, R, hSR_eq, Finset.mem_union, Finset.mem_sdiff]
            constructor
            · rintro (hz | hz)
              · exact hA₀ hz
              · exact hz.1
            · intro hz
              by_cases hzA : z ∈ A₀ <;> [left; right] <;> [exact hzA; exact ⟨hz, hzA⟩]
          have hpow1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
          have hmult := card_multiples_ge x M (p ^ j) hpow1
          rw [← hBeq] at hmult
          exact le_trans (min_le_right _ _) hmult
      · push Not at hall
        rcases hall with ⟨u, huS, hu_ndvd⟩
        have hsub : (PosInterval x M).filter (fun b => p ^ j ∣ b) ⊆ B.filter (fun b => p ^ j ∣ b) := by
          intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨?_, hv.2⟩
          by_cases hvA : v ∈ A₀
          · exact Finset.mem_union_left S hvA
          · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hv.1, hvA⟩
            by_cases hvS : v ∈ S
            · exact Finset.mem_union_right A₀ hvS
            · exfalso
              have hv_diff : v ∈ R \ S := Finset.mem_sdiff.mpr ⟨hvR, hvS⟩
              have hle_fac := hSdom u huS v hv_diff
              have hj_le_v : j ≤ v.factorization p :=
                (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (posInterval_pos hv.1))).mp hv.2
              have hj_le_u : j ≤ u.factorization p := le_trans hj_le_v hle_fac
              have hu_pos : u ≠ 0 := Nat.ne_of_gt (posInterval_pos (hBsub (Finset.mem_union_right A₀ huS)))
              exact hu_ndvd ((hp.pow_dvd_iff_le_factorization hu_pos).mpr hj_le_u)
        have hpow1 : 1 ≤ p ^ j := Nat.one_le_pow j p hp.pos
        exact le_trans (min_le_right _ _)
          (le_trans (card_multiples_ge x M (p ^ j) hpow1) (Finset.card_le_card hsub))
  refine ⟨B, hBsub, hBcard, ?_⟩
  have hBne : ∀ b ∈ B, b ≠ 0 := fun b hb => Nat.ne_of_gt (posInterval_pos (hBsub hb))
  calc
    ∑ j ∈ Finset.Icc 1 K, max (c j) (min (c j + t) (M / p ^ j))
        ≤ ∑ j ∈ Finset.Icc 1 K, (B.filter (fun b => p ^ j ∣ b)).card := Finset.sum_le_sum hj_bound
    _ = ∑ j ∈ Finset.Icc 1 K, ∑ b ∈ B, (if p ^ j ∣ b then 1 else 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.card_filter]
    _ = ∑ b ∈ B, ∑ j ∈ Finset.Icc 1 K, (if p ^ j ∣ b then 1 else 0) := Finset.sum_comm
    _ ≤ ∑ b ∈ B, b.factorization p := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbf : (Finset.Icc 1 K).filter (fun j => p ^ j ∣ b) ⊆ Finset.Icc 1 (b.factorization p) := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rw [Finset.mem_Icc]
          exact ⟨hj.1.1, (hp.pow_dvd_iff_le_factorization (hBne b hb)).mp hj.2⟩
        calc
          ∑ j ∈ Finset.Icc 1 K, (if p ^ j ∣ b then 1 else 0)
              = ((Finset.Icc 1 K).filter (fun j => p ^ j ∣ b)).card := by rw [Finset.card_filter]
          _ ≤ (Finset.Icc 1 (b.factorization p)).card := Finset.card_le_card hbf
          _ = b.factorization p := by simp [Nat.card_Icc]
    _ = (∏ b ∈ B, b).factorization p := by
        rw [Nat.factorization_prod hBne, Finset.sum_apply']

/-- Any counterexample with maximum `M` can be replaced by one upward-closed under multiples `≤ M`. -/
theorem exists_upward_closed_counterexample {n M k : ℕ}
    (hex : ∃ A, ValidInput n A ∧ ∃ hne : A.Nonempty, A.max' hne = M ∧ ∀ x, ¬ Coverable A x M k) :
    ∃ A', ValidInput n A' ∧ ∃ hne' : A'.Nonempty, A'.max' hne' = M ∧
      (∀ x, ¬ Coverable A' x M k) ∧
      (∀ a ∈ A', ∀ m, 2 ≤ m → m * a ≤ M → m * a ∈ A') := by
  classical
  have hbad : ∃ s : ℕ, ∃ A, ValidInput n A ∧ (∃ hne : A.Nonempty, A.max' hne = M) ∧
      (∀ x, ¬ Coverable A x M k) ∧ n * M - (∑ a ∈ A, a) = s := by
    rcases hex with ⟨A, hA, hne, hmax, hncov⟩
    exact ⟨n * M - ∑ a ∈ A, a, A, hA, ⟨hne, hmax⟩, hncov, rfl⟩
  let s₀ := Nat.find hbad
  obtain ⟨A', hA', ⟨hne', hmax'⟩, hncov', hs₀⟩ := Nat.find_spec hbad
  have hbound : ∑ a ∈ A', a ≤ n * M := by
    calc
      ∑ a ∈ A', a ≤ ∑ _a ∈ A', M := Finset.sum_le_sum fun a ha => by
        rw [← hmax']; exact Finset.le_max' A' a ha
      _ = A'.card * M := by simp
      _ = n * M := by rw [hA'.1]
  refine ⟨A', hA', hne', hmax', hncov', ?_⟩
  intro a ha m hm2 hmM
  by_contra hnot
  let a' := m * a
  have ha'lt : a < a' := by
    have ha2 := hA'.2 a ha
    have hmul : 2 * a ≤ m * a := Nat.mul_le_mul_right a hm2
    dsimp [a']
    omega
  have haM : a ≠ M := by
    rintro rfl
    omega
  have hMmem : M ∈ A' := by
    rw [← hmax']
    exact Finset.max'_mem A' hne'
  have hM_erase : M ∈ A'.erase a := Finset.mem_erase.mpr ⟨haM.symm, hMmem⟩
  let A'' := insert a' (A'.erase a)
  have ha'_not_erase : a' ∉ A'.erase a := fun h => hnot (Finset.mem_of_mem_erase h)
  have hcard'' : A''.card = n := by
    rw [Finset.card_insert_of_notMem ha'_not_erase, Finset.card_erase_of_mem ha, hA'.1]
    have hpos_card : 1 ≤ n := by
      rw [← hA'.1]
      exact Finset.card_pos.mpr ⟨a, ha⟩
    omega
  have hvalid'' : ValidInput n A'' := by
    refine ⟨hcard'', ?_⟩
    intro z hz
    rw [Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · have := hA'.2 a ha
      omega
    · exact hA'.2 z (Finset.mem_of_mem_erase hz)
  have hne'' : A''.Nonempty := ⟨M, Finset.mem_insert_of_mem hM_erase⟩
  have hmax'' : A''.max' hne'' = M := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro z hz
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · exact hmM
      · rw [← hmax']
        exact Finset.le_max' A' z (Finset.mem_of_mem_erase hz)
    · exact Finset.le_max' A'' M (Finset.mem_insert_of_mem hM_erase)
  have hdvd'' : (∏ z ∈ A', z) ∣ ∏ z ∈ A'', z := by
    have hsplit1 : ∏ z ∈ A', z = a * ∏ z ∈ A'.erase a, z :=
      (Finset.mul_prod_erase A' id ha).symm
    have hsplit2 : ∏ z ∈ A'', z = a' * ∏ z ∈ A'.erase a, z := by
      simpa [A''] using Finset.prod_insert ha'_not_erase
    rw [hsplit1, hsplit2]
    dsimp [a']
    refine ⟨m, by ring⟩
  have hncov'' : ∀ x, ¬ Coverable A'' x M k := by
    intro x ⟨B, hBsub, hBcard, hBdvd⟩
    exact hncov' x ⟨B, hBsub, hBcard, dvd_trans hdvd'' hBdvd⟩
  have hsum'' : ∑ z ∈ A', z < ∑ z ∈ A'', z := by
    have hs1 : ∑ z ∈ A', z = a + ∑ z ∈ A'.erase a, z :=
      (Finset.add_sum_erase A' id ha).symm
    have hs2 : ∑ z ∈ A'', z = a' + ∑ z ∈ A'.erase a, z := by
      simpa [A''] using Finset.sum_insert ha'_not_erase
    omega
  have hbound'' : ∑ z ∈ A'', z ≤ n * M := by
    calc
      ∑ z ∈ A'', z ≤ ∑ _z ∈ A'', M := Finset.sum_le_sum fun z hz => by
        rw [← hmax'']; exact Finset.le_max' A'' z hz
      _ = n * M := by simp [hcard'']
  have hmin : n * M - ∑ z ∈ A'', z < s₀ := by
    omega
  exact Nat.find_min hbad hmin ⟨A'', hvalid'', ⟨hne'', hmax''⟩, hncov'', rfl⟩

end Erdos708
