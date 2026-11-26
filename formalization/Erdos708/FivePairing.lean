import Erdos708.LargeReduction
import Mathlib.Logic.Relation

/-!
# Multigraph Pairing Reduction and Full 5+4 Covering Theorem

This module proves:
1. Partition lower bound `partition_sum_ge_five`: every positive partition of `7` satisfies
   `∑ pairsNeeded(e_j) ≥ 5`, verified via kernel `decide` over all ordered compositions.
2. `ValidPairingSteps` soundness `coverable_of_validPairingSteps`: any valid sequence of
   `t ≤ 5` distinct-endpoint and self-loop pairings over primes `≤ M/9` realizes `∏ p ∈ V, p^{used p}`
   in `≤ t` positions of `PosInterval x M`.
3. `spanning_tree_pairing`: any connected component with `t < |V|` admits `t` distinct-endpoint
   spanning-tree pairings without exceeding multiplicity `1` per edge.
4. `connected_components_pairing`: decomposing the `7`-edge prime-pair multigraph into connected
   components and merging `spanning_tree_pairing` (`|V| > t(e)`) with `multigraph_five_pairs`
   (`1 ≤ |V| ≤ t(e)`) produces `5` valid pairing steps.
5. `five_pairs_and_four_slots_cover`: combining those `5` pairing positions with the `4` remaining
   cofactor-verified slots (`6, 7, 8, 9`) gives `Coverable A x M 9`.
-/

namespace Erdos708

open scoped BigOperators Classical

/-! ## Section 1: Partition Sum Inequality via Kernel `decide` -/

/-- Required pairings `t(e)` for a connected component with `e` edges. -/
def pairsNeeded : ℕ → ℕ
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 4
  | 7 => 5
  | _ => 0

/-- Exhaustive structurally-recursive checker over all ordered positive compositions of `≤ 7`. -/
def checkPartitions : ℕ → ℕ → ℕ → Bool
  | _, 0, acc => decide (5 ≤ acc)
  | 0, _ + 1, _ => false
  | fuel + 1, rem + 1, acc =>
    [1, 2, 3, 4, 5, 6, 7].all fun e =>
      if e ≤ rem + 1 then checkPartitions fuel (rem + 1 - e) (acc + pairsNeeded e) else true

/-- Kernel `decide` check over all ordered compositions of `7`. -/
theorem partition_sum_kernel_check : checkPartitions 7 7 0 = true := by
  decide

private lemma checkPartitions_sound :
    ∀ (es : List ℕ) (fuel rem acc : ℕ),
      checkPartitions fuel rem acc = true →
      rem ≤ 7 →
      es.length ≤ fuel →
      (∀ e ∈ es, 1 ≤ e) →
      es.sum = rem →
      5 ≤ acc + (es.map pairsNeeded).sum
  | [], _, 0, acc, hchk, _, _, _, _ => by
    simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    unfold checkPartitions at hchk
    exact decide_eq_true_eq.mp hchk
  | [], _, rem + 1, _, _, _, _, _, hsum => by
    simp at hsum
  | e :: rest, _, 0, _, _, _, _, hpos, hsum => by
    have he1 : 1 ≤ e := hpos e (by simp)
    simp only [List.sum_cons] at hsum
    omega
  | e :: rest, 0, rem + 1, _, _, _, hlen, _, _ => by
    simp only [List.length_cons] at hlen
    omega
  | e :: rest, fuel + 1, rem + 1, acc, hchk, hrem, hlen, hpos, hsum => by
    have he1 : 1 ≤ e := hpos e (by simp)
    have hsum_cons : e + rest.sum = rem + 1 := by simpa [List.sum_cons] using hsum
    have he_le : e ≤ rem + 1 := by omega
    have he7 : e ≤ 7 := by omega
    have he_mem : e ∈ [1, 2, 3, 4, 5, 6, 7] := by
      have : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 ∨ e = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    unfold checkPartitions at hchk
    rw [List.all_eq_true] at hchk
    have hstep := hchk e he_mem
    simp only [he_le, ↓reduceIte] at hstep
    have ih := checkPartitions_sound rest fuel (rem + 1 - e) (acc + pairsNeeded e) hstep
      (by omega) (by simp only [List.length_cons] at hlen; omega)
      (fun d hd => hpos d (by simp [hd])) (by omega)
    simp only [List.map_cons, List.sum_cons]
    omega

/-- Any positive partition of `7` requires at least `5` pairings in total. -/
theorem partition_sum_ge_five {es : List ℕ} (hpos : ∀ e ∈ es, 1 ≤ e) (hsum : es.sum = 7) :
    5 ≤ (es.map pairsNeeded).sum := by
  have hlen : es.length ≤ 7 := by
    have hsum_ge : es.length ≤ es.sum := by
      clear hsum
      induction es with
      | nil => simp
      | cons e rest ih =>
        have he1 := hpos e (by simp)
        have ih' := ih fun d hd => hpos d (by simp [hd])
        simp only [List.length_cons, List.sum_cons]
        omega
    omega
  simpa using checkPartitions_sound es 7 7 0 partition_sum_kernel_check le_rfl hlen hpos hsum

/-! ## Section 2: Multigraph Degrees, Multiplicities, Capacities, and Connectivity -/

/-- Degree of vertex `u` in multigraph `edges` (self-loops contribute `2`). -/
def edgeDeg (edges : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  (edges.map fun e => (if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0)).sum

/-- Number of edges in `edges` joining `{u, v}` (unordered). -/
def edgeMult (edges : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  (edges.filter fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))).length

/-- Component-normalized pairing capacity on vertex indices `0 .. v - 1` (`0 .. s - 1` small). -/
def multigraphCap (s : ℕ) (edges : List (ℕ × ℕ)) (u v : ℕ) : ℕ :=
  max (edgeMult edges u v) (if u < s ∧ v < s then 1 else 0)

/-- Global prime-graph pairing capacity for threshold `M`. -/
def globalCap (M : ℕ) (edges : List (ℕ × ℕ)) (p q : ℕ) : ℕ :=
  max (edgeMult edges p q) (if 1 ≤ p ∧ 1 ≤ q ∧ p ^ 2 ≤ M ∧ q ^ 2 ≤ M then 1 else 0)

/-- Symmetric adjacency relation induced by `edges`. -/
def Adj (edges : List (ℕ × ℕ)) (u v : ℕ) : Prop :=
  ∃ e ∈ edges, (e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u)

/-- Connectivity of multigraph `edges` restricted to vertex set `V`. -/
def IsConnectedOn (V : Finset ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  ∀ u ∈ V, ∀ w ∈ V, Relation.ReflTransGen (Adj edges) u w

/-- Connectivity on `Finset.range v` (matching `large/verify_multigraphs.py`). -/
def IsConnectedGraph (v : ℕ) (edges : List (ℕ × ℕ)) : Prop :=
  IsConnectedOn (Finset.range v) edges

lemma edgeDeg_nil (u : ℕ) : edgeDeg [] u = 0 := rfl

lemma edgeDeg_cons (e : ℕ × ℕ) (edges : List (ℕ × ℕ)) (u : ℕ) :
    edgeDeg (e :: edges) u =
      ((if e.1 = u then 1 else 0) + (if e.2 = u then 1 else 0)) + edgeDeg edges u := rfl

lemma edgeDeg_append (e₁ e₂ : List (ℕ × ℕ)) (u : ℕ) :
    edgeDeg (e₁ ++ e₂) u = edgeDeg e₁ u + edgeDeg e₂ u := by
  simp [edgeDeg, List.map_append, List.sum_append]

lemma edgeDeg_perm {e₁ e₂ : List (ℕ × ℕ)} (h : e₁.Perm e₂) (u : ℕ) :
    edgeDeg e₁ u = edgeDeg e₂ u :=
  (h.map _).sum_eq

lemma edgeDeg_eq_zero_of_not_mem {edges : List (ℕ × ℕ)} {u : ℕ}
    (h : ∀ e ∈ edges, e.1 ≠ u ∧ e.2 ≠ u) : edgeDeg edges u = 0 := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    have he := h e (by simp)
    rw [edgeDeg_cons, ih fun e' he' => h e' (by simp [he'])]
    simp [he.1, he.2]

lemma edgeMult_comm (edges : List (ℕ × ℕ)) (u v : ℕ) :
    edgeMult edges u v = edgeMult edges v u := by
  dsimp [edgeMult]
  congr 1
  apply List.filter_congr
  intro e _
  simp only [decide_eq_decide]
  tauto

lemma edgeMult_sublist {e₁ e₂ : List (ℕ × ℕ)} (h : e₁.Sublist e₂) (u v : ℕ) :
    edgeMult e₁ u v ≤ edgeMult e₂ u v :=
  (h.filter _).length_le

lemma adj_symm {edges : List (ℕ × ℕ)} {u v : ℕ} (h : Adj edges u v) : Adj edges v u := by
  rcases h with ⟨e, he, hdir | hdir⟩ <;> exact ⟨e, he, by tauto⟩

lemma adj_mono {e₁ e₂ : List (ℕ × ℕ)} (hsub : ∀ e ∈ e₁, e ∈ e₂) {u v : ℕ}
    (h : Adj e₁ u v) : Adj e₂ u v := by
  rcases h with ⟨e, he, hdir⟩
  exact ⟨e, hsub e he, hdir⟩

/-! ## Section 3: Inductive `ValidPairingSteps` Relation and Combinators -/

/-- Inductive witness that a multigraph pairing sequence uses `t` valid pairing operations
starting from initial vertex usage `used` and terminating at `usedF`. -/
inductive ValidPairingSteps (deg : ℕ → ℕ) (cap : ℕ → ℕ → ℕ) :
    (ℕ → ℕ) → (ℕ → ℕ) → ℕ → Prop where
  | done (used : ℕ → ℕ) : ValidPairingSteps deg cap used used 0
  | step_distinct {u v ℓ : ℕ} {used usedF : ℕ → ℕ} {rem : ℕ} :
      u ≠ v → (used u = 0 ∨ used v = 0) →
      1 ≤ ℓ → ℓ ≤ cap u v →
      used u + ℓ ≤ deg u → used v + ℓ ≤ deg v →
      ValidPairingSteps deg cap
        (fun p => used p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0))
        usedF rem →
      ValidPairingSteps deg cap used usedF (ℓ + rem)
  | step_loop {u ℓ : ℕ} {used usedF : ℕ → ℕ} {rem : ℕ} :
      used u ≤ 1 →
      1 ≤ ℓ → ℓ ≤ cap u u →
      used u + 2 * ℓ ≤ deg u →
      ValidPairingSteps deg cap
        (fun p => used p + (if p = u then 2 * ℓ else 0))
        usedF rem →
      ValidPairingSteps deg cap used usedF (ℓ + rem)

lemma ValidPairingSteps.mono {deg₁ deg₂ : ℕ → ℕ} {cap₁ cap₂ : ℕ → ℕ → ℕ}
    (hdeg : ∀ p, deg₁ p ≤ deg₂ p) (hcap : ∀ u v, cap₁ u v ≤ cap₂ u v)
    {u0 uF : ℕ → ℕ} {t : ℕ} (h : ValidPairingSteps deg₁ cap₁ u0 uF t) :
    ValidPairingSteps deg₂ cap₂ u0 uF t := by
  induction h with
  | done used => exact .done used
  | step_distinct huv hfresh h1 hcap' hu hv _ ih =>
    exact .step_distinct huv hfresh h1 (le_trans hcap' (hcap _ _))
      (le_trans hu (hdeg _)) (le_trans hv (hdeg _)) ih
  | step_loop hu1 h1 hcap' hu _ ih =>
    exact .step_loop hu1 h1 (le_trans hcap' (hcap _ _)) (le_trans hu (hdeg _)) ih

lemma ValidPairingSteps.truncate {deg : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    {u0 uF : ℕ → ℕ} {T : ℕ} (h : ValidPairingSteps deg cap u0 uF T) :
    ∀ t ≤ T, ∃ u', ValidPairingSteps deg cap u0 u' t := by
  induction h with
  | done used =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨used, .done used⟩
  | @step_distinct u v ℓ used usedF rem huv hfresh h1 hcap' hu hv hnext ih =>
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨used, .done used⟩
    · by_cases htle : t ≤ ℓ
      · refine ⟨fun p => used p + (if p = u then t else 0) + (if p = v then t else 0), ?_⟩
        exact .step_distinct huv hfresh (by omega) (le_trans htle hcap')
          (by omega) (by omega) (.done _)
      · obtain ⟨u', hu'⟩ := ih (t - ℓ) (by omega)
        refine ⟨u', ?_⟩
        rw [show t = ℓ + (t - ℓ) by omega]
        exact .step_distinct huv hfresh h1 hcap' hu hv hu'
  | @step_loop u ℓ used usedF rem hu1 h1 hcap' hu hnext ih =>
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact ⟨used, .done used⟩
    · by_cases htle : t ≤ ℓ
      · refine ⟨fun p => used p + (if p = u then 2 * t else 0), ?_⟩
        exact .step_loop hu1 (by omega) (le_trans htle hcap') (by omega) (.done _)
      · obtain ⟨u', hu'⟩ := ih (t - ℓ) (by omega)
        refine ⟨u', ?_⟩
        rw [show t = ℓ + (t - ℓ) by omega]
        exact .step_loop hu1 h1 hcap' hu hu'

lemma ValidPairingSteps.shift {deg : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    {u0 uF : ℕ → ℕ} {t : ℕ} (h : ValidPairingSteps deg cap u0 uF t)
    (base : ℕ → ℕ) (hbase : ∀ p, 0 < deg p → base p = 0) :
    ValidPairingSteps deg cap (fun p => base p + u0 p) (fun p => base p + uF p) t := by
  induction h with
  | done used => exact .done _
  | @step_distinct u v ℓ used usedF rem huv hfresh h1 hcap' hu hv _ ih =>
    have hbu : base u = 0 := hbase u (by omega)
    have hbv : base v = 0 := hbase v (by omega)
    have hfresh' : base u + used u = 0 ∨ base v + used v = 0 := by simpa [hbu, hbv] using hfresh
    have hfun : (fun p => base p + used p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0)) =
        (fun p => base p + (used p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0))) := by
      funext p; omega
    refine .step_distinct huv hfresh' h1 hcap' (by omega) (by omega) ?_
    rw [hfun]
    exact ih
  | @step_loop u ℓ used usedF rem hu1 h1 hcap' hu _ ih =>
    have hbu : base u = 0 := hbase u (by omega)
    have hfun : (fun p => base p + used p + (if p = u then 2 * ℓ else 0)) =
        (fun p => base p + (used p + (if p = u then 2 * ℓ else 0))) := by
      funext p; omega
    refine .step_loop (by omega) h1 hcap' (by omega) ?_
    rw [hfun]
    exact ih

lemma ValidPairingSteps.trans {deg : ℕ → ℕ} {cap : ℕ → ℕ → ℕ}
    {u0 u1 u2 : ℕ → ℕ} {t₁ t₂ : ℕ}
    (h1 : ValidPairingSteps deg cap u0 u1 t₁)
    (h2 : ValidPairingSteps deg cap u1 u2 t₂) :
    ValidPairingSteps deg cap u0 u2 (t₁ + t₂) := by
  induction h1 with
  | done _ => simpa using h2
  | step_distinct huv hfresh h1 hcap' hu hv _ ih =>
    rw [Nat.add_assoc]
    exact .step_distinct huv hfresh h1 hcap' hu hv (ih h2)
  | step_loop hu1 h1 hcap' hu _ ih =>
    rw [Nat.add_assoc]
    exact .step_loop hu1 h1 hcap' hu (ih h2)

lemma ValidPairingSteps.spec {deg : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {V : Finset ℕ}
    (hsupp : ∀ p, 0 < deg p → p ∈ V) :
    ∀ {u0 uF : ℕ → ℕ} {t : ℕ},
      ValidPairingSteps deg cap u0 uF t →
      (∀ p, u0 p ≤ deg p) →
      (∀ p ∉ V, u0 p = 0) →
      (∀ p, uF p ≤ deg p) ∧ (∀ p ∉ V, uF p = 0) ∧ ∑ p ∈ V, uF p = ∑ p ∈ V, u0 p + 2 * t
  | u0, _, _, .done _, hle, hout => ⟨hle, hout, by simp⟩
  | u0, uF, _, @ValidPairingSteps.step_distinct _ _ u v ℓ _ _ rem huv hfresh h1 hcap' hu hv hnext,
      hle, hout => by
    have huV : u ∈ V := hsupp u (by omega)
    have hvV : v ∈ V := hsupp v (by omega)
    let u1 : ℕ → ℕ := fun p => u0 p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0)
    have hle1 : ∀ p, u1 p ≤ deg p := fun p => by
      dsimp [u1]
      by_cases hpu : p = u
      · rw [hpu]; simp only [↓reduceIte, huv, Nat.add_zero]; exact hu
      · by_cases hpv : p = v
        · rw [hpv]; simp only [huv.symm, ↓reduceIte, Nat.add_zero]; exact hv
        · simp only [hpu, hpv, ↓reduceIte, Nat.add_zero]; exact hle p
    have hout1 : ∀ p ∉ V, u1 p = 0 := fun p hp => by
      dsimp [u1]
      have hpu : p ≠ u := fun h => hp (h ▸ huV)
      have hpv : p ≠ v := fun h => hp (h ▸ hvV)
      simp [hpu, hpv, hout p hp]
    obtain ⟨a1, a2, a3⟩ := ValidPairingSteps.spec hsupp hnext hle1 hout1
    have hsum1 : ∑ p ∈ V, u1 p = ∑ p ∈ V, u0 p + 2 * ℓ := by
      dsimp [u1]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', huV, hvV, ↓reduceIte]
      omega
    refine ⟨a1, a2, ?_⟩
    rw [a3, hsum1]
    omega
  | u0, uF, _, @ValidPairingSteps.step_loop _ _ u ℓ _ _ rem hu1 h1 hcap' hu hnext,
      hle, hout => by
    have huV : u ∈ V := hsupp u (by omega)
    let u1 : ℕ → ℕ := fun p => u0 p + (if p = u then 2 * ℓ else 0)
    have hle1 : ∀ p, u1 p ≤ deg p := fun p => by
      dsimp [u1]
      rcases eq_or_ne p u with rfl | hpu
      · simp [hu]
      · simp [hpu, hle p]
    have hout1 : ∀ p ∉ V, u1 p = 0 := fun p hp => by
      dsimp [u1]
      have hpu : p ≠ u := fun h => hp (h ▸ huV)
      simp [hpu, hout p hp]
    obtain ⟨a1, a2, a3⟩ := ValidPairingSteps.spec hsupp hnext hle1 hout1
    have hsum1 : ∑ p ∈ V, u1 p = ∑ p ∈ V, u0 p + 2 * ℓ := by
      dsimp [u1]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', huV, ↓reduceIte]
    refine ⟨a1, a2, ?_⟩
    rw [a3, hsum1]
    omega

/-- Lift a `ValidPairingSteps` witness along a function `φ` that is injective on `S`. -/
noncomputable def liftUsage (S : Finset ℕ) (φ : ℕ → ℕ) (u : ℕ → ℕ) (q : ℕ) : ℕ :=
  if h : ∃ p ∈ S, φ p = q then u h.choose else 0

lemma liftUsage_apply {S : Finset ℕ} {φ : ℕ → ℕ}
    (hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y) (u : ℕ → ℕ) {p : ℕ} (hp : p ∈ S) :
    liftUsage S φ u (φ p) = u p := by
  dsimp [liftUsage]
  have hex : ∃ p' ∈ S, φ p' = φ p := ⟨p, hp, rfl⟩
  rw [dif_pos hex]
  have hch := hex.choose_spec
  rw [hinj hex.choose hch.1 p hp hch.2]

lemma liftUsage_not_mem {S : Finset ℕ} {φ : ℕ → ℕ} (u : ℕ → ℕ) {q : ℕ}
    (hq : ¬ ∃ p ∈ S, φ p = q) : liftUsage S φ u q = 0 := by
  dsimp [liftUsage]
  exact dif_neg hq

lemma ValidPairingSteps.map_inj {S : Finset ℕ} {φ : ℕ → ℕ}
    (hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y)
    {deg₁ deg₂ : ℕ → ℕ} {cap₁ cap₂ : ℕ → ℕ → ℕ}
    (hsupp₁ : ∀ p, 0 < deg₁ p → p ∈ S)
    (hdeg : ∀ p ∈ S, deg₁ p ≤ deg₂ (φ p))
    (hcap : ∀ u ∈ S, ∀ v ∈ S, cap₁ u v ≤ cap₂ (φ u) (φ v))
    {u0 uF : ℕ → ℕ} {t : ℕ}
    (h : ValidPairingSteps deg₁ cap₁ u0 uF t)
    (hu0 : ∀ p, u0 p ≤ deg₁ p) (hu0_out : ∀ p ∉ S, u0 p = 0) :
    ValidPairingSteps deg₂ cap₂ (liftUsage S φ u0) (liftUsage S φ uF) t := by
  induction h with
  | done _ => exact .done _
  | @step_distinct u v ℓ used usedF rem huv hfresh h1 hcap' hu hv _ ih =>
    have huS : u ∈ S := hsupp₁ u (by omega)
    have hvS : v ∈ S := hsupp₁ v (by omega)
    have hφuv : φ u ≠ φ v := fun h => huv (hinj u huS v hvS h)
    have hfresh' : liftUsage S φ used (φ u) = 0 ∨ liftUsage S φ used (φ v) = 0 := by
      simpa [liftUsage_apply hinj used huS, liftUsage_apply hinj used hvS] using hfresh
    have hcap'' : ℓ ≤ cap₂ (φ u) (φ v) := le_trans hcap' (hcap u huS v hvS)
    have hu' : liftUsage S φ used (φ u) + ℓ ≤ deg₂ (φ u) := by
      rw [liftUsage_apply hinj used huS]
      exact le_trans hu (hdeg u huS)
    have hv' : liftUsage S φ used (φ v) + ℓ ≤ deg₂ (φ v) := by
      rw [liftUsage_apply hinj used hvS]
      exact le_trans hv (hdeg v hvS)
    let used1 : ℕ → ℕ := fun p => used p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0)
    have hu1 : ∀ p, used1 p ≤ deg₁ p := fun p => by
      dsimp [used1]
      by_cases hpu : p = u
      · rw [hpu]; simp only [↓reduceIte, huv, Nat.add_zero]; exact hu
      · by_cases hpv : p = v
        · rw [hpv]; simp only [huv.symm, ↓reduceIte, Nat.add_zero]; exact hv
        · simp only [hpu, hpv, ↓reduceIte, Nat.add_zero]; exact hu0 p
    have hu1_out : ∀ p ∉ S, used1 p = 0 := fun p hp => by
      dsimp [used1]
      have hpu : p ≠ u := fun h => hp (h ▸ huS)
      have hpv : p ≠ v := fun h => hp (h ▸ hvS)
      simp [hpu, hpv, hu0_out p hp]
    have hfun : (fun q => liftUsage S φ used q + (if q = φ u then ℓ else 0) + (if q = φ v then ℓ else 0)) =
        liftUsage S φ used1 := by
      funext q
      by_cases hq : ∃ p ∈ S, φ p = q
      · rcases hq with ⟨p, hpS, rfl⟩
        rw [liftUsage_apply hinj used hpS, liftUsage_apply hinj used1 hpS]
        have hpu : φ p = φ u ↔ p = u := ⟨fun h => hinj p hpS u huS h, congrArg φ⟩
        have hpv : φ p = φ v ↔ p = v := ⟨fun h => hinj p hpS v hvS h, congrArg φ⟩
        simp [used1, hpu, hpv]
      · have hqu : q ≠ φ u := fun h => hq ⟨u, huS, h.symm⟩
        have hqv : q ≠ φ v := fun h => hq ⟨v, hvS, h.symm⟩
        simp [liftUsage_not_mem _ hq, hqu, hqv]
    refine .step_distinct hφuv hfresh' h1 hcap'' hu' hv' ?_
    rw [hfun]
    exact ih hu1 hu1_out
  | @step_loop u ℓ used usedF rem hu1 h1 hcap' hu _ ih =>
    have huS : u ∈ S := hsupp₁ u (by omega)
    have hcap'' : ℓ ≤ cap₂ (φ u) (φ u) := le_trans hcap' (hcap u huS u huS)
    have hu' : liftUsage S φ used (φ u) + 2 * ℓ ≤ deg₂ (φ u) := by
      rw [liftUsage_apply hinj used huS]
      exact le_trans hu (hdeg u huS)
    let used1 : ℕ → ℕ := fun p => used p + (if p = u then 2 * ℓ else 0)
    have hu1' : ∀ p, used1 p ≤ deg₁ p := fun p => by
      dsimp [used1]
      split_ifs with hpu
      · subst hpu; exact hu
      · exact hu0 p
    have hu1_out : ∀ p ∉ S, used1 p = 0 := fun p hp => by
      dsimp [used1]
      have hpu : p ≠ u := fun h => hp (h ▸ huS)
      simp [hpu, hu0_out p hp]
    have hfun : (fun q => liftUsage S φ used q + (if q = φ u then 2 * ℓ else 0)) =
        liftUsage S φ used1 := by
      funext q
      by_cases hq : ∃ p ∈ S, φ p = q
      · rcases hq with ⟨p, hpS, rfl⟩
        rw [liftUsage_apply hinj used hpS, liftUsage_apply hinj used1 hpS]
        have hpu : φ p = φ u ↔ p = u := ⟨fun h => hinj p hpS u huS h, congrArg φ⟩
        simp [used1, hpu]
      · have hqu : q ≠ φ u := fun h => hq ⟨u, huS, h.symm⟩
        simp [liftUsage_not_mem _ hq, hqu]
    refine .step_loop (by rw [liftUsage_apply hinj used huS]; exact hu1) h1 hcap'' hu' ?_
    rw [hfun]
    exact ih hu1' hu1_out

/-! ## Section 4: Interval Multiples and `coverable_of_validPairingSteps` -/

/-- Any subset `S ⊆ [1, M]` of multiples of `d ≥ 1` has cardinality `≤ M / d`. -/
lemma card_dvd_Icc_le_div {M d : ℕ} (hd : 1 ≤ d) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Icc 1 M) (hdvd : ∀ z ∈ S, d ∣ z) : S.card ≤ M / d := by
  let f : ℕ → ℕ := fun z => z / d
  have himg : ∀ z ∈ S, f z ∈ Finset.Icc 1 (M / d) := fun z hz => by
    have hz_icc := Finset.mem_Icc.mp (hsub hz)
    have hz_d := hdvd z hz
    rw [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd hz_icc.1 hz_d) hd,
      (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm, Nat.mul_div_cancel' hz_d]; exact hz_icc.2)⟩
  have hinj : ∀ z₁ ∈ S, ∀ z₂ ∈ S, f z₁ = f z₂ → z₁ = z₂ := fun z₁ hz₁ z₂ hz₂ heq => by
    calc
      z₁ = d * f z₁ := (Nat.mul_div_cancel' (hdvd z₁ hz₁)).symm
      _ = d * f z₂ := by rw [heq]
      _ = z₂ := Nat.mul_div_cancel' (hdvd z₂ hz₂)
  calc
    S.card ≤ (Finset.Icc 1 (M / d)).card := Finset.card_le_card_of_injOn f himg hinj
    _ = M / d := by simp [Nat.card_Icc]

private lemma factorization_finset_prod_apply (p : ℕ) :
    ∀ (S : Finset ℕ), (∀ y ∈ S, y ≠ 0) →
      (∏ y ∈ S, y).factorization p = ∑ y ∈ S, y.factorization p := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert a S ha ih =>
    intro hnz
    have ha0 : a ≠ 0 := hnz a (Finset.mem_insert_self a S)
    have hS0 : ∀ y ∈ S, y ≠ 0 := fun y hy => hnz y (Finset.mem_insert_of_mem hy)
    have hPS0 : (∏ y ∈ S, y) ≠ 0 := Finset.prod_ne_zero_iff.mpr hS0
    rw [Finset.prod_insert ha, Nat.factorization_mul ha0 hPS0, Finsupp.add_apply,
      Finset.sum_insert ha, ih hS0]

private lemma coprime_pow_finset_prod {p₀ k : ℕ} (hp₀ : Nat.Prime p₀) (u : ℕ → ℕ) :
    ∀ (S : Finset ℕ), p₀ ∉ S → (∀ q ∈ S, Nat.Prime q) →
      Nat.Coprime (p₀ ^ k) (∏ q ∈ S, q ^ u q) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _; simp
  | @insert q S' hq ih =>
    intro hp₀_not hqS
    have hqp₀ : p₀ ≠ q := fun h => hp₀_not (h ▸ Finset.mem_insert_self q S')
    have hq_prime : Nat.Prime q := hqS q (Finset.mem_insert_self q S')
    have hcop_q : Nat.Coprime (p₀ ^ k) (q ^ u q) :=
      (hp₀.coprime_iff_not_dvd.mpr fun hd =>
        hqp₀ ((Nat.prime_dvd_prime_iff_eq hp₀ hq_prime).mp hd)).pow _ _
    rw [Finset.prod_insert hq]
    exact hcop_q.mul_right (ih (fun h => hp₀_not (Finset.mem_insert_of_mem h))
      fun r hr => hqS r (Finset.mem_insert_of_mem hr))

private lemma prod_prime_pow_dvd_of_factorization {V : Finset ℕ}
    (hV : ∀ p ∈ V, Nat.Prime p) {n : ℕ} (hn : n ≠ 0) {u : ℕ → ℕ}
    (hfac : ∀ p ∈ V, u p ≤ n.factorization p) :
    (∏ p ∈ V, p ^ u p) ∣ n := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert p₀ S hp₀ ih =>
    rw [Finset.prod_insert hp₀]
    have hV_S : ∀ p ∈ S, Nat.Prime p := fun p hp => hV p (Finset.mem_insert_of_mem hp)
    have hp₀_prime : Nat.Prime p₀ := hV p₀ (Finset.mem_insert_self p₀ S)
    have hd₁ : p₀ ^ u p₀ ∣ n :=
      (hp₀_prime.pow_dvd_iff_le_factorization hn).mpr (hfac p₀ (Finset.mem_insert_self p₀ S))
    have hd₂ : (∏ p ∈ S, p ^ u p) ∣ n :=
      ih hV_S fun p hp => hfac p (Finset.mem_insert_of_mem hp)
    exact (coprime_pow_finset_prod hp₀_prime u S hp₀ hV_S).mul_dvd_of_dvd_of_dvd hd₁ hd₂

private lemma step_distinct_first_zero {x M u v ℓ : ℕ} {B : Finset ℕ} {used : ℕ → ℕ}
    (hBsub : B ⊆ PosInterval x M)
    (hu_prime : Nat.Prime u) (hv_prime : Nat.Prime v) (huv : u ≠ v)
    (hvM9 : v ≤ M / 9) (hℓ1 : 1 ≤ ℓ) (hℓcap : ℓ ≤ M / (u * v))
    (hBbound : B.card + ℓ ≤ 5) (hu0 : used u = 0)
    (hfac : ∀ p, used p ≤ (∏ b ∈ B, b).factorization p) :
    ∃ B' ⊆ PosInterval x M, B'.card ≤ B.card + ℓ ∧
      (∀ p, (used p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0)) ≤
        (∏ b ∈ B', b).factorization p) := by
  have hmult_card : ℓ ≤ ((PosInterval x M).filter (fun y => u * v ∣ y)).card :=
    le_trans hℓcap (card_multiples_ge x M (u * v) (Nat.mul_pos hu_prime.pos hv_prime.pos))
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hmult_card
  have hSI : S ⊆ PosInterval x M := fun z hz => (Finset.mem_filter.mp (hSsub hz)).1
  have hSdvd : ∀ z ∈ S, u * v ∣ z := fun z hz => (Finset.mem_filter.mp (hSsub hz)).2
  let B₁ := B ∪ S
  have hB₁sub : B₁ ⊆ PosInterval x M := Finset.union_subset hBsub hSI
  let k := (S ∩ B).card
  have hk_add : (S \ B).card + k = ℓ := by rw [Finset.card_sdiff_add_card_inter, hScard]
  have hk_le : k ≤ ℓ := by omega
  have hB₁_eq : B₁ = B ∪ (S \ B) := (Finset.union_sdiff_self_eq_union).symm
  have hdisj : Disjoint B (S \ B) := disjoint_sdiff_self_right
  have hB₁card : B₁.card = B.card + (S \ B).card := by
    rw [hB₁_eq, Finset.card_union_of_disjoint hdisj]
  have hP₁_ne : (∏ b ∈ B₁, b) ≠ 0 := posInterval_prod_ne_zero hB₁sub
  have hPB_ne : (∏ b ∈ B, b) ≠ 0 := posInterval_prod_ne_zero hBsub
  have hPS_ne : (∏ b ∈ S, b) ≠ 0 := posInterval_prod_ne_zero hSI
  have hPS_diff_ne : (∏ b ∈ S \ B, b) ≠ 0 :=
    posInterval_prod_ne_zero fun z hz => hSI (Finset.sdiff_subset hz)
  have hP_B_dvd : (∏ b ∈ B, b) ∣ ∏ b ∈ B₁, b :=
    Finset.prod_dvd_prod_of_subset B B₁ id Finset.subset_union_left
  have hP_S_dvd : (∏ b ∈ S, b) ∣ ∏ b ∈ B₁, b :=
    Finset.prod_dvd_prod_of_subset S B₁ id Finset.subset_union_right
  have hfac_S_u : ℓ ≤ (∏ y ∈ S, y).factorization u := by
    rw [factorization_finset_prod_apply u S fun y hy => by have := posInterval_pos (hSI hy); omega]
    calc
      ℓ = ∑ _y ∈ S, 1 := by simp [hScard]
      _ ≤ ∑ y ∈ S, y.factorization u := by
        apply Finset.sum_le_sum
        intro y hy
        have hy_ne : y ≠ 0 := by have := posInterval_pos (hSI hy); omega
        exact (hu_prime.pow_dvd_iff_le_factorization hy_ne).mp
          (by simpa using dvd_trans (dvd_mul_right u v) (hSdvd y hy))
  have hfac_B₁_u : ℓ ≤ (∏ b ∈ B₁, b).factorization u :=
    le_trans hfac_S_u ((Nat.factorization_le_iff_dvd hPS_ne hP₁_ne).mpr hP_S_dvd u)
  have hfac_B₁_v : used v + (S \ B).card ≤ (∏ b ∈ B₁, b).factorization v := by
    have hP₁_mul : (∏ b ∈ B₁, b) = (∏ b ∈ B, b) * ∏ y ∈ S \ B, y := by
      rw [hB₁_eq, Finset.prod_union hdisj]
    rw [hP₁_mul, Nat.factorization_mul hPB_ne hPS_diff_ne, Finsupp.add_apply]
    have hsum_v : (S \ B).card ≤ (∏ y ∈ S \ B, y).factorization v := by
      rw [factorization_finset_prod_apply v (S \ B) fun y hy => by
        have := posInterval_pos (hSI (Finset.sdiff_subset hy)); omega]
      calc
        (S \ B).card = ∑ _y ∈ S \ B, 1 := by simp
        _ ≤ ∑ y ∈ S \ B, y.factorization v := by
          apply Finset.sum_le_sum
          intro y hy
          have hy_ne : y ≠ 0 := by have := posInterval_pos (hSI (Finset.sdiff_subset hy)); omega
          exact (hv_prime.pow_dvd_iff_le_factorization hy_ne).mp
            (by simpa using dvd_trans (dvd_mul_left v u) (hSdvd y (Finset.sdiff_subset hy)))
    exact Nat.add_le_add (hfac v) hsum_v
  have hcap_rep : ∀ r, (hr : r < (List.replicate k v).length) →
      (List.replicate k v)[r] ≤ M / (B₁.card + 1 + r) := fun r hr => by
    have hrk : r < k := by simpa using hr
    have hle9 : B₁.card + 1 + r ≤ 9 := by omega
    rw [List.getElem_replicate]
    exact le_trans hvM9 (Nat.div_le_div_left hle9 (by omega))
  obtain ⟨B₂, hB₂sub, hB₂card, hB₂dvd⟩ :=
    coverable_mul_list (List.replicate k v) hB₁sub (dvd_refl _)
      (fun f hf => by
        rw [List.mem_replicate] at hf
        rw [hf.2]; exact hv_prime.one_lt.le)
      hcap_rep
  refine ⟨B₂, hB₂sub, ?_, ?_⟩
  · simp only [List.length_replicate] at hB₂card
    omega
  · have hP₂_ne : (∏ b ∈ B₂, b) ≠ 0 := posInterval_prod_ne_zero hB₂sub
    have hvk_ne : v ^ k ≠ 0 := pow_ne_zero k hv_prime.ne_zero
    have hP₁vk_ne : (∏ b ∈ B₁, b) * v ^ k ≠ 0 := mul_ne_zero hP₁_ne hvk_ne
    have hB₂dvd' : (∏ b ∈ B₁, b) * v ^ k ∣ ∏ b ∈ B₂, b := by
      simpa [List.prod_replicate] using hB₂dvd
    have hfac_mul := (Nat.factorization_le_iff_dvd hP₁vk_ne hP₂_ne).mpr hB₂dvd'
    have hP₁_dvd_P₂ : (∏ b ∈ B₁, b) ∣ ∏ b ∈ B₂, b := dvd_trans (dvd_mul_right _ _) hB₂dvd'
    intro p
    by_cases hpu : p = u
    · rw [hpu]
      simp only [↓reduceIte, hu0, Nat.zero_add, huv, Nat.add_zero]
      exact le_trans hfac_B₁_u ((Nat.factorization_le_iff_dvd hP₁_ne hP₂_ne).mpr hP₁_dvd_P₂ u)
    · by_cases hpv : p = v
      · rw [hpv]
        simp only [huv.symm, ↓reduceIte, Nat.add_zero]
        have hv_pow : (v ^ k).factorization v = k := by
          rw [hv_prime.factorization_pow, Finsupp.single_eq_same]
        have hfac_v := hfac_mul v
        rw [Nat.factorization_mul hP₁_ne hvk_ne, Finsupp.add_apply, hv_pow] at hfac_v
        omega
      · simp only [hpu, hpv, ↓reduceIte, Nat.add_zero]
        exact le_trans (hfac p) ((Nat.factorization_le_iff_dvd hPB_ne hP₂_ne).mpr
          (dvd_trans hP_B_dvd hP₁_dvd_P₂) p)

private lemma coverable_of_validPairingSteps_aux {x M : ℕ} {V : Finset ℕ}
    (hV_prime : ∀ p ∈ V, Nat.Prime p) (hV_M9 : ∀ p ∈ V, p ≤ M / 9)
    {deg : ℕ → ℕ} (hdeg_supp : ∀ p, 0 < deg p → p ∈ V)
    {cap : ℕ → ℕ → ℕ} (hcap : ∀ u v, 1 ≤ cap u v → cap u v ≤ M / (u * v)) :
    ∀ {used usedF : ℕ → ℕ} {rem : ℕ},
      ValidPairingSteps deg cap used usedF rem →
      ∀ (B : Finset ℕ) (steps : ℕ),
        B ⊆ PosInterval x M → B.card ≤ steps → steps + rem ≤ 5 →
        (∀ p, used p ≤ deg p) →
        (∀ p ∉ V, used p = 0) →
        (∀ p, used p ≤ (∏ b ∈ B, b).factorization p) →
        ∃ B' ⊆ PosInterval x M, B'.card ≤ steps + rem ∧
          (∀ p, usedF p ≤ (∏ b ∈ B', b).factorization p)
  | _, _, _, .done _, B, steps, hBsub, hBcard, _, _, _, hfac =>
    ⟨B, hBsub, by omega, hfac⟩
  | used, usedF, _, @ValidPairingSteps.step_distinct _ _ u v ℓ _ _ rem huv hfresh h1 hcap' hu hv hnext,
      B, steps, hBsub, hBcard, hbound, hle, hout, hfac => by
    have huV : u ∈ V := hdeg_supp u (by omega)
    have hvV : v ∈ V := hdeg_supp v (by omega)
    have hpu : Nat.Prime u := hV_prime u huV
    have hpv : Nat.Prime v := hV_prime v hvV
    have hℓ_le : ℓ ≤ M / (u * v) := le_trans hcap' (hcap u v (by omega))
    let used1 : ℕ → ℕ := fun p => used p + (if p = u then ℓ else 0) + (if p = v then ℓ else 0)
    have hstepB : ∃ B₁ ⊆ PosInterval x M, B₁.card ≤ steps + ℓ ∧
        (∀ p, used1 p ≤ (∏ b ∈ B₁, b).factorization p) := by
      rcases hfresh with hu0 | hv0
      · obtain ⟨B₁, hB₁sub, hB₁card, hfac₁⟩ :=
          step_distinct_first_zero hBsub hpu hpv huv (hV_M9 v hvV) h1 hℓ_le (by omega) hu0 hfac
        exact ⟨B₁, hB₁sub, by omega, hfac₁⟩
      · have hℓ_le' : ℓ ≤ M / (v * u) := by rw [Nat.mul_comm]; exact hℓ_le
        obtain ⟨B₁, hB₁sub, hB₁card, hfac₁⟩ :=
          step_distinct_first_zero hBsub hpv hpu huv.symm (hV_M9 u huV) h1 hℓ_le' (by omega) hv0 hfac
        refine ⟨B₁, hB₁sub, by omega, fun p => ?_⟩
        have hp := hfac₁ p
        dsimp [used1]
        omega
    obtain ⟨B₁, hB₁sub, hB₁card, hfac₁⟩ := hstepB
    have hle1 : ∀ p, used1 p ≤ deg p := fun p => by
      dsimp [used1]
      by_cases hpu' : p = u
      · rw [hpu']; simp only [↓reduceIte, huv, Nat.add_zero]; exact hu
      · by_cases hpv' : p = v
        · rw [hpv']; simp only [huv.symm, ↓reduceIte, Nat.add_zero]; exact hv
        · simp only [hpu', hpv', ↓reduceIte, Nat.add_zero]; exact hle p
    have hout1 : ∀ p ∉ V, used1 p = 0 := fun p hp => by
      dsimp [used1]
      have hpu' : p ≠ u := fun h => hp (h ▸ huV)
      have hpv' : p ≠ v := fun h => hp (h ▸ hvV)
      simp [hpu', hpv', hout p hp]
    obtain ⟨B', hB'sub, hB'card, hfac'⟩ :=
      coverable_of_validPairingSteps_aux hV_prime hV_M9 hdeg_supp hcap hnext B₁ (steps + ℓ)
        hB₁sub hB₁card (by omega) hle1 hout1 hfac₁
    exact ⟨B', hB'sub, by omega, hfac'⟩
  | used, usedF, _, @ValidPairingSteps.step_loop _ _ u ℓ _ _ rem hu1 h1 hcap' hu hnext,
      B, steps, hBsub, hBcard, hbound, hle, hout, hfac => by
    have huV : u ∈ V := hdeg_supp u (by omega)
    have hpu : Nat.Prime u := hV_prime u huV
    have huM9 : u ≤ M / 9 := hV_M9 u huV
    have hℓ_le : ℓ ≤ M / (u * u) := le_trans hcap' (hcap u u (by omega))
    have hmult_card : ℓ ≤ ((PosInterval x M).filter (fun y => u * u ∣ y)).card :=
      le_trans hℓ_le (card_multiples_ge x M (u * u) (Nat.mul_pos hpu.pos hpu.pos))
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hmult_card
    have hSI : S ⊆ PosInterval x M := fun z hz => (Finset.mem_filter.mp (hSsub hz)).1
    have hSdvd : ∀ z ∈ S, u * u ∣ z := fun z hz => (Finset.mem_filter.mp (hSsub hz)).2
    let B₁ := B ∪ S
    have hB₁sub : B₁ ⊆ PosInterval x M := Finset.union_subset hBsub hSI
    let k := (S ∩ B).card
    have hk_add : (S \ B).card + k = ℓ := by rw [Finset.card_sdiff_add_card_inter, hScard]
    have hB₁_eq : B₁ = B ∪ (S \ B) := (Finset.union_sdiff_self_eq_union).symm
    have hdisj : Disjoint B (S \ B) := disjoint_sdiff_self_right
    have hB₁card : B₁.card = B.card + (S \ B).card := by
      rw [hB₁_eq, Finset.card_union_of_disjoint hdisj]
    have hP₁_ne : (∏ b ∈ B₁, b) ≠ 0 := posInterval_prod_ne_zero hB₁sub
    have hPB_ne : (∏ b ∈ B, b) ≠ 0 := posInterval_prod_ne_zero hBsub
    have hPS_ne : (∏ b ∈ S, b) ≠ 0 := posInterval_prod_ne_zero hSI
    have hPS_diff_ne : (∏ b ∈ S \ B, b) ≠ 0 :=
      posInterval_prod_ne_zero fun z hz => hSI (Finset.sdiff_subset hz)
    have hP_B_dvd : (∏ b ∈ B, b) ∣ ∏ b ∈ B₁, b :=
      Finset.prod_dvd_prod_of_subset B B₁ id Finset.subset_union_left
    have hP_S_dvd : (∏ b ∈ S, b) ∣ ∏ b ∈ B₁, b :=
      Finset.prod_dvd_prod_of_subset S B₁ id Finset.subset_union_right
    have hfac_S_u : 2 * ℓ ≤ (∏ y ∈ S, y).factorization u := by
      rw [factorization_finset_prod_apply u S fun y hy => by have := posInterval_pos (hSI hy); omega]
      calc
        2 * ℓ = ∑ _y ∈ S, 2 := by simp [hScard]; ring
        _ ≤ ∑ y ∈ S, y.factorization u := by
          apply Finset.sum_le_sum
          intro y hy
          have hy_ne : y ≠ 0 := by have := posInterval_pos (hSI hy); omega
          exact (hpu.pow_dvd_iff_le_factorization hy_ne).mp
            (by simpa [sq, Nat.pow_two] using hSdvd y hy)
    have hfac_B₁_u : 2 * ℓ ≤ (∏ b ∈ B₁, b).factorization u :=
      le_trans hfac_S_u ((Nat.factorization_le_iff_dvd hPS_ne hP₁_ne).mpr hP_S_dvd u)
    let used1 : ℕ → ℕ := fun p => used p + (if p = u then 2 * ℓ else 0)
    have hstepB : ∃ B₂ ⊆ PosInterval x M, B₂.card ≤ steps + ℓ ∧
        (∀ p, used1 p ≤ (∏ b ∈ B₂, b).factorization p) := by
      by_cases hu0 : used u = 0
      · refine ⟨B₁, hB₁sub, by omega, fun p => ?_⟩
        dsimp [used1]
        by_cases hpu' : p = u
        · rw [hpu']; simpa [hu0] using hfac_B₁_u
        · simp only [hpu', ↓reduceIte, Nat.add_zero]
          exact le_trans (hfac p) ((Nat.factorization_le_iff_dvd hPB_ne hP₁_ne).mpr hP_B_dvd p)
      · have hu_eq1 : used u = 1 := by omega
        have hu_B : 1 ≤ (∏ b ∈ B, b).factorization u := by
          have := hfac u; omega
        by_cases hk0 : k = 0
        · have hdisj_BS : Disjoint B S := by
            rw [Finset.disjoint_iff_inter_eq_empty, Finset.inter_comm]
            exact Finset.card_eq_zero.mp hk0
          have hP₁_mul : (∏ b ∈ B₁, b) = (∏ b ∈ B, b) * ∏ y ∈ S, y :=
            Finset.prod_union hdisj_BS
          refine ⟨B₁, hB₁sub, by omega, fun p => ?_⟩
          dsimp [used1]
          by_cases hpu' : p = u
          · rw [hpu', hP₁_mul, Nat.factorization_mul hPB_ne hPS_ne, Finsupp.add_apply]
            simp only [↓reduceIte, hu_eq1]
            omega
          · simp only [hpu', ↓reduceIte, Nat.add_zero]
            exact le_trans (hfac p) ((Nat.factorization_le_iff_dvd hPB_ne hP₁_ne).mpr hP_B_dvd p)
        · have hB₁_lt : B₁.card < 9 := by omega
          have h9_div : 9 ≤ M / u := by
            have h9u : 9 * u ≤ M := by
              calc
                9 * u ≤ 9 * (M / 9) := Nat.mul_le_mul_left 9 huM9
                _ ≤ M := Nat.mul_div_le M 9
            exact (Nat.le_div_iff_mul_le hpu.pos).mpr h9u
          obtain ⟨w, hwI, hwB₁, hwu⟩ :=
            exists_fresh_multiple (x := x) (M := M) (B := B₁) hpu.pos (by omega : B₁.card < M / u)
          let B₂ := insert w B₁
          have hB₂sub : B₂ ⊆ PosInterval x M := Finset.insert_subset_iff.mpr ⟨hwI, hB₁sub⟩
          have hB₂card : B₂.card ≤ steps + ℓ := by
            dsimp [B₂]
            rw [Finset.card_insert_of_notMem hwB₁]
            omega
          have hw_ne : w ≠ 0 := by have := posInterval_pos hwI; omega
          have hw_fac : 1 ≤ w.factorization u :=
            (hpu.pow_dvd_iff_le_factorization hw_ne).mp (by simpa using hwu)
          have hP₂_mul : (∏ b ∈ B₂, b) = w * ∏ b ∈ B₁, b := Finset.prod_insert hwB₁
          have hP₁_dvd_P₂ : (∏ b ∈ B₁, b) ∣ ∏ b ∈ B₂, b := ⟨w, by rw [hP₂_mul, Nat.mul_comm]⟩
          have hP₂_ne : (∏ b ∈ B₂, b) ≠ 0 := posInterval_prod_ne_zero hB₂sub
          refine ⟨B₂, hB₂sub, hB₂card, fun p => ?_⟩
          dsimp [used1]
          by_cases hpu' : p = u
          · rw [hpu', hP₂_mul, Nat.factorization_mul hw_ne hP₁_ne, Finsupp.add_apply]
            simp only [↓reduceIte, hu_eq1]
            omega
          · simp only [hpu', ↓reduceIte, Nat.add_zero]
            exact le_trans (hfac p) ((Nat.factorization_le_iff_dvd hPB_ne hP₂_ne).mpr
              (dvd_trans hP_B_dvd hP₁_dvd_P₂) p)
    obtain ⟨B₂, hB₂sub, hB₂card, hfac₂⟩ := hstepB
    have hle1 : ∀ p, used1 p ≤ deg p := fun p => by
      dsimp [used1]
      split_ifs with hpu'
      · subst hpu'; exact hu
      · exact hle p
    have hout1 : ∀ p ∉ V, used1 p = 0 := fun p hp => by
      dsimp [used1]
      have hpu' : p ≠ u := fun h => hp (h ▸ huV)
      simp [hpu', hout p hp]
    obtain ⟨B', hB'sub, hB'card, hfac'⟩ :=
      coverable_of_validPairingSteps_aux hV_prime hV_M9 hdeg_supp hcap hnext B₂ (steps + ℓ)
        hB₂sub hB₂card (by omega) hle1 hout1 hfac₂
    exact ⟨B', hB'sub, by omega, hfac'⟩

/-- Soundness theorem converting `t ≤ 5` valid pairing steps into a partial covering set
`B ⊆ PosInterval x M` of cardinality `≤ t` dividing `∏ p ∈ V, p^{usedF p}`. -/
theorem coverable_of_validPairingSteps {x M : ℕ} {V : Finset ℕ}
    (hV_prime : ∀ p ∈ V, Nat.Prime p) (hV_M9 : ∀ p ∈ V, p ≤ M / 9)
    {deg : ℕ → ℕ} (hdeg_supp : ∀ p, 0 < deg p → p ∈ V)
    {cap : ℕ → ℕ → ℕ} (hcap : ∀ u v, 1 ≤ cap u v → cap u v ≤ M / (u * v))
    {usedF : ℕ → ℕ} {t : ℕ} (ht : t ≤ 5)
    (hsteps : ValidPairingSteps deg cap (fun _ => 0) usedF t) :
    ∃ B ⊆ PosInterval x M, B.card ≤ t ∧
      (∀ p, usedF p ≤ deg p) ∧ (∀ p ∉ V, usedF p = 0) ∧
      (∑ p ∈ V, usedF p = 2 * t) ∧
      (∏ p ∈ V, p ^ usedF p) ∣ ∏ b ∈ B, b := by
  obtain ⟨hleF, houtF, hsumF⟩ :=
    ValidPairingSteps.spec hdeg_supp hsteps (fun _ => Nat.zero_le _) (fun _ _ => rfl)
  obtain ⟨B, hBsub, hBcard, hfacB⟩ :=
    coverable_of_validPairingSteps_aux hV_prime hV_M9 hdeg_supp hcap hsteps ∅ 0
      (Finset.empty_subset _) (by simp) (by simpa using ht)
      (fun _ => Nat.zero_le _) (fun _ _ => rfl) (fun _ => Nat.zero_le _)
  have hPB_ne : (∏ b ∈ B, b) ≠ 0 := posInterval_prod_ne_zero hBsub
  refine ⟨B, hBsub, by simpa using hBcard, hleF, houtF, by simpa using hsumF, ?_⟩
  exact prod_prime_pow_dvd_of_factorization hV_prime hPB_ne fun p _ => hfacB p

/-! ## Section 5: Spanning-Tree Pairing and Connected-Component Decomposition -/

private lemma cut_edge_of_reflTransGen {edges : List (ℕ × ℕ)} {visited : Finset ℕ} {r w : ℕ}
    (hr : r ∈ visited) (hw : w ∉ visited)
    (hpath : Relation.ReflTransGen (Adj edges) r w) :
    ∃ a b, a ∈ visited ∧ b ∉ visited ∧ Adj edges a b := by
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hw hr)
  | @head a c hac _ ih =>
    by_cases hc : c ∈ visited
    · exact ih hc
    · exact ⟨a, c, hr, hc, hac⟩

private lemma spanning_tree_pairing_aux (edges : List (ℕ × ℕ)) (V : Finset ℕ) (cap : ℕ → ℕ → ℕ)
    (hV_edges : ∀ e ∈ edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hconn : IsConnectedOn V edges)
    (hcap : ∀ u v, Adj edges u v → 1 ≤ cap u v) :
    ∀ (rem : ℕ) (usedEdges remEdges : List (ℕ × ℕ)) (visited : Finset ℕ),
      (usedEdges ++ remEdges).Perm edges →
      visited ⊆ V → visited.Nonempty →
      visited.card + rem ≤ V.card →
      (∀ e ∈ usedEdges, e.1 ∈ visited ∧ e.2 ∈ visited) →
      ∃ usedF, ValidPairingSteps (edgeDeg edges) cap (edgeDeg usedEdges) usedF rem
  | 0, usedEdges, _, _, _, _, _, _, _ => ⟨edgeDeg usedEdges, .done _⟩
  | rem + 1, usedEdges, remEdges, visited, hperm, hvis_sub, hvis_ne, hbound, hvis_edges => by
    have hlt : visited.card < V.card := by omega
    have hdiff_ne : (V \ visited).Nonempty := by
      rw [← Finset.card_pos]
      have hcard_eq : (V \ visited).card + visited.card = V.card := by
        have h := Finset.card_sdiff_add_card_inter V visited
        rwa [Finset.inter_eq_right.mpr hvis_sub] at h
      omega
    rcases hvis_ne with ⟨r, hr⟩
    rcases hdiff_ne with ⟨w, hw⟩
    rw [Finset.mem_sdiff] at hw
    obtain ⟨a, b, ha_vis, hb_nvis, hadj⟩ :=
      cut_edge_of_reflTransGen hr hw.2 (hconn r (hvis_sub hr) w hw.1)
    have hadj_saved : Adj edges a b := hadj
    rcases hadj with ⟨e, he_edges, he_dir⟩
    have hbV : b ∈ V := by
      have heV := hV_edges e he_edges
      rcases he_dir with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact heV.2
      · exact heV.1
    have he_nused : e ∉ usedEdges := by
      intro he_u
      have hmem := hvis_edges e he_u
      rcases he_dir with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact hb_nvis hmem.2
      · exact hb_nvis hmem.1
    have he_rem : e ∈ remEdges := by
      have hmem := hperm.symm.subset he_edges
      rw [List.mem_append] at hmem
      exact hmem.resolve_left he_nused
    have hab : a ≠ b := fun h => hb_nvis (h ▸ ha_vis)
    have hb_zero : edgeDeg usedEdges b = 0 := by
      apply edgeDeg_eq_zero_of_not_mem
      intro e' he'
      have hmem := hvis_edges e' he'
      exact ⟨fun h => hb_nvis (h ▸ hmem.1), fun h => hb_nvis (h ▸ hmem.2)⟩
    let usedEdges' := e :: usedEdges
    let remEdges' := remEdges.erase e
    have hperm' : (usedEdges' ++ remEdges').Perm edges := by
      have h1 : (usedEdges ++ remEdges).Perm (usedEdges ++ (e :: remEdges')) :=
        List.Perm.append_left usedEdges (List.perm_cons_erase he_rem)
      have h2 : (usedEdges ++ (e :: remEdges')).Perm (e :: usedEdges ++ remEdges') :=
        (List.perm_middle (l₁ := usedEdges) (a := e) (l₂ := remEdges'))
      exact h2.symm.trans (h1.symm.trans hperm)
    have hdeg_step : edgeDeg usedEdges' =
        (fun p => edgeDeg usedEdges p + (if p = a then 1 else 0) + (if p = b then 1 else 0)) := by
      funext p
      dsimp [usedEdges']
      rw [edgeDeg_cons]
      rcases he_dir with ⟨he1, he2⟩ | ⟨he1, he2⟩
      · rw [he1, he2]
        by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb, eq_comm] <;> omega
      · rw [he1, he2]
        by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb, eq_comm] <;> omega
    have hle_total : ∀ p, edgeDeg usedEdges' p ≤ edgeDeg edges p := fun p => by
      rw [← edgeDeg_perm hperm' p, edgeDeg_append]
      omega
    have ha_le : edgeDeg usedEdges a + 1 ≤ edgeDeg edges a := by
      have := hle_total a
      rw [hdeg_step] at this
      simpa [hab] using this
    have hb_le : edgeDeg usedEdges b + 1 ≤ edgeDeg edges b := by
      have := hle_total b
      rw [hdeg_step] at this
      simpa [hab.symm] using this
    let visited' := insert b visited
    have hvis'_sub : visited' ⊆ V := Finset.insert_subset_iff.mpr ⟨hbV, hvis_sub⟩
    have hvis'_card : visited'.card = visited.card + 1 := Finset.card_insert_of_notMem hb_nvis
    have hvis'_edges : ∀ e' ∈ usedEdges', e'.1 ∈ visited' ∧ e'.2 ∈ visited' := by
      intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · rcases he_dir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨Finset.mem_insert_of_mem ha_vis, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem ha_vis⟩
      · have hm := hvis_edges e' he'
        exact ⟨Finset.mem_insert_of_mem hm.1, Finset.mem_insert_of_mem hm.2⟩
    obtain ⟨usedF, hnext⟩ := spanning_tree_pairing_aux edges V cap hV_edges hconn hcap
      rem usedEdges' remEdges' visited' hperm' hvis'_sub ⟨b, Finset.mem_insert_self _ _⟩
      (by omega) hvis'_edges
    refine ⟨usedF, ?_⟩
    rw [show rem + 1 = 1 + rem by omega]
    refine .step_distinct hab (Or.inr hb_zero) le_rfl (hcap a b hadj_saved) ha_le hb_le ?_
    rw [← hdeg_step]
    exact hnext

/-- Any connected multigraph on `V` with `t < V.card` admits `t` spanning-tree pairings. -/
theorem spanning_tree_pairing {edges : List (ℕ × ℕ)} {V : Finset ℕ} {cap : ℕ → ℕ → ℕ} {t : ℕ}
    (hV_edges : ∀ e ∈ edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hconn : IsConnectedOn V edges) (ht : t < V.card)
    (hcap : ∀ u v, Adj edges u v → 1 ≤ cap u v) :
    ∃ usedF, ValidPairingSteps (edgeDeg edges) cap (fun _ => 0) usedF t := by
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  rcases hVne with ⟨r, hr⟩
  have h0 : edgeDeg [] = fun _ => 0 := funext edgeDeg_nil
  have hres := spanning_tree_pairing_aux edges V cap hV_edges hconn hcap t [] edges {r}
    (by simp) (Finset.singleton_subset_iff.mpr hr) (Finset.singleton_nonempty r)
    (by simp; omega) (fun _ h => by simp at h)
  rwa [h0] at hres

private lemma nthOr0_mem_of_lt : ∀ (s : List ℕ) (i : ℕ), i < s.length → nthOr0 i s ∈ s
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [nthOr0]
  | _ :: xs, i + 1, hi => List.mem_cons_of_mem _ (nthOr0_mem_of_lt xs i (by simp at hi; omega))

private lemma idxOf_nodup_nthOr0 :
    ∀ (L : List ℕ), L.Nodup → ∀ i, i < L.length → L.idxOf (nthOr0 i L) = i
  | [], _, _, hi => by simp at hi
  | x :: xs, hnodup, 0, _ => by simp [nthOr0]
  | x :: xs, hnodup, i + 1, hi => by
    rw [List.nodup_cons] at hnodup
    have hlt : i < xs.length := by simp at hi; omega
    have hmem : nthOr0 i xs ∈ xs := nthOr0_mem_of_lt xs i hlt
    have hne : x ≠ nthOr0 i xs := fun h => hnodup.1 (h ▸ hmem)
    simp only [nthOr0]
    rw [List.idxOf_cons_ne _ hne, idxOf_nodup_nthOr0 xs hnodup.2 i hlt]

private lemma nthOr0_idxOf_eq :
    ∀ (L : List ℕ) (x : ℕ), x ∈ L → nthOr0 (L.idxOf x) L = x
  | [], _, hx => by simp at hx
  | y :: ys, x, hx => by
    by_cases hy : y = x
    · subst hy; simp [nthOr0]
    · have hx' : x ∈ ys := (List.mem_cons.mp hx).resolve_left (Ne.symm hy)
      simp only [List.idxOf_cons_ne _ hy, nthOr0]
      exact nthOr0_idxOf_eq ys x hx'

private lemma edgeDeg_map_norm_idxOf {L : List ℕ} (hnodup : L.Nodup) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 ∈ L ∧ e.2 ∈ L) →
      ∀ i, i < L.length →
        edgeDeg (es.map fun e =>
          (min (L.idxOf e.1) (L.idxOf e.2), max (L.idxOf e.1) (L.idxOf e.2))) i =
        edgeDeg es (nthOr0 i L)
  | [], _, _, _ => rfl
  | e :: rest, hes, i, hi => by
    have he := hes e (by simp)
    have ih := edgeDeg_map_norm_idxOf hnodup rest (fun e' he' => hes e' (by simp [he'])) i hi
    simp only [List.map_cons, edgeDeg_cons]
    rw [ih]
    congr 1
    have he1_eq : L.idxOf e.1 = i ↔ e.1 = nthOr0 i L := by
      constructor
      · intro h
        have hget := nthOr0_idxOf_eq L e.1 he.1
        rw [← hget, h]
      · intro h; rw [h, idxOf_nodup_nthOr0 L hnodup i hi]
    have he2_eq : L.idxOf e.2 = i ↔ e.2 = nthOr0 i L := by
      constructor
      · intro h
        have hget := nthOr0_idxOf_eq L e.2 he.2
        rw [← hget, h]
      · intro h; rw [h, idxOf_nodup_nthOr0 L hnodup i hi]
    rcases le_total (L.idxOf e.1) (L.idxOf e.2) with hle | hle <;>
      simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle, he1_eq, he2_eq] <;>
      omega

private lemma edgeMult_map_norm_idxOf {L : List ℕ} (hnodup : L.Nodup) :
    ∀ (es : List (ℕ × ℕ)), (∀ e ∈ es, e.1 ∈ L ∧ e.2 ∈ L) →
      ∀ i j, i < L.length → j < L.length →
        edgeMult (es.map fun e =>
          (min (L.idxOf e.1) (L.idxOf e.2), max (L.idxOf e.1) (L.idxOf e.2))) i j =
        edgeMult es (nthOr0 i L) (nthOr0 j L)
  | [], _, _, _, _, _ => rfl
  | e :: rest, hes, i, j, hi, hj => by
    have he := hes e (by simp)
    have ih := edgeMult_map_norm_idxOf hnodup rest (fun e' he' => hes e' (by simp [he'])) i j hi hj
    have hidx_eq : ∀ z, z ∈ L → ∀ k, k < L.length → (L.idxOf z = k ↔ z = nthOr0 k L) := by
      intro z hz k hk
      constructor
      · intro h
        have hget := nthOr0_idxOf_eq L z hz
        rw [← hget, h]
      · intro h; rw [h, idxOf_nodup_nthOr0 L hnodup k hk]
    have hcond :
        ((min (L.idxOf e.1) (L.idxOf e.2) = i ∧ max (L.idxOf e.1) (L.idxOf e.2) = j) ∨
         (min (L.idxOf e.1) (L.idxOf e.2) = j ∧ max (L.idxOf e.1) (L.idxOf e.2) = i)) ↔
        ((e.1 = nthOr0 i L ∧ e.2 = nthOr0 j L) ∨ (e.1 = nthOr0 j L ∧ e.2 = nthOr0 i L)) := by
      rw [← hidx_eq e.1 he.1 i hi, ← hidx_eq e.2 he.2 j hj,
        ← hidx_eq e.1 he.1 j hj, ← hidx_eq e.2 he.2 i hi]
      rcases le_total (L.idxOf e.1) (L.idxOf e.2) with hle | hle <;>
        simp [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle] <;> tauto
    dsimp [edgeMult]
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases h1 : ((e.1 = nthOr0 i L ∧ e.2 = nthOr0 j L) ∨ (e.1 = nthOr0 j L ∧ e.2 = nthOr0 i L))
    · have h2 := hcond.mpr h1
      simp only [decide_eq_true h1, decide_eq_true h2, ↓reduceIte, List.length_cons]
      exact congrArg (· + 1) ih
    · have h2 : ¬ ((min (L.idxOf e.1) (L.idxOf e.2) = i ∧ max (L.idxOf e.1) (L.idxOf e.2) = j) ∨
          (min (L.idxOf e.1) (L.idxOf e.2) = j ∧ max (L.idxOf e.1) (L.idxOf e.2) = i)) :=
        fun h => h1 (hcond.mp h)
      simp only [decide_eq_false h1, decide_eq_false h2, ↓reduceIte]
      exact ih

private lemma edgeMult_perm {e₁ e₂ : List (ℕ × ℕ)} (h : e₁.Perm e₂) (u v : ℕ) :
    edgeMult e₁ u v = edgeMult e₂ u v :=
  ((h.filter _).length_eq)

private lemma edgeMult_append (e₁ e₂ : List (ℕ × ℕ)) (u v : ℕ) :
    edgeMult (e₁ ++ e₂) u v = edgeMult e₁ u v + edgeMult e₂ u v := by
  simp [edgeMult, List.filter_append, List.length_append]

private lemma reflTransGen_adj_symm {edges : List (ℕ × ℕ)} {u w : ℕ}
    (h : Relation.ReflTransGen (Adj edges) u w) :
    Relation.ReflTransGen (Adj edges) w u := by
  induction h with
  | refl => exact .refl
  | tail _ hac ih => exact Relation.ReflTransGen.trans (.single (adj_symm hac)) ih

private lemma nthOr0_append_left :
    ∀ (a b : List ℕ) (i : ℕ), i < a.length → nthOr0 i (a ++ b) = nthOr0 i a
  | [], _, _, hi => by simp at hi
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, b, i + 1, hi => by
    simp only [List.cons_append, nthOr0]
    exact nthOr0_append_left xs b i (by simp at hi; omega)

private lemma filter_perm_partition {α : Type*} (p q : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, q x = !p x) →
      (l.filter p ++ l.filter q).Perm l
  | [], _ => by simp
  | x :: xs, hpq => by
    have ih := filter_perm_partition p q xs fun y hy => hpq y (by simp [hy])
    have hx := hpq x (by simp)
    rw [List.filter_cons, List.filter_cons]
    cases hp : p x
    · have hq : q x = true := by simp [hx, hp]
      simp only [hq, ↓reduceIte, Bool.false_eq_true]
      have h1 := List.perm_middle (l₁ := xs.filter p) (a := x) (l₂ := xs.filter q)
      exact h1.trans (List.Perm.cons x ih)
    · have hq : q x = false := by simp [hx, hp]
      simp only [hq, ↓reduceIte, Bool.false_eq_true]
      exact List.Perm.cons x ih

private lemma adj_map_reflTransGen {e₁ e₂ : List (ℕ × ℕ)} (f : ℕ → ℕ)
    (hstep : ∀ {a b}, Adj e₁ a b → Adj e₂ (f a) (f b))
    {x y : ℕ} (h : Relation.ReflTransGen (Adj e₁) x y) :
    Relation.ReflTransGen (Adj e₂) (f x) (f y) := by
  induction h with
  | refl => exact .refl
  | tail _ hab ih => exact ih.tail (hstep hab)

private lemma connected_components_pairing_aux
    (M : ℕ) (allEdges : List (ℕ × ℕ))
    (hMultigraph : ∀ e v s edges, 1 ≤ e → e ≤ 7 → 1 ≤ v → v ≤ pairsNeeded e → 1 ≤ s → s ≤ v →
      edges.length = e → (∀ uv ∈ edges, uv.1 < s ∧ uv.1 ≤ uv.2 ∧ uv.2 < v) →
      (∀ u < v, 1 ≤ edgeDeg edges u) → IsConnectedGraph v edges →
      ∃ usedF, ValidPairingSteps (edgeDeg edges) (multigraphCap s edges) (fun _ => 0) usedF (pairsNeeded e)) :
    ∀ (n : ℕ) (V : Finset ℕ) (edges : List (ℕ × ℕ)),
      edges.length = n → n ≤ 7 →
      (∃ rest, (edges ++ rest).Perm allEdges) →
      (∀ e ∈ edges, e.1 ∈ V ∧ e.2 ∈ V) →
      (∀ e ∈ edges, 1 ≤ e.1 ∧ 1 ≤ e.2 ∧ (e.1 ^ 2 ≤ M ∨ e.2 ^ 2 ≤ M)) →
      (∀ p ∈ V, 1 ≤ edgeDeg edges p) →
      ∃ (es : List ℕ) (usedF : ℕ → ℕ),
        (∀ e ∈ es, 1 ≤ e) ∧ es.sum = n ∧
        ValidPairingSteps (edgeDeg edges) (globalCap M allEdges) (fun _ => 0) usedF
          (es.map pairsNeeded).sum := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ihRec =>
    intro V edges hn hn7 hperm_all hV_edges hsmall hV_deg
    by_cases hn0 : n = 0
    · subst hn0
      have hnil : edges = [] := List.length_eq_zero_iff.mp hn
      subst hnil
      exact ⟨[], fun _ => 0, fun _ h => by simp at h, by simp, .done _⟩
    · have hlen_pos : 0 < edges.length := by omega
      rcases List.exists_cons_of_length_pos hlen_pos with ⟨e₀, _, he₀_eq⟩
      have he₀_mem : e₀ ∈ edges := by rw [he₀_eq]; simp
      let u₀ := e₀.1
      have hu₀V : u₀ ∈ V := (hV_edges e₀ he₀_mem).1
      let Vc := V.filter fun w => Relation.ReflTransGen (Adj edges) u₀ w
      let Ec := edges.filter fun e => decide (e.1 ∈ Vc)
      let Er := edges.filter fun e => decide (e.1 ∉ Vc)
      have hVc_sub : Vc ⊆ V := Finset.filter_subset _ _
      have hu₀Vc : u₀ ∈ Vc := Finset.mem_filter.mpr ⟨hu₀V, .refl⟩
      have hadj_iff : ∀ e ∈ edges, e.1 ∈ Vc ↔ e.2 ∈ Vc := fun e he => by
        have hed := hV_edges e he
        have hadj : Adj edges e.1 e.2 := ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
        constructor
        · intro h1
          exact Finset.mem_filter.mpr ⟨hed.2, (Finset.mem_filter.mp h1).2.tail hadj⟩
        · intro h2
          exact Finset.mem_filter.mpr ⟨hed.1, (Finset.mem_filter.mp h2).2.tail (adj_symm hadj)⟩
      have hEc_mem : ∀ e, e ∈ Ec ↔ e ∈ edges ∧ e.1 ∈ Vc := fun e => by simp [Ec]
      have hEr_mem : ∀ e, e ∈ Er ↔ e ∈ edges ∧ e.1 ∉ Vc := fun e => by simp [Er]
      have hEc_V : ∀ e ∈ Ec, e.1 ∈ Vc ∧ e.2 ∈ Vc := fun e he => by
        rw [hEc_mem] at he
        exact ⟨he.2, (hadj_iff e he.1).mp he.2⟩
      have hEr_V : ∀ e ∈ Er, e.1 ∈ V \ Vc ∧ e.2 ∈ V \ Vc := fun e he => by
        rw [hEr_mem] at he
        have hed := hV_edges e he.1
        have h2n : e.2 ∉ Vc := fun h2 => he.2 ((hadj_iff e he.1).mpr h2)
        exact ⟨Finset.mem_sdiff.mpr ⟨hed.1, he.2⟩, Finset.mem_sdiff.mpr ⟨hed.2, h2n⟩⟩
      have hpart : (Ec ++ Er).Perm edges :=
        filter_perm_partition (fun e => decide (e.1 ∈ Vc)) (fun e => decide (e.1 ∉ Vc)) edges
          fun _ _ => by simp
      have hlen_sum : Ec.length + Er.length = n := by
        simpa [List.length_append] using hpart.length_eq.trans hn
      have hEc_pos : 1 ≤ Ec.length := by
        have hpos : 0 < Ec.length :=
          List.length_pos_iff_exists_mem.mpr ⟨e₀, (hEc_mem e₀).mpr ⟨he₀_mem, hu₀Vc⟩⟩
        omega
      have hdeg_split : ∀ p, edgeDeg edges p = edgeDeg Ec p + edgeDeg Er p := fun p => by
        rw [← edgeDeg_perm hpart p, edgeDeg_append]
      have hEc_deg_pos : ∀ p ∈ Vc, 1 ≤ edgeDeg Ec p := fun p hp => by
        have hpV := hVc_sub hp
        have hEr0 : edgeDeg Er p = 0 := edgeDeg_eq_zero_of_not_mem fun e he =>
          ⟨fun h => (Finset.mem_sdiff.mp (hEr_V e he).1).2 (h ▸ hp),
           fun h => (Finset.mem_sdiff.mp (hEr_V e he).2).2 (h ▸ hp)⟩
        have := hV_deg p hpV
        rw [hdeg_split] at this
        omega
      have hEr_deg_pos : ∀ p ∈ V \ Vc, 1 ≤ edgeDeg Er p := fun p hp => by
        rw [Finset.mem_sdiff] at hp
        have hEc0 : edgeDeg Ec p = 0 := edgeDeg_eq_zero_of_not_mem fun e he =>
          ⟨fun h => hp.2 (h ▸ (hEc_V e he).1), fun h => hp.2 (h ▸ (hEc_V e he).2)⟩
        have := hV_deg p hp.1
        rw [hdeg_split] at this
        omega
      have hreach_Ec : ∀ w ∈ Vc, Relation.ReflTransGen (Adj Ec) u₀ w := fun w hw => by
        have hrt := (Finset.mem_filter.mp hw).2
        induction hrt with
        | refl => exact .refl
        | @tail b c hpath hbc ih =>
          have hb_edges : ∀ {x y}, Adj edges x y → x ∈ V ∧ y ∈ V := fun ⟨e, he, hd⟩ => by
            rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hV_edges e he
            · exact ⟨(hV_edges e he).2, (hV_edges e he).1⟩
          have hbV : b ∈ V := (hb_edges hbc).1
          have hbVc : b ∈ Vc := Finset.mem_filter.mpr ⟨hbV, hpath⟩
          have hcVc : c ∈ Vc := Finset.mem_filter.mpr ⟨(hb_edges hbc).2, hpath.tail hbc⟩
          have hbc_Ec : Adj Ec b c := by
            rcases hbc with ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨e, (hEc_mem e).mpr ⟨he, hbVc⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨e, (hEc_mem e).mpr ⟨he, hcVc⟩, Or.inr ⟨rfl, rfl⟩⟩
          exact (ih hbVc).tail hbc_Ec
      have hconn_Vc : IsConnectedOn Vc Ec := fun u hu w hw =>
        (reflTransGen_adj_symm (hreach_Ec u hu)).trans (hreach_Ec w hw)
      have hEc_all : ∃ restC, (Ec ++ restC).Perm allEdges := by
        rcases hperm_all with ⟨rest, hrest⟩
        refine ⟨Er ++ rest, ?_⟩
        rw [← List.append_assoc]
        exact (List.Perm.append_right rest hpart).trans hrest
      have hEr_all : ∃ restR, (Er ++ restR).Perm allEdges := by
        rcases hperm_all with ⟨rest, hrest⟩
        refine ⟨Ec ++ rest, ?_⟩
        have h1 : (Er ++ (Ec ++ rest)).Perm ((Ec ++ Er) ++ rest) := by
          rw [← List.append_assoc]
          exact List.Perm.append_right rest (List.perm_append_comm)
        exact h1.trans ((List.Perm.append_right rest hpart).trans hrest)
      have hEc_mult : ∀ p q, edgeMult Ec p q ≤ edgeMult allEdges p q := fun p q => by
        rcases hEc_all with ⟨restC, hrestC⟩
        rw [← edgeMult_perm hrestC p q, edgeMult_append]
        omega
      have hEc_pair : ∃ usedC, ValidPairingSteps (edgeDeg Ec) (globalCap M allEdges)
          (fun _ => 0) usedC (pairsNeeded Ec.length) := by
        by_cases htree : pairsNeeded Ec.length < Vc.card
        · refine spanning_tree_pairing hEc_V hconn_Vc htree ?_
          intro u v ⟨e, he, hdir⟩
          have hu1 := hsmall e (hEc_mem e |>.mp he).1
          have huv_m : 1 ≤ edgeMult Ec u v := by
            dsimp [edgeMult]
            have hpos : 0 < (Ec.filter fun e => decide ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))).length :=
              List.length_pos_iff_exists_mem.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true_eq.mpr hdir⟩⟩
            omega
          exact le_trans huv_m (le_trans (hEc_mult u v) (le_max_left _ _))
        · have hVc_pos : 1 ≤ Vc.card := Finset.card_pos.mpr ⟨u₀, hu₀Vc⟩
          have hVc_le : Vc.card ≤ pairsNeeded Ec.length := by omega
          let Vsmall := Vc.filter fun p => p ^ 2 ≤ M
          let Vbig := Vc \ Vsmall
          let s := Vsmall.card
          let L := Vsmall.toList ++ Vbig.toList
          have hL_nodup : L.Nodup :=
            List.nodup_append.mpr ⟨Vsmall.nodup_toList, Vbig.nodup_toList, fun z hz1 w hz2 heq => by
              rw [Finset.mem_toList] at hz1 hz2
              rw [heq] at hz1
              exact (Finset.mem_sdiff.mp hz2).2 hz1⟩
          have hL_mem : ∀ x, x ∈ L ↔ x ∈ Vc := fun x => by
            simp only [L, List.mem_append, Finset.mem_toList, Vbig, Vsmall, Finset.mem_sdiff,
              Finset.mem_filter]
            tauto
          have hL_len : L.length = Vc.card := by
            dsimp [L]
            rw [List.length_append, Finset.length_toList, Finset.length_toList]
            have h := Finset.card_sdiff_add_card_inter Vc Vsmall
            rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at h
            dsimp [Vbig, Vsmall] at h ⊢
            omega
          have hs_eq : s = Vsmall.toList.length := by simp [s]
          have hEc_in_L : ∀ e ∈ Ec, e.1 ∈ L ∧ e.2 ∈ L := fun e he =>
            ⟨(hL_mem e.1).mpr (hEc_V e he).1, (hL_mem e.2).mpr (hEc_V e he).2⟩
          have hidx_small : ∀ x ∈ Vc, x ^ 2 ≤ M → L.idxOf x < s := fun x hx hxsq => by
            have hx_vs : x ∈ Vsmall.toList :=
              Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hx, hxsq⟩)
            rw [List.idxOf_append_of_mem hx_vs, hs_eq]
            exact List.idxOf_lt_length_iff.mpr hx_vs
          let φ : ℕ → ℕ := fun i => nthOr0 i L
          have hφ_inj : ∀ x ∈ Finset.range Vc.card, ∀ y ∈ Finset.range Vc.card,
              φ x = φ y → x = y := fun x hx y hy heq => by
            rw [Finset.mem_range] at hx hy
            have := congrArg L.idxOf heq
            simpa [φ, idxOf_nodup_nthOr0 L hL_nodup x (by omega),
              idxOf_nodup_nthOr0 L hL_nodup y (by omega)] using this
          have hφ_mem : ∀ i ∈ Finset.range Vc.card, φ i ∈ Vc := fun i hi => by
            rw [Finset.mem_range] at hi
            exact (hL_mem (φ i)).mp (nthOr0_mem_of_lt L i (by omega))
          have hφ_small : ∀ i < s, (φ i) ^ 2 ≤ M ∧ 1 ≤ φ i := fun i hi => by
            have hi_vs : i < Vsmall.toList.length := by omega
            have hmem : nthOr0 i L ∈ Vsmall.toList := by
              dsimp [φ, L]
              rw [nthOr0_append_left Vsmall.toList Vbig.toList i hi_vs]
              exact nthOr0_mem_of_lt _ i hi_vs
            have hfilt := Finset.mem_filter.mp (Finset.mem_toList.mp hmem)
            have h1 : 1 ≤ nthOr0 i L := by
              have hdeg1 := hEc_deg_pos (nthOr0 i L) hfilt.1
              clear hi hi_vs hmem hfilt hEc_deg_pos
              by_contra h0
              have hlt0 : nthOr0 i L = 0 := by omega
              rw [hlt0] at hdeg1
              have : ∀ e ∈ Ec, e.1 ≠ 0 ∧ e.2 ≠ 0 := fun e he => by
                have := hsmall e (hEc_mem e |>.mp he).1
                exact ⟨by omega, by omega⟩
              have hz := edgeDeg_eq_zero_of_not_mem this
              omega
            exact ⟨hfilt.2, h1⟩
          let mEdges := Ec.map fun e => (min (L.idxOf e.1) (L.idxOf e.2), max (L.idxOf e.1) (L.idxOf e.2))
          have hmEdges_bound : ∀ uv ∈ mEdges, uv.1 < s ∧ uv.1 ≤ uv.2 ∧ uv.2 < Vc.card := by
            intro uv huv
            rw [List.mem_map] at huv
            rcases huv with ⟨e, he, rfl⟩
            have heV := hEc_V e he
            have h1lt : L.idxOf e.1 < Vc.card := by rw [← hL_len]; exact List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr heV.1)
            have h2lt : L.idxOf e.2 < Vc.card := by rw [← hL_len]; exact List.idxOf_lt_length_iff.mpr ((hL_mem _).mpr heV.2)
            have hsm := hsmall e ((hEc_mem e).mp he).1
            have hmin_s : min (L.idxOf e.1) (L.idxOf e.2) < s := by
              rcases hsm.2.2 with hs1 | hs2
              · exact lt_of_le_of_lt (min_le_left _ _) (hidx_small e.1 heV.1 hs1)
              · exact lt_of_le_of_lt (min_le_right _ _) (hidx_small e.2 heV.2 hs2)
            exact ⟨hmin_s, le_trans (min_le_left _ _) (le_max_left _ _), max_lt h1lt h2lt⟩
          have hs_pos : 1 ≤ s := by
            rcases List.exists_cons_of_length_pos (by omega : 0 < Ec.length) with ⟨e1, _, he1⟩
            have hm1 : (min (L.idxOf e1.1) (L.idxOf e1.2), max (L.idxOf e1.1) (L.idxOf e1.2)) ∈ mEdges :=
              List.mem_map.mpr ⟨e1, by rw [he1]; simp, rfl⟩
            exact Nat.succ_le_of_lt (Nat.zero_lt_of_lt (hmEdges_bound _ hm1).1)
          have hs_le : s ≤ Vc.card := Finset.card_filter_le _ _
          have hmEdges_deg : ∀ i < Vc.card, 1 ≤ edgeDeg mEdges i := fun i hi => by
            have := edgeDeg_map_norm_idxOf hL_nodup Ec hEc_in_L i (by omega)
            dsimp [mEdges]
            rw [this]
            exact hEc_deg_pos (φ i) (hφ_mem i (Finset.mem_range.mpr hi))
          have hmEdges_conn : IsConnectedGraph Vc.card mEdges := fun i hi j hj => by
            have hpath := hconn_Vc (φ i) (hφ_mem i hi) (φ j) (hφ_mem j hj)
            have hmap_path := adj_map_reflTransGen (e₁ := Ec) (e₂ := mEdges) L.idxOf (fun {a b} hab => by
              rcases hab with ⟨e, he, hdir⟩
              refine ⟨(min (L.idxOf e.1) (L.idxOf e.2), max (L.idxOf e.1) (L.idxOf e.2)),
                List.mem_map.mpr ⟨e, he, rfl⟩, ?_⟩
              rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rcases le_total (L.idxOf e.1) (L.idxOf e.2) with hle | hle
                · simp [min_eq_left hle, max_eq_right hle]
                · simp [min_eq_right hle, max_eq_left hle]
              · rcases le_total (L.idxOf e.1) (L.idxOf e.2) with hle | hle
                · simp [min_eq_left hle, max_eq_right hle]
                · simp [min_eq_right hle, max_eq_left hle]) hpath
            rw [Finset.mem_range] at hi hj
            simpa [φ, idxOf_nodup_nthOr0 L hL_nodup i (by omega),
              idxOf_nodup_nthOr0 L hL_nodup j (by omega)] using hmap_path
          obtain ⟨usedM, hstepsM⟩ := hMultigraph Ec.length Vc.card s mEdges
            hEc_pos (by omega) hVc_pos hVc_le hs_pos hs_le (by simp [mEdges])
            hmEdges_bound hmEdges_deg hmEdges_conn
          have hsuppM : ∀ p, 0 < edgeDeg mEdges p → p ∈ Finset.range Vc.card := fun p hp => by
            rw [Finset.mem_range]
            by_contra hlt
            have hz : edgeDeg mEdges p = 0 := edgeDeg_eq_zero_of_not_mem fun uv huv => by
              have hb := hmEdges_bound uv huv
              exact ⟨by omega, by omega⟩
            omega
          have hlift := hstepsM.map_inj (S := Finset.range Vc.card) (φ := φ)
            (deg₂ := edgeDeg Ec) (cap₂ := globalCap M allEdges) hφ_inj hsuppM
            (fun i hi => by
              rw [Finset.mem_range] at hi
              have := edgeDeg_map_norm_idxOf hL_nodup Ec hEc_in_L i (by omega)
              dsimp [mEdges]; rw [this])
            (fun i hi j hj => by
              rw [Finset.mem_range] at hi hj
              dsimp [multigraphCap, globalCap]
              have hmult_eq := edgeMult_map_norm_idxOf hL_nodup Ec hEc_in_L i j (by omega) (by omega)
              apply max_le
              · exact le_trans (by dsimp [mEdges]; rw [hmult_eq]; exact hEc_mult _ _) (le_max_left _ _)
              · by_cases hlt : i < s ∧ j < s
                · have h1 := hφ_small i hlt.1
                  have h2 := hφ_small j hlt.2
                  simp only [hlt, ↓reduceIte, h1.1, h1.2, h2.1, h2.2, and_self]
                  exact le_max_right _ _
                · simp [hlt])
            (fun _ => Nat.zero_le _) (fun _ _ => rfl)
          have hlz : liftUsage (Finset.range Vc.card) φ (fun _ => 0) = fun _ => 0 := by
            funext q; dsimp [liftUsage]; split_ifs <;> rfl
          rw [hlz] at hlift
          exact ⟨liftUsage (Finset.range Vc.card) φ usedM, hlift⟩
      obtain ⟨usedC, hstepsC⟩ := hEc_pair
      obtain ⟨esR, usedR, hesR_pos, hesR_sum, hstepsR⟩ :=
        ihRec Er.length (by omega) (V \ Vc) Er rfl (by omega) hEr_all hEr_V
          (fun e he => hsmall e (hEr_mem e |>.mp he).1) hEr_deg_pos
      have hC_supp : ∀ p, 0 < edgeDeg Ec p → p ∈ Vc := fun p hp => by
        by_contra hpVc
        have hz : edgeDeg Ec p = 0 := edgeDeg_eq_zero_of_not_mem fun e he =>
          ⟨fun h => hpVc (h ▸ (hEc_V e he).1), fun h => hpVc (h ▸ (hEc_V e he).2)⟩
        omega
      obtain ⟨hleC, houtC, _⟩ :=
        ValidPairingSteps.spec hC_supp hstepsC (fun _ => Nat.zero_le _) (fun _ _ => rfl)
      have hR_base_zero : ∀ p, 0 < edgeDeg Er p → usedC p = 0 := fun p hp => by
        have hp_nVc : p ∉ Vc := fun hpVc => by
          have hz : edgeDeg Er p = 0 := edgeDeg_eq_zero_of_not_mem fun e he =>
            ⟨fun h => (Finset.mem_sdiff.mp (hEr_V e he).1).2 (h ▸ hpVc),
             fun h => (Finset.mem_sdiff.mp (hEr_V e he).2).2 (h ▸ hpVc)⟩
          omega
        exact houtC p hp_nVc
      have hstepsC_full := hstepsC.mono (deg₂ := edgeDeg edges) (fun p => by rw [hdeg_split]; omega) (fun _ _ => le_rfl)
      have hstepsR_shift := (hstepsR.shift usedC hR_base_zero).mono (deg₂ := edgeDeg edges)
        (fun p => by rw [hdeg_split]; omega) (fun _ _ => le_rfl)
      have hR_z : (fun p => usedC p + 0) = usedC := by funext p; omega
      rw [hR_z] at hstepsR_shift
      refine ⟨Ec.length :: esR, fun p => usedC p + usedR p, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact hEc_pos
        · exact hesR_pos e he
      · simp only [List.sum_cons, hesR_sum, hlen_sum]
      · simp only [List.map_cons, List.sum_cons]
        exact hstepsC_full.trans hstepsR_shift

/-- Full multigraph component-decomposition theorem for `7`-edge prime graphs:
combining `spanning_tree_pairing`, `multigraph_five_pairs`, and `partition_sum_ge_five`
yields exact `5` valid pairing steps. -/
theorem connected_components_pairing
    {M : ℕ} {V : Finset ℕ} {edges : List (ℕ × ℕ)} (hlen : edges.length = 7)
    (hV_edges : ∀ e ∈ edges, e.1 ∈ V ∧ e.2 ∈ V)
    (hsmall : ∀ e ∈ edges, 1 ≤ e.1 ∧ 1 ≤ e.2 ∧ (e.1 ^ 2 ≤ M ∨ e.2 ^ 2 ≤ M))
    (hV_deg : ∀ p ∈ V, 1 ≤ edgeDeg edges p)
    (hMultigraph : ∀ e v s edges, 1 ≤ e → e ≤ 7 → 1 ≤ v → v ≤ pairsNeeded e → 1 ≤ s → s ≤ v →
      edges.length = e → (∀ uv ∈ edges, uv.1 < s ∧ uv.1 ≤ uv.2 ∧ uv.2 < v) →
      (∀ u < v, 1 ≤ edgeDeg edges u) → IsConnectedGraph v edges →
      ∃ usedF, ValidPairingSteps (edgeDeg edges) (multigraphCap s edges) (fun _ => 0) usedF (pairsNeeded e)) :
    ∃ usedF, ValidPairingSteps (edgeDeg edges) (globalCap M edges) (fun _ => 0) usedF 5 := by
  obtain ⟨es, usedBig, hes_pos, hes_sum, hbig⟩ :=
    connected_components_pairing_aux M edges hMultigraph 7 V edges hlen le_rfl
      ⟨[], by simp⟩ hV_edges hsmall hV_deg
  have hge5 : 5 ≤ (es.map pairsNeeded).sum := partition_sum_ge_five hes_pos hes_sum
  exact hbig.truncate 5 hge5

/-! ## Section 6: Scaled Cofactor Bounds and Final `5+4` Covering Theorem -/

private lemma div25200_exact :
    ∀ d, 1 ≤ d → d ≤ 6 → d ^ 2 * (25200 / (d * d)) = 25200 := by
  decide

private lemma div3600_exact :
    ∀ c, 1 ≤ c → c ≤ 6 → c * (3600 / c) = 3600 := by
  decide

/-- Pure-`Nat` derivation of the `3600`-scaled upper bounds `R_i` and `S_i` for a pair
`u ≤ v` appearing in `a = c * u * v ≤ M`. -/
theorem scaled_prime_bounds {M c c3 u v : ℕ}
    (hc1 : 1 ≤ c) (hc6 : c ≤ 6) (hc3_1 : 1 ≤ c3) (hc3_6 : c3 ≤ 6)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v) (huv : u ≤ v)
    (haM : c * u * v ≤ M)
    (hR_c : ∀ p ∈ [u, v], p ^ 2 * c ^ 2 ≤ 7 * M)
    (hR_c3 : ∀ p ∈ [u, v], p ^ 2 * c3 ^ 2 ≤ 7 * M) :
    v ^ 2 * 3600 ≤ M * scaledR c c3 ∧ u ^ 2 * 3600 ≤ M * scaledS c c3 := by
  let d := max c c3
  have hd1 : 1 ≤ d := le_trans hc1 (le_max_left c c3)
  have hd6 : d ≤ 6 := max_le hc6 hc3_6
  have hd_eq : d ^ 2 * scaledR c c3 = 25200 := div25200_exact d hd1 hd6
  have hpR : ∀ p ∈ [u, v], p ^ 2 * 3600 ≤ M * scaledR c c3 := fun p hp => by
    have hpd : p ^ 2 * d ^ 2 ≤ 7 * M := by
      rcases le_total c c3 with hcc3 | hcc3
      · simpa [d, max_eq_right hcc3] using hR_c3 p hp
      · simpa [d, max_eq_left hcc3] using hR_c p hp
    have hmul7 : (p ^ 2 * 3600) * 7 ≤ (M * scaledR c c3) * 7 := by
      calc
        (p ^ 2 * 3600) * 7 = p ^ 2 * (7 * 3600) := by ring
        _ = p ^ 2 * 25200 := by norm_num
        _ = p ^ 2 * (d ^ 2 * scaledR c c3) := by rw [hd_eq]
        _ = (p ^ 2 * d ^ 2) * scaledR c c3 := by ring
        _ ≤ (7 * M) * scaledR c c3 := Nat.mul_le_mul_right _ hpd
        _ = (M * scaledR c c3) * 7 := by ring
    exact Nat.le_of_mul_le_mul_right hmul7 (by omega)
  have hu3600 : u ^ 2 * 3600 ≤ M * (3600 / c) := by
    have hc_eq : c * (3600 / c) = 3600 := div3600_exact c hc1 hc6
    have hu_sq : c * u ^ 2 ≤ M := by
      calc
        c * u ^ 2 = c * u * u := by ring
        _ ≤ c * u * v := Nat.mul_le_mul_left (c * u) huv
        _ ≤ M := haM
    calc
      u ^ 2 * 3600 = u ^ 2 * (c * (3600 / c)) := by rw [hc_eq]
      _ = (c * u ^ 2) * (3600 / c) := by ring
      _ ≤ M * (3600 / c) := Nat.mul_le_mul_right _ hu_sq
  have huS : u ^ 2 * 3600 ≤ M * scaledS c c3 := by
    dsimp [scaledS]
    rcases le_total (scaledR c c3) (3600 / c) with hle | hle
    · rw [min_eq_left hle]; exact hpR u (by simp)
    · rw [min_eq_right hle]; exact hu3600
  exact ⟨hpR v (by simp), huS⟩

private lemma remove_one_pair (p : ℕ) :
    ∀ (xs : List (ℕ × ℕ)), 1 ≤ (xs.filter fun x => decide (x.1 = p)).length →
      ∃ ys : List (ℕ × ℕ), ys.Sublist xs ∧ (xs.map Prod.fst).Perm (p :: ys.map Prod.fst) ∧
        ys.length + 1 = xs.length ∧
        (∀ q, q ≠ p → (ys.filter fun x => decide (x.1 = q)).length =
          (xs.filter fun x => decide (x.1 = q)).length)
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : x.1 = p
    · refine ⟨xs, List.Sublist.cons x (List.Sublist.refl xs), ?_, by simp, ?_⟩
      · simp [hx]
      · intro q hqp
        simp only [List.filter_cons]
        have hxq : ¬ (x.1 = q) := fun heq => hqp (heq ▸ hx)
        simp [hxq]
    · have hlt : 1 ≤ (xs.filter fun y => decide (y.1 = p)).length := by
        simpa [List.filter_cons, hx] using h
      obtain ⟨ys, hsub, hperm, hlen, hother⟩ := remove_one_pair p xs hlt
      refine ⟨x :: ys, List.Sublist.cons_cons x hsub, ?_, by simp [hlen], ?_⟩
      · have h1 : ((x :: xs).map Prod.fst).Perm (x.1 :: p :: ys.map Prod.fst) :=
          List.Perm.cons x.1 hperm
        exact h1.trans (List.Perm.swap p x.1 _)
      · intro q hqp
        simp only [List.filter_cons]
        by_cases hxq : x.1 = q
        · simp [hxq, hother q hqp]
        · simp [hxq, hother q hqp]

private lemma remove_count_pairs (p : ℕ) :
    ∀ (k : ℕ) (xs : List (ℕ × ℕ)), k ≤ (xs.filter fun x => decide (x.1 = p)).length →
      ∃ ys : List (ℕ × ℕ), ys.Sublist xs ∧
        (xs.map Prod.fst).Perm (ys.map Prod.fst ++ List.replicate k p) ∧
        ys.length + k = xs.length ∧
        (∀ q, q ≠ p → (ys.filter fun x => decide (x.1 = q)).length =
          (xs.filter fun x => decide (x.1 = q)).length)
  | 0, xs, _ => ⟨xs, List.Sublist.refl xs, by simp, by simp, fun _ _ => rfl⟩
  | k + 1, xs, hk => by
    have hk1 : 1 ≤ (xs.filter fun x => decide (x.1 = p)).length := by omega
    obtain ⟨zs, hsub1, hperm1, hlen1, hother1⟩ := remove_one_pair p xs hk1
    have hfilt_zs : (zs.filter fun x => decide (x.1 = p)).length + 1 =
        (xs.filter fun x => decide (x.1 = p)).length := by
      have hmp : (xs.map Prod.fst).Perm (p :: zs.map Prod.fst) := hperm1
      have hfc := ((hmp.filter (fun z => decide (z = p))).length_eq)
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons,
        List.filter_map, Function.comp_def] at hfc
      simpa using hfc.symm
    obtain ⟨ys, hsub2, hperm2, hlen2, hother2⟩ :=
      remove_count_pairs p k zs (by omega)
    refine ⟨ys, hsub2.trans hsub1, ?_, by omega, fun q hqp => by rw [hother2 q hqp, hother1 q hqp]⟩
    have h1 : (p :: zs.map Prod.fst).Perm (p :: (ys.map Prod.fst ++ List.replicate k p)) :=
      List.Perm.cons p hperm2
    have h2 : (p :: (ys.map Prod.fst ++ List.replicate k p)).Perm
        (ys.map Prod.fst ++ List.replicate (k + 1) p) := by
      rw [List.replicate_succ]
      exact (List.perm_middle (l₁ := ys.map Prod.fst) (a := p) (l₂ := List.replicate k p)).symm
    exact hperm1.trans (h1.trans h2)

/-- Extract a sublist `remPairs.Sublist allPairs` whose remaining primes multiply with
`∏ p ∈ S, p^{usedF p}` to `(allPairs.map Prod.fst).prod`. -/
theorem exists_sublist_removing_counts :
    ∀ (S : Finset ℕ) (usedF : ℕ → ℕ) (allPairs : List (ℕ × ℕ)),
      (∀ p ∈ S, usedF p ≤ (allPairs.filter fun x => decide (x.1 = p)).length) →
      ∃ remPairs : List (ℕ × ℕ), remPairs.Sublist allPairs ∧
        remPairs.length + ∑ p ∈ S, usedF p = allPairs.length ∧
        (remPairs.map Prod.fst).prod * (∏ p ∈ S, p ^ usedF p) = (allPairs.map Prod.fst).prod := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro usedF allPairs _
    exact ⟨allPairs, List.Sublist.refl allPairs, by simp, by simp⟩
  | @insert p₀ S hp₀ ih =>
    intro usedF allPairs hle
    obtain ⟨zs, hsub1, hperm1, hlen1, hother1⟩ :=
      remove_count_pairs p₀ (usedF p₀) allPairs (hle p₀ (Finset.mem_insert_self _ _))
    have hle_S : ∀ p ∈ S, usedF p ≤ (zs.filter fun x => decide (x.1 = p)).length := fun p hp => by
      have hne : p ≠ p₀ := fun h => hp₀ (h ▸ hp)
      rw [hother1 p hne]
      exact hle p (Finset.mem_insert_of_mem hp)
    obtain ⟨remPairs, hsub2, hlen2, hprod2⟩ := ih usedF zs hle_S
    refine ⟨remPairs, hsub2.trans hsub1, ?_, ?_⟩
    · rw [Finset.sum_insert hp₀]; omega
    · rw [Finset.prod_insert hp₀]
      have hprod1 : (allPairs.map Prod.fst).prod = (zs.map Prod.fst).prod * p₀ ^ usedF p₀ := by
        simpa [List.prod_append, List.prod_replicate] using hperm1.prod_eq
      rw [hprod1, ← hprod2]
      ring

private lemma edgeDeg_allPairs_eq (c3 p : ℕ) :
    ∀ elts : List (ℕ × ℕ × ℕ × ℕ),
      ((elts.flatMap fun t => [(t.2.2.2, scaledR t.2.1 c3), (t.2.2.1, scaledS t.2.1 c3)]).filter
        fun x => decide (x.1 = p)).length =
      edgeDeg (elts.map fun t => (t.2.2.1, t.2.2.2)) p
  | [] => rfl
  | t :: rest => by
    simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
      edgeDeg_cons]
    have ih := edgeDeg_allPairs_eq c3 p rest
    simp only [List.filter_cons, List.filter_nil]
    by_cases h1 : t.2.2.1 = p <;> by_cases h2 : t.2.2.2 = p <;> simp [h1, h2] <;> omega

private lemma edgeDeg_mem_pos :
    ∀ {es : List (ℕ × ℕ)} {e : ℕ × ℕ}, e ∈ es → 1 ≤ edgeDeg es e.1 ∧ 1 ≤ edgeDeg es e.2
  | [], _, h => by simp at h
  | x :: xs, e, h => by
    rcases List.mem_cons.mp h with rfl | hx
    · rw [edgeDeg_cons, edgeDeg_cons]
      by_cases h12 : e.1 = e.2 <;> simp [h12] <;> omega
    · have ⟨ih1, ih2⟩ := edgeDeg_mem_pos hx
      rw [edgeDeg_cons, edgeDeg_cons]; exact ⟨by omega, by omega⟩

private lemma exists_mem_of_edgeDeg_pos {p : ℕ} :
    ∀ {es : List (ℕ × ℕ)}, 0 < edgeDeg es p → ∃ e ∈ es, e.1 = p ∨ e.2 = p
  | [], h => by simp [edgeDeg_nil] at h
  | e :: xs, h => by
    rw [edgeDeg_cons] at h
    by_cases h1 : e.1 = p
    · exact ⟨e, by simp, Or.inl h1⟩
    · by_cases h2 : e.2 = p
      · exact ⟨e, by simp, Or.inr h2⟩
      · have hpos : 0 < edgeDeg xs p := by simp [h1, h2] at h; omega
        obtain ⟨e', he', hdir⟩ := exists_mem_of_edgeDeg_pos hpos
        exact ⟨e', by simp [he'], hdir⟩

private lemma nthOr0_2_le_of_mem_drop2 :
    ∀ (xs : List ℕ), xs.Pairwise (· ≤ ·) → ∀ x ∈ xs.drop 2, nthOr0 2 xs ≤ x
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | [_, _], _, _, h => by simp at h
  | _ :: _ :: c₂ :: rest, hpair, x, hx => by
    rw [List.pairwise_cons] at hpair
    have hpair1 := hpair.2
    rw [List.pairwise_cons] at hpair1
    have hpair2 := hpair1.2
    rw [List.pairwise_cons] at hpair2
    simp only [List.drop_succ_cons, List.drop_zero, List.mem_cons] at hx
    rcases hx with rfl | hrest
    · simp [nthOr0]
    · simp only [nthOr0]
      exact hpair2.1 x hrest

private lemma allPairs_map_snd (c3 : ℕ) :
    ∀ elts : List (ℕ × ℕ × ℕ × ℕ),
      (elts.flatMap fun t => [(t.2.2.2, scaledR t.2.1 c3), (t.2.2.1, scaledS t.2.1 c3)]).map Prod.snd =
      (elts.map fun t => t.2.1).flatMap fun c => [scaledR c c3, scaledS c c3]
  | [] => rfl
  | t :: rest => by
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      allPairs_map_snd c3 rest]

private lemma elts_allPairs_prod (c3 : ℕ) :
    ∀ (elts : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ t ∈ elts, t.1 = t.2.1 * t.2.2.1 * t.2.2.2) →
      ((elts.flatMap fun t => [(t.2.2.2, scaledR t.2.1 c3), (t.2.2.1, scaledS t.2.1 c3)]).map Prod.fst).prod *
        (elts.map fun t => t.2.1).prod = (elts.map fun t => t.1).prod
  | [], _ => by simp
  | t :: rest, h => by
    have ht := h t (by simp)
    have ih := elts_allPairs_prod c3 rest fun s hs => h s (by simp [hs])
    simp only [List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    calc
      t.2.2.2 * t.2.2.1 *
          ((rest.flatMap fun s => [(s.2.2.2, scaledR s.2.1 c3), (s.2.2.1, scaledS s.2.1 c3)]).map Prod.fst).prod *
          (t.2.1 * (rest.map fun s => s.2.1).prod)
          = (t.2.1 * t.2.2.1 * t.2.2.2) *
              (((rest.flatMap fun s => [(s.2.2.2, scaledR s.2.1 c3), (s.2.2.1, scaledS s.2.1 c3)]).map Prod.fst).prod *
                (rest.map fun s => s.2.1).prod) := by ring
      _ = t.1 * (rest.map fun s => s.1).prod := by rw [ht, ih]

/-- Full `5+4` covering theorem combining `5` multigraph pairing positions with the `4` remaining
cofactor-verified slots (`6, 7, 8, 9`) for any `12348 ≤ M` `7`-modulus tuple. -/
theorem five_pairs_and_four_slots_cover
    {M x : ℕ} (hM : 12348 ≤ M)
    {A : Finset ℕ} (hA_le : ∀ a ∈ A, a ≤ M)
    {elts : List (ℕ × ℕ × ℕ × ℕ)} (helts_len : elts.length = 7)
    (helts_perm : (elts.map fun t => t.1).Perm A.toList)
    (helts_sorted : (elts.map fun t => t.2.1).Pairwise (· ≤ ·))
    (helts_spec : ∀ t ∈ elts,
      1 ≤ t.2.1 ∧ t.2.1 ≤ 6 ∧ Nat.Prime t.2.2.1 ∧ Nat.Prime t.2.2.2 ∧
      11 ≤ t.2.2.1 ∧ 11 ≤ t.2.2.2 ∧ t.2.2.1 ≤ M / 9 ∧ t.2.2.2 ≤ M / 9 ∧
      M < 7 * t.2.2.1 ^ 2 ∧ M < 7 * t.2.2.2 ^ 2 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 = t.2.1 * t.2.2.1 * t.2.2.2)
    (hp_three : ∀ t ∈ elts, ∀ p ∈ [t.2.2.1, t.2.2.2],
      3 ≤ (elts.filter fun s => decide (p ∣ s.1)).length)
    (hMultigraph : ∀ e v s edges, 1 ≤ e → e ≤ 7 → 1 ≤ v → v ≤ pairsNeeded e → 1 ≤ s → s ≤ v →
      edges.length = e → (∀ uv ∈ edges, uv.1 < s ∧ uv.1 ≤ uv.2 ∧ uv.2 < v) →
      (∀ u < v, 1 ≤ edgeDeg edges u) → IsConnectedGraph v edges →
      ∃ usedF, ValidPairingSteps (edgeDeg edges) (multigraphCap s edges) (fun _ => 0) usedF (pairsNeeded e)) :
    Coverable A x M 9 := by
  let cs := elts.map fun t => t.2.1
  let c3 := nthOr0 2 cs
  let edges := elts.map fun t => (t.2.2.1, t.2.2.2)
  let V := (elts.flatMap fun t => [t.2.2.1, t.2.2.2]).toFinset
  have hcs_len : cs.length = 7 := by simp [cs, helts_len]
  have hcs_rng : ∀ c ∈ cs, 1 ≤ c ∧ c ≤ 6 := fun c hc => by
    rw [List.mem_map] at hc
    rcases hc with ⟨t, ht, rfl⟩
    exact ⟨(helts_spec t ht).1, (helts_spec t ht).2.1⟩
  have hc3_mem : c3 ∈ cs := nthOr0_mem_of_lt cs 2 (by omega)
  have hc3_rng := hcs_rng c3 hc3_mem
  have hV_prime : ∀ p ∈ V, Nat.Prime p := fun p hp => by
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨t, ht, rfl | rfl⟩
    · exact (helts_spec t ht).2.2.1
    · exact (helts_spec t ht).2.2.2.1
  have hV_M9 : ∀ p ∈ V, p ≤ M / 9 := fun p hp => by
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨t, ht, rfl | rfl⟩
    · exact (helts_spec t ht).2.2.2.2.2.2.1
    · exact (helts_spec t ht).2.2.2.2.2.2.2.1
  have hV_edges : ∀ e ∈ edges, e.1 ∈ V ∧ e.2 ∈ V := fun e he => by
    rw [List.mem_map] at he
    rcases he with ⟨t, ht, rfl⟩
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨⟨t, ht, Or.inl rfl⟩, ⟨t, ht, Or.inr rfl⟩⟩
  have hsmall_edge : ∀ e ∈ edges, 1 ≤ e.1 ∧ 1 ≤ e.2 ∧ (e.1 ^ 2 ≤ M ∨ e.2 ^ 2 ≤ M) := fun e he => by
    rw [List.mem_map] at he
    rcases he with ⟨t, ht, rfl⟩
    have hs := helts_spec t ht
    have haA : t.1 ∈ A := Finset.mem_toList.mp (helts_perm.subset (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have haM : t.1 ≤ M := hA_le t.1 haA
    have hsq : t.2.2.1 ^ 2 ≤ M := by
      calc
        t.2.2.1 ^ 2 = t.2.2.1 * t.2.2.1 := by ring
        _ ≤ 1 * t.2.2.1 * t.2.2.2 := Nat.mul_le_mul (by omega) hs.2.2.2.2.2.2.2.2.2.2.1
        _ ≤ t.2.1 * t.2.2.1 * t.2.2.2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs.1)
        _ = t.1 := hs.2.2.2.2.2.2.2.2.2.2.2.symm
        _ ≤ M := haM
    exact ⟨by have := hs.2.2.2.2.1; omega, by have := hs.2.2.2.2.2.1; omega, Or.inl hsq⟩
  have hV_deg : ∀ p ∈ V, 1 ≤ edgeDeg edges p := fun p hp => by
    simp only [V, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨t, ht, hp_eq⟩
    have hm := edgeDeg_mem_pos (es := edges) (List.mem_map.mpr ⟨t, ht, rfl⟩)
    rcases hp_eq with rfl | rfl
    · exact hm.1
    · exact hm.2
  have hdeg_supp : ∀ p, 0 < edgeDeg edges p → p ∈ V := fun p hp => by
    obtain ⟨e, he, hdir⟩ := exists_mem_of_edgeDeg_pos hp
    have hve := hV_edges e he
    rcases hdir with rfl | rfl
    · exact hve.1
    · exact hve.2
  have hedges_len : edges.length = 7 := by simp [edges, helts_len]
  have hcap : ∀ p q, 1 ≤ globalCap M edges p q → globalCap M edges p q ≤ M / (p * q) := by
    intro p q hpos
    dsimp [globalCap] at hpos ⊢
    have hsq_le : ∀ a b, 1 ≤ a → 1 ≤ b → a ^ 2 ≤ M → b ^ 2 ≤ M → 1 ≤ M / (a * b) := fun a b ha hb ha2 hb2 => by
      have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
      have hsq : (a * b) ^ 2 ≤ M ^ 2 := by
        calc
          (a * b) ^ 2 = a ^ 2 * b ^ 2 := by ring
          _ ≤ M * M := Nat.mul_le_mul ha2 hb2
          _ = M ^ 2 := by ring
      have habM : a * b ≤ M := by nlinarith
      exact Nat.div_pos habM hab1
    have hmult_le : edgeMult edges p q ≤ M / (p * q) := by
      by_cases hm0 : edgeMult edges p q = 0
      · simp [hm0]
      · have hm1 : 1 ≤ edgeMult edges p q := Nat.pos_of_ne_zero hm0
        let matched := elts.filter fun t =>
          decide ((t.2.2.1 = p ∧ t.2.2.2 = q) ∨ (t.2.2.1 = q ∧ t.2.2.2 = p))
        have hm_eq : edgeMult edges p q = matched.length := by
          dsimp [edgeMult, edges, matched]
          rw [List.filter_map, List.length_map]
          rfl
        have hmatched_ne : 0 < matched.length := by omega
        rcases List.exists_cons_of_length_pos hmatched_ne with ⟨t₀, _, ht₀⟩
        have ht₀_mem : t₀ ∈ matched := by rw [ht₀]; simp
        rw [List.mem_filter] at ht₀_mem
        have ht₀_spec := helts_spec t₀ ht₀_mem.1
        have hpq1 : 1 ≤ p * q := by
          have hdir := decide_eq_true_eq.mp ht₀_mem.2
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Nat.mul_pos ht₀_spec.2.2.1.pos ht₀_spec.2.2.2.1.pos
          · exact Nat.mul_pos ht₀_spec.2.2.2.1.pos ht₀_spec.2.2.1.pos
        have hnodup_A : A.toList.Nodup := A.nodup_toList
        have hnodup_elts : (elts.map fun t => t.1).Nodup :=
          (helts_perm.symm.nodup_iff.mp hnodup_A)
        have hnodup_m : (matched.map fun t => t.1).Nodup :=
          (List.filter_sublist.map _).nodup hnodup_elts
        let S := (matched.map fun t => t.1).toFinset
        have hScard : S.card = edgeMult edges p q := by
          dsimp [S]
          rw [List.toFinset_card_of_nodup hnodup_m, List.length_map, hm_eq]
        have hSsub : S ⊆ Finset.Icc 1 M := fun a ha => by
          rw [List.mem_toFinset, List.mem_map] at ha
          rcases ha with ⟨t, ht, rfl⟩
          have ht_mem := List.mem_filter.mp ht
          have haA : t.1 ∈ A := Finset.mem_toList.mp (helts_perm.subset (List.mem_map.mpr ⟨t, ht_mem.1, rfl⟩))
          have hts := helts_spec t ht_mem.1
          have ha1 : 1 ≤ t.1 := by
            rw [hts.2.2.2.2.2.2.2.2.2.2.2]
            exact Nat.mul_pos (Nat.mul_pos hts.1 hts.2.2.1.pos) hts.2.2.2.1.pos
          exact Finset.mem_Icc.mpr ⟨ha1, hA_le t.1 haA⟩
        have hSdvd : ∀ a ∈ S, p * q ∣ a := fun a ha => by
          rw [List.mem_toFinset, List.mem_map] at ha
          rcases ha with ⟨t, ht, rfl⟩
          have ht_mem := List.mem_filter.mp ht
          have hts := helts_spec t ht_mem.1
          have hdir := decide_eq_true_eq.mp ht_mem.2
          rw [hts.2.2.2.2.2.2.2.2.2.2.2]
          rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨t.2.1, by ring⟩
          · exact ⟨t.2.1, by ring⟩
        rw [← hScard]
        exact card_dvd_Icc_le_div hpq1 hSsub hSdvd
    apply max_le hmult_le
    split_ifs with hcond
    · exact hsq_le p q hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2
    · exact Nat.zero_le _
  obtain ⟨usedF, hsteps⟩ :=
    connected_components_pairing hedges_len hV_edges hsmall_edge hV_deg hMultigraph
  obtain ⟨B₀, hB₀sub, hB₀card, hleF, _, hsumF, hB₀dvd⟩ :=
    coverable_of_validPairingSteps hV_prime hV_M9 hdeg_supp hcap (by omega) hsteps
  let allPairs := elts.flatMap fun t => [(t.2.2.2, scaledR t.2.1 c3), (t.2.2.1, scaledS t.2.1 c3)]
  have hall_len : allPairs.length = 14 := by
    have : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
        (l.flatMap fun t => [(t.2.2.2, scaledR t.2.1 c3), (t.2.2.1, scaledS t.2.1 c3)]).length =
          2 * l.length := by
      intro l; induction l with | nil => simp | cons _ _ ih => simp [ih]; omega
    rw [this elts, helts_len]
  have hle_count : ∀ p ∈ V, usedF p ≤ (allPairs.filter fun x => decide (x.1 = p)).length := fun p _ => by
    dsimp [allPairs]
    rw [edgeDeg_allPairs_eq c3 p elts]
    exact hleF p
  obtain ⟨remPairs, hsub_rem, hrem_sum, hrem_prod⟩ :=
    exists_sublist_removing_counts V usedF allPairs hle_count
  have hrem_len : remPairs.length = 4 := by omega
  have hR_pair : ∀ t ∈ elts, ∀ q ∈ [t.2.2.1, t.2.2.2], q ^ 2 * t.2.1 ^ 2 ≤ 7 * M := by
    intro t ht q hq
    have hs := helts_spec t ht
    have haA : t.1 ∈ A := Finset.mem_toList.mp (helts_perm.subset (List.mem_map.mpr ⟨t, ht, rfl⟩))
    have haM : t.1 ≤ M := hA_le t.1 haA
    have hmul_sq : ∀ r₁ r₂, r₁ * r₂ * t.2.1 ≤ M → M < 7 * r₂ ^ 2 → r₁ ^ 2 * t.2.1 ^ 2 ≤ 7 * M := by
      intro r₁ r₂ hleM hlt7
      have h1 : (r₁ ^ 2 * t.2.1 ^ 2) * M ≤ (7 * M) * M := by
        calc
          (r₁ ^ 2 * t.2.1 ^ 2) * M ≤ (r₁ ^ 2 * t.2.1 ^ 2) * (7 * r₂ ^ 2) :=
            Nat.mul_le_mul_left _ (le_of_lt hlt7)
          _ = 7 * (r₁ * r₂ * t.2.1) ^ 2 := by ring
          _ ≤ 7 * M ^ 2 := Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left hleM 2)
          _ = (7 * M) * M := by ring
      exact Nat.le_of_mul_le_mul_right h1 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hmul_sq t.2.2.1 t.2.2.2
        (by rw [show t.2.2.1 * t.2.2.2 * t.2.1 = t.1 by rw [hs.2.2.2.2.2.2.2.2.2.2.2]; ring]; exact haM)
        hs.2.2.2.2.2.2.2.2.2.1
    · exact hmul_sq t.2.2.2 t.2.2.1
        (by rw [show t.2.2.2 * t.2.2.1 * t.2.1 = t.1 by rw [hs.2.2.2.2.2.2.2.2.2.2.2]; ring]; exact haM)
        hs.2.2.2.2.2.2.2.2.1
  have hall : ∀ pr ∈ allPairs, pr.1 ^ 2 * 3600 ≤ M * pr.2 := by
    intro pr hpr
    rw [List.mem_flatMap] at hpr
    rcases hpr with ⟨t, ht, hmem⟩
    have hs := helts_spec t ht
    have hRc3 : ∀ q ∈ [t.2.2.1, t.2.2.2], q ^ 2 * c3 ^ 2 ≤ 7 * M := fun q hq => by
      have h3 := hp_three t ht q hq
      have hsplit : elts = elts.take 2 ++ elts.drop 2 := (List.take_append_drop 2 elts).symm
      have hfilt2 : ((elts.take 2).filter fun s => decide (q ∣ s.1)).length ≤ 2 :=
        le_trans List.filter_sublist.length_le (by simp [helts_len])
      have hfilt_drop_pos : 0 < ((elts.drop 2).filter fun s => decide (q ∣ s.1)).length := by
        have heq := congrArg (fun l : List (ℕ × ℕ × ℕ × ℕ) => (l.filter fun s => decide (q ∣ s.1)).length) hsplit
        rw [List.filter_append, List.length_append] at heq
        omega
      rw [List.length_pos_iff_exists_mem] at hfilt_drop_pos
      rcases hfilt_drop_pos with ⟨s, hs_mem⟩
      rw [List.mem_filter] at hs_mem
      have hs_drop : s ∈ elts.drop 2 := hs_mem.1
      have hs_elts : s ∈ elts := List.mem_of_mem_drop hs_drop
      have hss := helts_spec s hs_elts
      have hq_dvd_s : q ∣ s.1 := decide_eq_true_eq.mp hs_mem.2
      have hq_prime : Nat.Prime q ∧ 11 ≤ q := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨hs.2.2.1, hs.2.2.2.2.1⟩
        · exact ⟨hs.2.2.2.1, hs.2.2.2.2.2.1⟩
      have hq_not_c : ¬ q ∣ s.2.1 := fun hd => by
        have hle := Nat.le_of_dvd hss.1 hd
        omega
      have hq_uv : q ∣ s.2.2.1 * s.2.2.2 := by
        rw [hss.2.2.2.2.2.2.2.2.2.2.2] at hq_dvd_s
        exact hq_prime.1.dvd_mul.mp (by rw [mul_assoc] at hq_dvd_s; exact hq_dvd_s)
          |>.resolve_left hq_not_c
      have hq_mem_s : q ∈ [s.2.2.1, s.2.2.2] := by
        rw [List.mem_cons, List.mem_singleton]
        rcases hq_prime.1.dvd_mul.mp hq_uv with h1 | h2
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime.1 hss.2.2.1).mp h1)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime.1 hss.2.2.2.1).mp h2)
      have hsq_s := hR_pair s hs_elts q hq_mem_s
      have hc3_le : c3 ≤ s.2.1 := by
        have hs_map : s.2.1 ∈ cs.drop 2 := by
          dsimp [cs]
          rw [← List.map_drop]
          exact List.mem_map.mpr ⟨s, hs_drop, rfl⟩
        exact nthOr0_2_le_of_mem_drop2 cs helts_sorted s.2.1 hs_map
      calc
        q ^ 2 * c3 ^ 2 ≤ q ^ 2 * s.2.1 ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc3_le 2)
        _ ≤ 7 * M := hsq_s
    have hsb := scaled_prime_bounds hs.1 hs.2.1 hc3_rng.1 hc3_rng.2
      (by have := hs.2.2.2.2.1; omega) (by have := hs.2.2.2.2.2.1; omega)
      hs.2.2.2.2.2.2.2.2.2.2.1
      (by rw [← hs.2.2.2.2.2.2.2.2.2.2.2]; exact hA_le t.1 (Finset.mem_toList.mp (helts_perm.subset (List.mem_map.mpr ⟨t, ht, rfl⟩))))
      (hR_pair t ht) hRc3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hsb.1
    · exact hsb.2
  have hall_pos : ∀ pr ∈ allPairs, 1 ≤ pr.1 := fun pr hpr => by
    rw [List.mem_flatMap] at hpr
    rcases hpr with ⟨t, ht, hmem⟩
    have hs := helts_spec t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · have := hs.2.2.2.2.2.1; omega
    · have := hs.2.2.2.2.1; omega
  have hbnds : allPairs.map Prod.snd =
      cs.flatMap fun c => [scaledR c (nthOr0 2 cs), scaledS c (nthOr0 2 cs)] :=
    allPairs_map_snd c3 elts
  obtain ⟨ws, fs, hws_len, hfs_len, hws_perm, hfs_prod, hslot_ok⟩ :=
    cofactor_four_slots_verified hM hcs_len hcs_rng helts_sorted hsub_rem hrem_len hall hall_pos hbnds
  let slots : List ℕ :=
    [ws[0] * fs[0], ws[1] * fs[1], ws[2] * fs[2], ws[3] * fs[3]]
  have hslots_pos : ∀ q ∈ slots, 1 ≤ q := fun q hq => by
    simp only [slots, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact (hslot_ok 0 (by omega)).1
    · exact (hslot_ok 1 (by omega)).1
    · exact (hslot_ok 2 (by omega)).1
    · exact (hslot_ok 3 (by omega)).1
  have hslots_cap : ∀ r, (hr : r < slots.length) → slots[r] ≤ M / (B₀.card + 1 + r) := by
    intro r hr
    simp only [slots, List.length_cons, List.length_nil] at hr
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    · exact le_trans (hslot_ok 0 (by omega)).2 (Nat.div_le_div_left (by omega) (by omega))
    · exact le_trans (hslot_ok 1 (by omega)).2 (Nat.div_le_div_left (by omega) (by omega))
    · exact le_trans (hslot_ok 2 (by omega)).2 (Nat.div_le_div_left (by omega) (by omega))
    · exact le_trans (hslot_ok 3 (by omega)).2 (Nat.div_le_div_left (by omega) (by omega))
  obtain ⟨B₁, hB₁sub, hB₁card, hB₁dvd⟩ :=
    coverable_mul_list slots hB₀sub hB₀dvd hslots_pos hslots_cap
  refine ⟨B₁, hB₁sub, by simp only [slots, List.length_cons, List.length_nil] at hB₁card; omega, ?_⟩
  have hws_idx_prod :
      ws[0] * ws[1] * ws[2] * ws[3] = ws.prod := by
    rcases List.exists_cons_of_length_pos (by omega : 0 < ws.length) with ⟨w0, wr1, hw0⟩
    have hwr1 : wr1.length = 3 := by rw [hw0, List.length_cons] at hws_len; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < wr1.length) with ⟨w1, wr2, hw1⟩
    have hwr2 : wr2.length = 2 := by rw [hw1, List.length_cons] at hwr1; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < wr2.length) with ⟨w2, wr3, hw2⟩
    have hwr3 : wr3.length = 1 := by rw [hw2, List.length_cons] at hwr2; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < wr3.length) with ⟨w3, wr4, hw3⟩
    have hwr4 : wr4 = [] := List.length_eq_zero_iff.mp (by rw [hw3, List.length_cons] at hwr3; omega)
    subst hwr4
    simp only [hw0, hw1, hw2, hw3, List.getElem_cons_zero, List.getElem_cons_succ,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hfs_idx_prod :
      fs[0] * fs[1] * fs[2] * fs[3] = fs.prod := by
    rcases List.exists_cons_of_length_pos (by omega : 0 < fs.length) with ⟨f0, fr1, hf0⟩
    have hfr1 : fr1.length = 3 := by rw [hf0, List.length_cons] at hfs_len; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < fr1.length) with ⟨f1, fr2, hf1⟩
    have hfr2 : fr2.length = 2 := by rw [hf1, List.length_cons] at hfr1; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < fr2.length) with ⟨f2, fr3, hf2⟩
    have hfr3 : fr3.length = 1 := by rw [hf2, List.length_cons] at hfr2; omega
    rcases List.exists_cons_of_length_pos (by omega : 0 < fr3.length) with ⟨f3, fr4, hf3⟩
    have hfr4 : fr4 = [] := List.length_eq_zero_iff.mp (by rw [hf3, List.length_cons] at hfr3; omega)
    subst hfr4
    simp only [hf0, hf1, hf2, hf3, List.getElem_cons_zero, List.getElem_cons_succ,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hslots_prod : slots.prod = (remPairs.map Prod.fst).prod * cs.prod := by
    dsimp [slots]
    simp only [List.prod_cons, List.prod_nil, mul_one]
    calc
      (ws[0] * fs[0]) * ((ws[1] * fs[1]) * ((ws[2] * fs[2]) * (ws[3] * fs[3])))
          = (ws[0] * ws[1] * ws[2] * ws[3]) * (fs[0] * fs[1] * fs[2] * fs[3]) := by ring
      _ = ws.prod * fs.prod := by rw [hws_idx_prod, hfs_idx_prod]
      _ = (remPairs.map Prod.fst).prod * cs.prod := by rw [hws_perm.prod_eq, hfs_prod]
  have hprod_eq : (∏ p ∈ V, p ^ usedF p) * slots.prod = ∏ a ∈ A, a := by
    rw [hslots_prod]
    calc
      (∏ p ∈ V, p ^ usedF p) * ((remPairs.map Prod.fst).prod * cs.prod)
          = ((remPairs.map Prod.fst).prod * (∏ p ∈ V, p ^ usedF p)) * cs.prod := by ring
      _ = (allPairs.map Prod.fst).prod * cs.prod := by rw [hrem_prod]
      _ = (elts.map fun t => t.1).prod :=
          elts_allPairs_prod c3 elts fun t ht => (helts_spec t ht).2.2.2.2.2.2.2.2.2.2.2
      _ = A.toList.prod := helts_perm.prod_eq
      _ = ∏ a ∈ A, a := Finset.prod_toList A
  rwa [hprod_eq] at hB₁dvd

end Erdos708

