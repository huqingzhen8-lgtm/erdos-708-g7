# Lean 4 Formalization of Erdős Problem #708 ($g(7) = 9$)

This directory contains a complete Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`) formalization of the main theorem **$g(7) = 9$** for Erdős Problem #708 (the Erdős–Surányi interval product problem), totaling **5,060 lines** across **8 files** with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, and **zero custom `axiom` declarations**.

## Module Overview

| File | Lines | Scope & Key Proved Theorems |
|---|---:|---|
| [`Erdos708.lean`](Erdos708.lean) | 7 | Root library entrypoint importing all 7 submodules |
| [`Erdos708/Basic.lean`](Erdos708/Basic.lean) | 243 | Core definitions (`ValidInput`, `PosInterval`, `IntInterval`, `Coverable`, `CoverableZ`, `HasPosUpperBound`, `HasUpperBound`), arbitrary-to-positive interval reduction (`hasUpperBound_of_hasPosUpperBound`), factorial budget bound $M \le k$ (`coverable_of_le_budget`), interval multiple counting (`card_multiples_ge`), and `hasPosUpperBound_one` ($g_+(1) \le 1$) |
| [`Erdos708/LowerBound.lean`](Erdos708/LowerBound.lean) | 271 | Machine-checked $5$-digit counterexample $A = \{34, 221, 289, 299, 323, 391, 437\}$ over $[96361, 96797]$: `witness_not_coverable_8`, explicit $9$-element cover `witness_coverable_9`, global lower bound `not_hasPosUpperBound_7_8` / `not_hasUpperBound_7_8`, and `exact_equality_impossible` |
| [`Erdos708/Tools.lean`](Erdos708/Tools.lean) | 421 | Cumulative-GCD extension primitives (`coverable_mul_of_gcd_le`, `coverable_mul_list`, `coverable_mul_of_gcd_split`, `coverable_of_slot_seq`), universal $M = 516$ certificate (`example_M516_coverable`), $g_+(2) \le 2$ (`hasPosUpperBound_two`), per-prime valuation bounds with anchors, and upward-closed counterexample closure |
| [`Erdos708/SixBound.lean`](Erdos708/SixBound.lean) | 604 | `SmallOrderInputs` parameter structure ($g_+(3) \le 4, g_+(4) \le 5, g_+(5) \le 6$), small-prime factoring `factor_le_eighth`, full $M \ge 513$ analytic proof `six_bound_large`, and global $g(6) \le 8$ (`hasPosUpperBound_six_eight`, `hasUpperBound_six_eight`) |
| [`Erdos708/LargeReduction.lean`](Erdos708/LargeReduction.lean) | 1,372 | `prime_ge_11_divides_at_least_three`, `greedy_three_bin_pack` ($24\,696\,ab \le M^3$), `two_large_primes_per_element` ($c \cdot u \cdot v$ with $1 \le c \le 6$), exact capacity table (`capTable`), **kernel `decide` verification of all $792$ cofactor multisets** (`cofactor_792_kernel_check`), and `cofactor_four_slots_verified` |
| [`Erdos708/FivePairing.lean`](Erdos708/FivePairing.lean) | 1,916 | **Kernel `decide` verification** that every partition of $7$ satisfies $\sum \text{pairsNeeded}(e_j) \ge 5$ (`partition_sum_ge_five`), collision-repair semantics `ValidPairingSteps` (`coverable_of_validPairingSteps`), `spanning_tree_pairing`, `connected_components_pairing`, and `five_pairs_and_four_slots_cover` |
| [`Erdos708/Main.lean`](Erdos708/Main.lean) | 226 | `FiniteCertificates` interface bundling the $6$ large-scale external search certificates, `seven_bound_large`, `hasPosUpperBound_seven_nine`, `hasUpperBound_seven_nine`, and `erdos_708_g7_eq_9` |

## Trust Boundary

The top-level theorem [`Erdos708.erdos_708_g7_eq_9`](Erdos708/Main.lean) proves

```lean
theorem erdos_708_g7_eq_9
    (hSmall : SmallOrderInputs) (hCert : FiniteCertificates) :
    HasUpperBound 7 9 ∧ ¬ HasUpperBound 7 8
```

Rather than introducing global axioms, every external assumption is passed explicitly as a hypothesis in two `Prop` structures:

1. **`SmallOrderInputs`** ([`SixBound.lean`](Erdos708/SixBound.lean)) — three historical small-order upper bounds:
   - `g3 : HasPosUpperBound 3 4`
   - `g4 : HasPosUpperBound 4 5`
   - `g5 : HasPosUpperBound 5 6`
   *(By contrast, $g_+(1) \le 1$, $g_+(2) \le 2$, $g(6) \le 8$, and $\neg g(7) \le 8$ are all proved internally in Lean 4.)*

2. **`FiniteCertificates`** ([`Main.lean`](Erdos708/Main.lean)) — the six large-scale finite search certificates deterministically reproduced and bit-exact verified by `python3 ../replay.py`:
   - `small_six_le_eight`: $n = 6$ cover across $9 \le M \le 512$ in $8$ positions (`finite/`).
   - `high_prime_group_elim`: $n = 7$, $M \ge 513$ when some prime $p > \lfloor M/9 \rfloor$ divides an element of $A$ (`finite/check_high_groups.cpp`).
   - `small_seven_le_nine`: $n = 7$ cover across $10 \le M \le 512$ in $9$ positions (`finite/`).
   - `gap_seven_le_nine`: $n = 7$, $513 \le M \le 12\,347$ with all prime divisors $\le \lfloor M/9 \rfloor$ (`gap/`).
   - `pair_three_bin_intermediate`: pair $3$-bin packing for $12\,348 \le M \le 24\,695$ when `largePrimeCount (a * b) ≤ 3` (`large/verify_pairs.cpp`).
   - `multigraph_five_pairs`: exhaustive labeled connected multigraph search for $1 \le e \le 7$ edges (`large/verify_multigraphs.py`).

Meanwhile, both finite checks embedded inside the $M \ge 12\,348$ analytic reduction — the **792-multiset cofactor capacity table** (`cofactor_792_kernel_check`) and the **partition sum bound for 7** (`partition_sum_ge_five`) — are verified directly inside Lean's kernel via `decide`.

## Building and Auditing

From a fresh clone (using Lean `v4.36.0` via `elan` and Mathlib's prebuilt cache):

```bash
cd formalization
lake exe cache get
lake build
```

You can verify axiom usage on the compiled library via:

```bash
lake env lean --stdin <<'EOF'
import Erdos708
#print axioms Erdos708.erdos_708_g7_eq_9
#print axioms Erdos708.cofactor_792_kernel_check
#print axioms Erdos708.partition_sum_ge_five
EOF
```

Expected output:
- `Erdos708.erdos_708_g7_eq_9` depends solely on `[propext, Classical.choice, Quot.sound]`.
- `Erdos708.cofactor_792_kernel_check` depends solely on `[propext]`.
- `Erdos708.partition_sum_ge_five` depends solely on `[propext, Quot.sound]`.
