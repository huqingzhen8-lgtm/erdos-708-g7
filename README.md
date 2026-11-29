# Exact Determination of $g(7) = 9$ for Erdős Problem #708

Complete computer-assisted proof, partial **Lean 4 formalization**, and reproducible zero-floating-point certificates establishing **$g(7) = 9$** for [Erdős Problem #708](https://www.erdosproblems.com/708) (the Erdős–Surányi interval product problem).

> **Verification Scope:** The top-level Lean theorem `Erdos708.erdos_708_g7_eq_9` verifies all analytic reductions, the $g(7) \ge 9$ five-digit witness, and two finite kernel checks (`792` cofactor multisets and partitions of `7`), **conditional on** two explicit hypotheses: `SmallOrderInputs` ($g(3)\le 4, g(4)\le 5, g(5)\le 6$) and `FiniteCertificates` (the six large-scale C++17/Python enumerations reproduced bit-for-bit by `replay.py`).

## Problem Statement

For $n \ge 1$, let $A \subset \mathbb{Z}_{\ge 2}$ be a set of $n$ distinct integers with maximum $M = \max A$. For any interval $I$ of $M$ consecutive integers, define $\tau(A, I)$ as the smallest size of a subset $B \subseteq I$ such that
$$\prod_{a \in A} a \;\Big|\; \prod_{b \in B} b,$$
and define $g(n) := \sup \tau(A, I)$ over all valid $A$ and $I$. Intervals containing $0$ are trivially covered by $\{0\}$, and negative intervals reduce to positive intervals by negation. Following the standard convention on [Erdős Problems #708](https://www.erdosproblems.com/708), $|B| \le g(n)$ means *at most* $g(n)$ positions (literally requiring exact equality fails on $A = \{2, \dots, 8\}$ over an interval of length $8$).

## Main Result: $g(7) = 9$

Every valid seven-element set $A \subset \mathbb{Z}_{\ge 2}$ and every interval $I$ of length $M = \max A$ admits a product-covering subset $B \subseteq I$ of size at most $9$, and an explicit small witness rules out $8$:

1. **Tightness ($g(7) \ge 9$ via a $5$-digit witness):**
   Take
   $$A = \{34, 221, 289, 299, 323, 391, 437\}, \qquad I = [96361, 96797] \cap \mathbb{Z},$$
   with $M = 437$ and target product $2 \cdot 13^2 \cdot 17^6 \cdot 19^2 \cdot 23^3$. Centered at $T = 96577 = 13 \cdot 17 \cdot 19 \cdot 23$, every other element of $I$ lies within distance $220 < 13 \cdot 17$, while $96526 = 334 \cdot 17^2$ is the unique multiple of $17^2$ in $I$ and no multiple of $23^2$ lies in $I$. Selecting $T$ still forces $1 + 4 + 1 + 2 = 8$ disjoint additional elements ($9$ total), omitting $T$ forces $10$, and $\{T + x : x \in \{0, 13, 19, -23, 23, -51, -17, 17, 34\}\}$ is an explicit $9$-element cover. (By comparison, [Bergström (2026), Proposition 4](https://doi.org/10.5281/zenodo.24366897) constructs a lower-bound witness at $M = 3233$ inside a $20$-digit interval.)

2. **Upper bound ($g(7) \le 9$) across all $M \ge 8$:**
   Using only the external small-order upper bounds $g(1) \le 1, \ldots, g(5) \le 6$ (exact values known in [J. Tripodo](https://hexagonmath.org/2611.00694v1)), the manuscript first proves the global six-modulus bound **$g(6) \le 8$** internally (combining exhaustive verification for $M \le 512$ with a self-contained analytic argument for $M \ge 513$), and then closes all seven-modulus inputs across three regimes:

| Range of $M = \max A$ | Proof & Verification Method | Key Certified Counts | Module |
|---|---|---|---|
| $M \le 512$ | Exhaustive upward-closed search + per-prime valuations, cumulative-GCD DP, general factorizations, and CRT shift scanning | `5,965` sets / `1` CRT (`514,800`) for $n=6$; `7,886,270` sets / `22` CRT (`10,810,800`) for $n=7$ | [`finite/`](finite/) |
| $513 \le M \le 12\,347$ | High-prime elimination ($p > M/9$) + descending 3-bin incompatibility clique search ($a > M/7$, $\le 4$ large primes) + 5 resolution strategies | `11,835` maxima (`4,290` eligible), `183,795,332` leaves, `6,957,902` deduplicated targets (`15,358` explicit terminal certificates) | [`gap/`](gap/) |
| $M \ge 12\,348$ | Analytic greedy packing ($M \ge 24\,696$) + finite pair certificate ($12\,348 \le M \le 24\,695$) + five-pair multigraph lemma + 4-slot tail cofactor packing | `44,408,626` + `6,249,278` pair checks (`0` failures); `792` cofactor multisets; `91,502` labeled connected multigraphs (`1..7` edges) | [`large/`](large/) |

## Repository Contents

- [`paper/Erdos708_g7_Proof.pdf`](paper/Erdos708_g7_Proof.pdf) — Complete 16-page standalone English manuscript with full proofs, tables, certificate summaries, Lean 4 trust boundary, and SHA-256 verification digests.
- [`paper/erdos708_g7_proof.tex`](paper/erdos708_g7_proof.tex) — Portable LaTeX source (`article` class; compiles cleanly with zero warnings under `tectonic` or `pdflatex`).
- [`formalization/`](formalization/) — Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`) formalization (`8` files, `5,060` lines; zero `sorry`/`admit`/`native_decide`/custom axioms; see [`formalization/README.md`](formalization/README.md)).
- [`replay.py`](replay.py) — End-to-end single-command driver rebuilding and verifying every component and bit-exact certificate archive.
- [`finite/`](finite/) — High-prime group checker ($p > M/9$, $254$ cofactor sets, $42\,167$ phases, $2\,237\,536$ overlaps) and complete $M \le 512$ verification for $n=6$ and $n=7$ ([`finite/README.md`](finite/README.md)).
- [`gap/`](gap/) — Intermediate clique enumerator ($513 \le M \le 12\,347$), per-$M$ statistics (`counts.csv`), explicit cumulative-GCD terminal certificates (`terminal_certificates.tsv.gz`), and independent arbitrary-precision verifier ([`gap/README.md`](gap/README.md)).
- [`large/`](large/) — Finite certificates closing the structural $M \ge 12\,348$ reduction (`verify_pairs.cpp`, `verify_cofactors.py`, `verify_multigraphs.py`).
- [`LICENSE`](LICENSE) — MIT License.

## Reproducing All Proofs & Certificates

Requires **Python 3.9+** (standard library only) and a **C++17 compiler** supporting 128-bit unsigned integers (`unsigned __int128`, e.g., Clang or GCC; set `CXX` if not default `c++`). Re-execution is completely deterministic, uses zero floating-point arithmetic, and makes no network requests (typically finishes in ~1–2 minutes on 4 cores):

```bash
python3 replay.py
```

Key verified output lines from `python3 replay.py`:

```text
explicit lower-bound instance verified
High-prime group check: h=8 configs=254 phases=42167 overlaps=2237536 fails=0
n=6, bound=8, M<=512, maxima_enumerated=504, sets=5965, factor_tests=2, group_rescues=0, CRT_cases=1, largest_period=514800
n=7, bound=9, M<=512, maxima_enumerated=503, sets=7886270, factor_tests=1754, group_rescues=12, CRT_cases=22, largest_period=10810800
7 inputs: 792 coefficient multisets passed at M=12348
distinct pairs screened by inequality: 44408626; exact three-bin checks: 6249278
...
513..2000 passed, 14811 explicit terminal certificates
2001..4500 passed, 541 explicit terminal certificates
4501..8000 passed, 6 explicit terminal certificates
8001..12347 passed, 0 explicit terminal certificates
...
counts_sha256 3a4d1d3595a0a2ec1d9ed476143a6e006679f706924896278a14332bf2b496a7
terminal_text_sha256 6ba37827b31354e9709854a3729cc115369a21a928cc06efaddab45e31f51b59
all checks passed
```

`replay.py` also verifies that the regenerated [`finite/result512.txt`](finite/result512.txt), [`gap/counts.csv`](gap/counts.csv), and decompressed [`gap/terminal_certificates.tsv.gz`](gap/terminal_certificates.tsv.gz) match the archived artifacts bit-for-bit and exits non-zero on any discrepancy.

## Lean 4 Formalization

All analytic reductions, small-witness checks, and two finite combinatorial checks have been formalized in **Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`)** under [`formalization/`](formalization/) (`8` Lean files, `5,060` lines total, `0` `sorry`/`admit`/`native_decide`/custom `axiom` declarations):

- **Core definitions & small cases ([`Basic.lean`](formalization/Erdos708/Basic.lean), [`Tools.lean`](formalization/Erdos708/Tools.lean)):** `PosInterval`/`IntInterval` reduction (`hasUpperBound_of_hasPosUpperBound`), factorial budget bound (`coverable_of_le_budget`), cumulative-GCD extension (`coverable_mul_of_gcd_le`, `coverable_mul_list`, `coverable_of_slot_seq`), the manuscript's `M = 516` example (`example_M516_coverable`), and internal proofs of $g_+(1) \le 1$ and $g_+(2) \le 2$.
- **Lower bound ([`LowerBound.lean`](formalization/Erdos708/LowerBound.lean)):** Full machine check of the $5$-digit counterexample (`witness_not_coverable_8`, `witness_coverable_9`, `not_hasUpperBound_7_8`, `exact_equality_impossible`).
- **Global $g(6) \le 8$ ([`SixBound.lean`](formalization/Erdos708/SixBound.lean)):** Analytic proof of `six_bound_large` for all $M \ge 513$ and global `hasUpperBound_six_eight`, parameterized only by `SmallOrderInputs` ($g_+(3) \le 4, g_+(4) \le 5, g_+(5) \le 6$).
- **Large-$M$ reduction & kernel checks ([`LargeReduction.lean`](formalization/Erdos708/LargeReduction.lean), [`FivePairing.lean`](formalization/Erdos708/FivePairing.lean), [`Main.lean`](formalization/Erdos708/Main.lean)):** `greedy_three_bin_pack` ($24\,696\,ab \le M^3$), `two_large_primes_per_element`, Lean kernel `decide` verification of **all $792$ cofactor multisets** (`cofactor_792_kernel_check`, yielding `cofactor_four_slots_verified`) and **all integer partitions of $7$** (`partition_sum_ge_five`), `coverable_of_validPairingSteps`, `five_pairs_and_four_slots_cover`, and the main assembly theorem `Erdos708.erdos_708_g7_eq_9`.

The exported theorem `Erdos708.erdos_708_g7_eq_9` passes `#print axioms` using strictly Lean's standard core axioms `[propext, Classical.choice, Quot.sound]` and explicitly takes `SmallOrderInputs` (the three literature bounds) and `FiniteCertificates` (the six large-scale finite C++/Python searches reproduced by `replay.py`) as hypotheses. To build locally on a fresh clone:

```bash
cd formalization
lake exe cache get
lake build
```

## Building the Paper from Source

```bash
cd paper
tectonic erdos708_g7_proof.tex
# or: pdflatex erdos708_g7_proof.tex && pdflatex erdos708_g7_proof.tex
```

## References

- T. F. Bloom, *Erdős Problem #708*, https://www.erdosproblems.com/708 (originally posed in P. Erdős and J. Surányi, *Megjegyzések egy versenyfeladathoz*, Matematikai Lapok **10** (1959), 39–48)
- J. Tripodo, *Sharp finite cases of the Erdős–Surányi interval-product problem: g(4) = 5 and g(5) = 6*, https://hexagonmath.org/2611.00694v1
- H. Chen, *Explicit upper bounds for the Erdős–Surányi function g(n)*, https://doi.org/10.5281/zenodo.22267395
- C. Bergström, *Exact Small-$n$ Values ($g(4) = 5, g(5) = 6, g(6) = 8$) and Constructive Lower Bounds ($g(7) \ge 9, g(8) \ge 11$) for Erdős Problem 708*, Zenodo Preprint (November 2026), https://doi.org/10.5281/zenodo.24366897

## Acknowledgments and AI Disclosure

This repository was initiated, curated, and released by **Qingzhen Hu**. The proof architecture, C++17 and Python verification programs, Lean 4 formalization, certificate generation, and English exposition were developed with AI assistance. All mathematical reductions can be verified line by line from [`paper/Erdos708_g7_Proof.pdf`](paper/Erdos708_g7_Proof.pdf) and machine-checked in [`formalization/`](formalization/), and every finite search and explicit certificate is independently reproducible without floating-point arithmetic via `replay.py`. This preprint and verification bundle have not yet undergone independent third-party peer review.
