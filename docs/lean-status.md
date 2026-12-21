# Lean 4 Verification Status

[Home](../README.md) · [Full catalogue](../CONTENTS.md) · [Verification guide](verification.md) · [Statement audit](STATEMENT_AUDIT.md)

All formalizations target `leanprover/lean4:v4.36.0` (pinned in [`lean-toolchain`](../lean-toolchain)), import only Lean 4 core `Init` (zero Mathlib or third-party dependencies), contain zero `sorry`, `admit`, custom `axiom`, or `unsafe` tokens, and pass `#print axioms` showing only standard Lean core axioms (`propext`, `Classical.choice`, `Quot.sound` as needed).

## Summary

| Track | Module | Status | Main Kernel-Checked Declarations | Checked Scope |
| :---: | :--- | :---: | :--- | :--- |
| **01** | [`DihedralShuffleDisproof.lean`](../01-dihedral-shuffle-squares/DihedralShuffleDisproof.lean) | ✅ | `dihedral_conjecture_false`, `minimal_counterexample_00011022` | Full infinite counterexample family $W_n$ for all $n \ge 4$ (`2n >= 8`) and minimal $n = 4$ counterexample |
| **02** | [`WisemanA382427.lean`](../02-oeis-a382427-a381717/WisemanA382427.lean) | ✅ | `wiseman_A382427_iff`, `wiseman_A381717_iff` | Complete iff characterization for all nonempty positive-integer lists via Pigeonhole merge (`pigeonhole_reduce`) and conflict-free interleaving (`interleave_blocks`) |
| **03** | [`HaslerLogCertificate.lean`](../03-oeis-a377090/HaslerLogCertificate.lean) | 🟡 | `exp13_lower_certificate`, `deviation_comparison` | Exact integer comparisons for the logarithmic threshold at the witness. C computes the sequence value and the exponential-series step is in prose. |
| **04** | [`WisemanA384890.lean`](../04-oeis-a384890/WisemanA384890.lean) | ✅ | `adjOnes_eq_popcount_and_shr`, `wiseman_A384890_no_run_len_4`, `witness_run_len_1_and_2`, `witness_run_len_3` | Exact bitwise popcount identity and complete proof that no constant run of length $\ge 4$ exists for any $n : \mathbb{N}$ |
| **05** | [`JohnstonEsymmM345.lean`](../05-mo476077-johnston/JohnstonEsymmM345.lean) | 🟡 | `identity_m3_e2`, `identity_m4_e2`, `identity_m4_e3`, `identity_m5_e2`, `identity_m5_e3`, `identity_m5_e4`, `m5_quadratic_pos` | Pure polynomial-ring identities proving the $m = 3, 4, 5$ cases without calculus; general $2 \le m \le n$ proved in [`PROOF.md`](../05-mo476077-johnston/PROOF.md) |
| **05** | [`JohnstonM3LowerBound.lean`](../05-mo476077-johnston/JohnstonM3LowerBound.lean) | 🟡 | `weightedSquares_identity`, `weightedSquares_nonneg`, `e2_lower_bound` | Rescaled $m=3$, $k=2$ lower bound for finite rational lists, including signed entries |
| **06** | [`BerlowStackSorting.lean`](../06-berlow-stack-sorting/BerlowStackSorting.lean) | ✅ | `s213_231_literal_eq`, `berlow_convergence_3n_minus_7`, `berlow_conjecture_5_1_213_231`, `s213_231_last_eq_head`, `cycle_S4`, `worst_case_S5` | Full end-to-end proof for all $n \ge 1$ and $T = \{213, 231\}$, proving exact equivalence between the literal pattern-avoiding stack (`has213or231`) and `min(S) < x < max(S)`, the $3n - 7$ convergence bound ($n \ge 3$), and periodic-point classification |
| **07** | [`WisemanA384350.lean`](../07-oeis-a384350/WisemanA384350.lean) | ✅ | `wiseman_A384350_iff`, `wiseman_A384350` | Subset-by-subset equivalence for disjoint strict partitions |
| **08** | [`WisemanA383093.lean`](../08-oeis-a383093/WisemanA383093.lean) | ✅ | `hasBlocks_iff_decomposition`, `a383093_zero`, `block_partition_bijection`, `wiseman_A383093_mobius` | Common-sum block decomposition and Möbius identity |
| **09** | [`ShuffleAntiSquares.lean`](../09-shuffle-antisquares/ShuffleAntiSquares.lean) | ✅ | `grytczuk_conjecture_1_true` | Complete end-to-end proof that `W(n - 12)` has length $2n$, `12` ones, and is a shuffle anti-square for every $n \ge 12$, checking all `568` Farkas duals in the Lean kernel (`t0_ok`..`t11_ok`) |
| **10** | [`BerlowMaxStart.lean`](../10-berlow-stack-sorting-132-213/BerlowMaxStart.lean) | 🟡 | `sort_literal_eq`, `sort_perm`, `sort_last_eq_head`, `sort_max_start` | Literal stack-rule equivalence, permutation preservation, bottom-letter invariant, and largest-first decomposition for all sizes. Orbit descent and low-period exclusion are in prose. |
| **11** | [`TwoColumnIdentity.lean`](../11-mo475478-stanley-bivariate/TwoColumnIdentity.lean) | 🟡 | `binomial_balance` | Cross-multiplied binomial and factorial cancellation for the width-two formula |
| **11** | [`ExtremeRankFactor.lean`](../11-mo475478-stanley-bivariate/ExtremeRankFactor.lean) | 🟡 | `trace_recurrence`, `trace_power`, `bessel_trace_det`, `bessel_trace_nonneg`, `width_three_trace_identities`, `width_three_factor` | Arbitrary-order $2\times2$ matrix trace identities and nonnegativity at nonnegative integer parameters, plus the width-three Bessel norm after clearing its Laurent denominator |
| **11** | [`WidthThreeSupport.lean`](../11-mo475478-stanley-bivariate/WidthThreeSupport.lean) | 🟡 | `coeff_pos_iff`, `besselProduct_nonnegative`, `besselProduct_pos_iff_unit_weights` | Finite coefficientwise nonnegativity and weight-independent support for the denominator-cleared width-three norm |
| **12** | [`PhanFiniteBlocks.lean`](../12-mo507835-phan-lattice/PhanFiniteBlocks.lean) | 🟡 | `square_residue`, `residue_square_hit`, `finite_block_decomposition`, `residue_block_totals`, `fiber_counts`, `density_exceeds_threshold`, `degree_wedge_bound` | Eight-residue square check, arbitrary finite interval decomposition, exact fiber counts and threshold comparison, and the local degree-five wedge inequality |
| **13** | [`DiagonalGrid.lean`](../13-oeis-a403080-diagonal-grid/DiagonalGrid.lean) | ✅ | `A403080.maximum`, `A403080.uniform`, `A403080.penultimate` | Full counts of perfect matchings at the two highest levels and for prescribed marks on one odd line. Includes parity, bounds, attainment and the bijections with ordered edge lists. |

The accompanying proofs give the analytic Bessel-product argument and the transfer from one-dimensional fibers to Phan's finite boxes.

## New theorem signatures

```lean
HaslerLogCertificate.exp13_lower_certificate :
  370315 * factorial 17 < taylorNumerator 13 17
HaslerLogCertificate.deviation_comparison :
  4 * 13 < 2 * 185183 - 370313

JohnstonM3.weightedSquares_nonneg (ys : List Rat) (hle : ∀ y ∈ ys, y ≤ 1) :
  0 ≤ weightedSquares ys
JohnstonM3.weightedSquares_identity (ys : List Rat) :
  weightedSquares ys =
    elementary 1 ys ^ 2 - 2 * elementary 2 ys -
    (elementary 1 ys ^ 3 - 3 * elementary 1 ys * elementary 2 ys + 3 * elementary 3 ys)
JohnstonM3.e2_lower_bound (ys : List Rat) (hle : ∀ y ∈ ys, y ≤ 1)
    (hsum : elementary 1 ys = 2) (he3 : 0 ≤ elementary 3 ys) :
  1 ≤ elementary 2 ys

Berlow132213.literal_push_test (x : Nat) (stack : List Nat)
    (h : containsForbidden stack = false) :
  containsForbidden (x :: stack) = blocked x stack
Berlow132213.sort_literal_eq (xs : List Nat) : run literalTest xs [] = sort xs
Berlow132213.sort_perm (xs : List Nat) : (sort xs).Perm xs
Berlow132213.sort_last_eq_head (x : Nat) (xs : List Nat) :
  (sort (x :: xs)).getLast? = some x
Berlow132213.sort_max_start (b : Nat) (xs : List Nat) (h : ∀ y ∈ xs, y < b) :
  sort (b :: xs) = classical xs ++ [b]

StanleyWidthThree.coeff_pos_iff (p : Polynomial n) (a : Exponent n) (hp : Nonnegative p) :
  0 < coeff a p ↔ ∃ c, (a, c) ∈ p ∧ 0 < c
StanleyWidthThree.besselProduct_nonnegative (weights : List Int) (a : Exponent 7)
    (hw : ∀ rho ∈ weights, 0 ≤ rho) :
  0 ≤ coeff a (besselProduct weights)
StanleyWidthThree.besselProduct_pos_iff_unit_weights (weights : List Int)
    (hw : ∀ rho ∈ weights, 0 < rho) (a : Exponent 7) :
  0 < coeff a (besselProduct weights) ↔
    0 < coeff a (besselProduct (List.replicate weights.length 1))

namespace A403080
maximum (n : Nat) : Entry n (n*(n-1)) (M n)
uniform (n i h : Nat) (xs : List Nat) (hi : i < 2*n)
    (hl : xs.length = 2*h+1) (ha : Admissible (width n (2*i+1)) xs) :
    Counts (fun b : Board n => b.PrescribedMarks i xs) (4^h * M n / rankAt n i)
penultimate (n : Nat) (hn : 2 ≤ n) :
    Entry n (n*(n-1)-1) (2*n*(n-1)*(2*n+5) * M n / 9)
end A403080
```

In Track 13, `Entry n k c` counts matchings with exactly $2k$ diagonal edges. The cross-multiplied identities `uniform_exact` and `penultimate_exact` establish that both divisions are exact. All ten Track 13 reports use only `propext`, `Classical.choice` and `Quot.sound`.

`#print axioms` reports no dependencies for the two Track 03 declarations. In Track 10, the literal-rule and permutation declarations use only `propext`, the last-letter invariant also uses `Quot.sound`, and the largest-first theorem uses all three standard axioms. The listed Track 05 and Track 11 additions use `propext`, `Classical.choice`, and `Quot.sound`.
