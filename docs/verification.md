# Verification Guide

[Home](../README.md) · [Full catalogue](../CONTENTS.md) · [Lean status](lean-status.md) · [Statement audit](STATEMENT_AUDIT.md)

Every resolution and computational claim in this repository can be reproduced from a single script in the repository root.

## Prerequisites

- **Lean 4:** `leanprover/lean4:v4.36.0` (automatically selected by [`lean-toolchain`](../lean-toolchain) if `elan` is installed). Zero external libraries or Mathlib downloads are required; every `.lean` file imports only Lean 4 core `Init`.
- **Python:** Python 3.10+ using the standard library only (no `pip` packages required for `verify_all.sh`).
- **C / C++:** `clang` and `clang++` with C++20 and pthreads support.

## Full Suite

```bash
bash verify_all.sh
```

`verify_all.sh` runs five sequential stages and exits non-zero if any step fails:
1. Scans all 16 `.lean` files for `sorry`, `admit`, `axiom`, or `unsafe`.
2. Scans all source and Markdown files across the repository for forbidden U+2014 em dashes.
3. Kernel-compiles all 16 Lean 4 files and permits only `propext`, `Classical.choice`, and `Quot.sound` in the `#print axioms` reports.
4. Executes the Python verification commands in `verify_all.sh`, including Berlow exhaustion through size 13, the width-four layer recurrence and cone certificates and the dimension-five lattice witness.
5. Compiles with warnings-as-errors (`clang -O3 -Wall -Wextra -Werror`) / C++20 (`clang++ -O3 -std=c++20 -pthread -march=native`) and runs the two C/C++ verifiers in a temporary build directory.

## Per-Track Verification Scope

| Track | Command | Verified Scope |
| :---: | :--- | :--- |
| **01** | `lean 01-dihedral-shuffle-squares/DihedralShuffleDisproof.lean && python3 01-dihedral-shuffle-squares/verify_dihedral.py` | Lean proof for all $n \ge 4$; exhaustive $n = 3$ (`90` words) and $n = 4$ (`1260` words, `48` failures, 1 canonical orbit) |
| **02** | `lean 02-oeis-a382427-a381717/WisemanA382427.lean && python3 02-oeis-a382427-a381717/verify_a382427.py` | Full Lean iff theorems; exhaustive partition check for $n = 0 \dots 22$ matching live OEIS |
| **03** | `lean 03-oeis-a377090/HaslerLogCertificate.lean && clang -O3 -Wall -Wextra -Werror 03-oeis-a377090/verify_a377090.c -lm -o /tmp/verify_a377090 && /tmp/verify_a377090` | Lean integer comparison at the witness; OEIS `a(0..39)` and Hasler record cross-check, then full sweep to $n = 10^7$ finding `361` violations |
| **04** | `lean 04-oeis-a384890/WisemanA384890.lean && python3 04-oeis-a384890/verify_a384890.py` | Full Lean proof + popcount check ($n \le 20{,}000$), 87 OEIS terms, and run-length scan ($n \le 10^6$) |
| **05** | `lean 05-mo476077-johnston/JohnstonEsymmM345.lean && lean 05-mo476077-johnston/JohnstonM3LowerBound.lean && python3 05-mo476077-johnston/python/verify_mo476077.py --self-test && python3 05-mo476077-johnston/python/verify_identities_m345.py` | Lean rational $m=3$ lower bound and ring certificates ($m = 3, 4, 5$); exact rational verifier + cubic perturbation test ($m = 3 \dots 8$); C++20 block search (`--blocks 3 12`) |
| **06** | `lean 06-berlow-stack-sorting/BerlowStackSorting.lean && python3 06-berlow-stack-sorting/verify_berlow.py` | Full end-to-end Lean 4 formalization of Berlow Conj. 5.1 / Zhang Conj. 4.2 + $3n - 7$ bound ($T = \{213, 231\}$); exhaustive $S_3 \dots S_7$ Python check |
| **07** | `python3 07-oeis-a384350/verify_a384350.py` | Exhaustive subset-by-subset verification for $n = 0 \dots 11$ matching live OEIS A384350 |
| **08** | `python3 08-oeis-a383093/verify_a383093.py` | Exact Möbius identity verification for $n = 0 \dots 24$ matching live OEIS A383093 and A323774 |
| **09** | `lean 09-shuffle-antisquares/ShuffleAntiSquares.lean && python3 09-shuffle-antisquares/verify_antisquares.py` | Full Lean end-to-end proof (`grytczuk_conjecture_1_true` for $n \ge 12$, `568` Farkas duals); DP check ($n = 12 \dots 45$) + brute-force oracle ($2m \le 10$) |
| **10** | `lean 10-berlow-stack-sorting-132-213/BerlowMaxStart.lean && python3 10-berlow-stack-sorting-132-213/verify_berlow_132_213.py --through 13` | Lean largest-first reduction; literal triple-check dynamics on $S_1 \dots S_7$; reduced orbit exhaustion through $n = 13$ (`4,803,696` states at $n = 13$) |
| **11** | [Track commands](../11-mo475478-stanley-bivariate/README.md) | Lean two-column identity and finite Bessel factor support, exact width-four scan through degree 18, and the unmarked and one-two cone certificates |
| **12** | [Track commands](../12-mo507835-phan-lattice/README.md) | Exact $n=4$ parity construction, dimension-five residue witness and independent coordinate torus check, and Lean finite-block decomposition |
| **13** | [Track commands](../13-oeis-a403080-diagonal-grid/README.md#run-verification) | Lean proofs of the maximum, uniform and penultimate counts. Python checks OEIS rows through $n=3$, maximum-count backtracking through $n=5$, Lemma 3 through $n=15$, full polynomials through $n=6$ and all three-mark patterns through $n=12$. |
| **14** | `python3 14-zhang-123-132-stack-sorting/verify_zhang_123_132.py` | Strict semiconjugacy on all of $S_1 \dots S_7$, counterexamples to literal edge cases, and exhaustive verification of all bijections and structural lemmas through $n = 10$ |
| **15** | `python3 15-oeis-a402716-graph-polynomial/verify_a402716.py` | All $97{,}094$ finite pair inequalities, all $10$ whiskered core enumerations (order $\le 7$), all $3$ cut-branch enumerations, and direct vs Möbius coefficient agreement through $n = 20$ |
| **16** | `python3 16-mo325899-clifford-stanley/verify_mo325899.py --quick` and `python3 16-mo325899-clifford-stanley/verify_lifting.py` | Exact checks and direct null vectors through 16. Use `verify_lifting.py --through 36` for the truncated ranks through 36. See the [proof](../16-mo325899-clifford-stanley/PROOF.md) for the all-degree upper bound. |
