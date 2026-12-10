# Solved Conjectures in Combinatorics, Algebra & Number Theory

[![Verify Proofs and Scripts](https://github.com/aarushvan/math-conjectures/actions/workflows/verify.yml/badge.svg)](https://github.com/aarushvan/math-conjectures/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Mathematical proofs, counterexamples, and partial results in combinatorics, symmetric functions, and number theory, paired with zero-dependency Lean 4 (`v4.36.0`) formalizations and reproducible exact verification scripts.

Authored by **Aarush Vankadari (`@aarushvan`)** and **Neon**.

[Full catalogue](CONTENTS.md) · [Verification](docs/verification.md) · [Lean status](docs/lean-status.md) · [Statement audit](docs/STATEMENT_AUDIT.md)

## Complete results

| # | Problem | Source | Verdict | Lean |
| ---: | :--- | :--- | :--- | :---: |
| **1.** | [Dihedral shuffle squares for ternary words](01-dihedral-shuffle-squares/) | [arXiv:2308.13882v2](https://arxiv.org/abs/2308.13882v2), Conj. 2 | Disproved ($2n \ge 8$) | ✅ |
| **2.** | [Constant-block vs. distinct run-sum partitions](02-oeis-a382427-a381717/) | [OEIS A382427](https://oeis.org/A382427) / [A381717](https://oeis.org/A381717) | Proved (all $n$) | ✅ |
| **3.** | [Prime-difference greedy deviation bound](03-oeis-a377090/) | [OEIS A377090](https://oeis.org/A377090) | Explicit bound disproved at $n = 370{,}313$ | 🟡 |
| **4.** | [Anti-run constant-run lengths](04-oeis-a384890/) | [OEIS A384890](https://oeis.org/A384890) | Proved (all $n$) | ✅ |
| **5.** | [Elementary symmetric polynomial lower bounds](05-mo476077-johnston/) | [MathOverflow #476077](https://mathoverflow.net/questions/476077/bounding-elementary-symmetric-polynomials-away-from-zero) | Proved ($2 \le m \le n$), including a Lean lower bound for rational $m=3$, $k=2$ | 🟡 |
| **6.** | [Periodic points of `{213, 231}`-avoiding stack sorting](06-berlow-stack-sorting/) | [arXiv:2008.01164v2](https://arxiv.org/abs/2008.01164), Conj. 5.1 | Proved (all $n \ge 1$) | ✅ |
| **7.** | [Disjoint strict-partition families](07-oeis-a384350/) | [OEIS A384350](https://oeis.org/A384350) | Proved (all $n$) | ✅ |
| **8.** | [Common-sum block partitions Möbius identity](08-oeis-a383093/) | [OEIS A383093](https://oeis.org/A383093) / [A323774](https://oeis.org/A323774) | Proved (all $n \ge 1$) | ✅ |
| **9.** | [Binary shuffle anti-squares](09-shuffle-antisquares/) | [arXiv:2308.13882v2](https://arxiv.org/abs/2308.13882v2), Conj. 1 | Proved (all $n \ge 12$) | ✅ |
| **13.** | [Maximum-diagonal matchings on the $2n \times 2n$ diagonal grid](13-oeis-a403080-diagonal-grid/) | [OEIS A403080](https://oeis.org/A403080) | Proved (all $n \ge 1$) | ⬜ |
| **14.** | [Minimally-sorted and $t$-stack-sortable permutations under $s_{123, 132}$](14-zhang-123-132-stack-sorting/) | [arXiv:2405.01854](https://arxiv.org/abs/2405.01854), Conj. 4.3, 4.4, 4.5 | Conj. 4.4 proved (all $n \ge 1$); Conj. 4.3 proved ($n \ge 5$, counterexamples at $n = 3, 4$); Conj. 4.5 index shift disproved and intended $n+2$ vs $n$ form proved (all $t \ge 1, n \ge 2t+1$) | ⬜ |
| **15.** | [Minimum nonzero terms in $1 - \prod_{uv}(1 - x_u x_v)$ over connected graphs](15-oeis-a402716-graph-polynomial/) | [OEIS A402716](https://oeis.org/A402716) | Proved (all $n \ge 1$) | ⬜ |

Numbers (`1.` to `16.`) are sequential catalogue indices matching repository directory order (`01-` to `16-`), not importance rankings.

- ✅ Fully Lean-verified (end-to-end theorem proved in zero-dependency Lean `v4.36.0` core; zero `sorry`, zero custom axioms).
- 🟡 Partially Lean-verified (core lemma or algebraic case formalized in Lean `v4.36.0` core, with the further scope in the linked proof and verifiers).
- ⬜ No Lean verification (line-by-line audited proof or disproof with reproducible Python or C verifier).

## Further results and reductions

| # | Problem | Source | Verified scope | Lean |
| ---: | :--- | :--- | :--- | :---: |
| **10.** | [Periodic points of `{132, 213}`-avoiding stack sorting](10-berlow-stack-sorting-132-213/) | [arXiv:2008.01164v2](https://arxiv.org/abs/2008.01164), Conj. 5.1 | First-return reduction and exclusion of nonmonotone least periods $1$ to $3$ for all $n$. Exact exhaustion through $n = 13$. Lean checks the largest-first decomposition. Open for $n \ge 14$, least period $\ge 4$ | 🟡 |
| **11.** | [Stanley bivariate monomial positivity](11-mo475478-stanley-bivariate/) | [MathOverflow #475478](https://mathoverflow.net/questions/475478) / [arXiv:2511.08969](https://arxiv.org/html/2511.08969#S5), Conj. 5.2 | Dominance vanishing, principal slice, **all width $\le 3$ $(3^T, 2^A, 1^B)$**, all hooks $(a, 1^k)$, arbitrary-width extreme ranks $\{1, n-1, n\}$, and [width-4 at-most-one-two and boundary slices](11-mo475478-stanley-bivariate/ONE_TWO_PROOF.md) proved in every degree. The [maximal-part layer recurrence](11-mo475478-stanley-bivariate/WIDTH_FOUR_AND_EXTREME_RANKS_PROOF.md#6-all-maximal-part-layers-from-products-in-one-fewer-marker) gives exact signed formulas for every width-four coefficient. Lean checks the [finite width-three Bessel support reduction](11-mo475478-stanley-bivariate/WidthThreeSupport.lean). General width-four interior positivity remains open | 🟡 |
| **12.** | [Phan three-layer lattice C₄-free density](12-mo507835-phan-lattice/) | [MathOverflow #507835](https://mathoverflow.net/questions/507835) | Stronger bound holds for $n = 2, 3, 4$ and is [false for $n=5$](12-mo507835-phan-lattice/N5_COUNTEREXAMPLE.md) by a density-$29/40$ construction. The $n=5$ maximum asymptotic density is at most $11/15$. [Lean](12-mo507835-phan-lattice/PhanFiniteBlocks.lean) checks the residues and finite blocks | 🟡 |
| **16.** | [Clifford-Stanley $R - D$ transition-matrix nullity vs OEIS A129528](16-mo325899-clifford-stanley/) | [MathOverflow #325899](https://mathoverflow.net/questions/325899) / [OEIS A129528](https://oeis.org/A129528) | Exact equality $d(n) = \mathrm{A129528}(n)$ proved computationally over $\mathbb{Q}$ through $n = 30$; proved upper bound $d(n) \le \mathrm{A129528}(n)$ through $n = 38$; normal-form reduction to the derivation $D(C) = C^2 + C^3$ and bigraded MacMahon $q$-Catalan degeneration $D_0(C) = C^2$ (checked layer-by-layer through $n = 26$) | ⬜ |

## Layout

- `01-.../` to `09-.../`, `13-.../` to `15-.../`: complete proofs and counterexamples (`PROOF.md` or `DISPROOF.md`, `.lean` formalizations where present, and `.py` / `.c` / `.cpp` verifiers).
- `10-.../` to `12-.../`, `16-.../`: verified partial theorems, structural reductions, and computational searches (`PARTIAL_PROOF.md` or `NOTES.md`, verifiers, and GPU notebook).
- `docs/`: [verification guide](docs/verification.md), [Lean verification status](docs/lean-status.md), and [statement faithfulness audit](docs/STATEMENT_AUDIT.md).
- `verify_all.sh` and `lean-toolchain`: pinned `leanprover/lean4:v4.36.0` and one-command full verification runner.

## Verification

```mermaid
flowchart LR
    Src["Conjecture Source (arXiv / OEIS / MathOverflow)"] --> Track["Track Directory (01-16)"]
    Track --> Lean["Lean 4 v4.36.0 Core (0 sorry, 0 custom axioms)"]
    Track --> Exact["Exact Verifiers (Python / C / C++20)"]
    Lean --> CI["verify_all.sh + GitHub Actions CI"]
    Exact --> CI
```

Requires Lean `leanprover/lean4:v4.36.0` (managed automatically by `elan` via `lean-toolchain`; zero Mathlib downloads), Python 3.10+ (standard library only), and `clang` / `clang++`.

Run the full verification suite:

```bash
bash verify_all.sh
```

Or verify a single track directly without running the whole suite:

```bash
# Track 01: Lean 4 disproof (all n >= 4) + exhaustive Python check
lean 01-dihedral-shuffle-squares/DihedralShuffleDisproof.lean && \
  python3 01-dihedral-shuffle-squares/verify_dihedral.py

# Track 09: Binary shuffle anti-squares (all n >= 12, 568 Farkas duals)
lean 09-shuffle-antisquares/ShuffleAntiSquares.lean && \
  python3 09-shuffle-antisquares/verify_antisquares.py
```

See [the verification guide](docs/verification.md) for per-track commands and [the Lean status ledger](docs/lean-status.md) for every formal theorem signature and axiom check.

## Methodology and Statement Faithfulness

- **Human-AI workflow:** Aarush Vankadari directs conjecture selection, reviews every mathematical argument and boundary condition, and maintains the repository. **Neon** assists with proof discovery, Lean 4 formalization, and verifier engineering.
- **Independent verification:** Every `.lean` proof compiles standalone against Lean `v4.36.0` core `Init` (zero Mathlib) and runs `#print axioms` in CI to ensure zero `sorryAx` or custom axioms, while every computational track includes an independent exact Python or C/C++ verifier.
- **Statement faithfulness:** [docs/STATEMENT_AUDIT.md](docs/STATEMENT_AUDIT.md) maps each original arXiv, MathOverflow, or OEIS problem statement verbatim to the formalized Lean 4 definitions and theorems, explicitly noting any partial-track scope boundaries (`🟡`).

## License

Code, Lean 4 formalizations, verification scripts, and workflows are licensed under the [MIT License](LICENSE). Mathematical exposition and proof notes (`*.md`) are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

<details>
<summary>Citation and sources</summary>

If you use or cite this collection, please credit **Aarush Vankadari (`@aarushvan`)** and **Neon**, and cite the original conjecture source separately (see [`CONTENTS.md`](CONTENTS.md#primary-sources) and [`CITATION.cff`](CITATION.cff)).

Suggested BibTeX:

```bibtex
@misc{vankadari2026mathconjectures,
  author       = {Vankadari, Aarush and {Neon}},
  title        = {Solved Conjectures in Combinatorics, Algebra & Number Theory},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/aarushvan/math-conjectures},
  note         = {Proofs, counterexamples, zero-dependency Lean 4 formalizations, and reproducible verifiers}
}
```

</details>
