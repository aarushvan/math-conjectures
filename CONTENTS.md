# Mathematical Conjectures: Catalogue of Results

[Home](README.md) · [Verification](docs/verification.md) · [Lean status](docs/lean-status.md) · [Statement audit](docs/STATEMENT_AUDIT.md)

Numbers `01.` through `12.` index repository folders sequentially. Sections separate complete resolutions (`01.` to `09.`) from further results and reductions (`10.` to `12.`).

---

## Complete resolutions (`01` to `09`)

### 01. Dihedral shuffle squares for ternary words ✅
- **Source:** J. Grytczuk, B. Pawlik, and M. Pleszczynski, *Variations on shuffle squares* ([arXiv:2308.13882v2](https://arxiv.org/abs/2308.13882v2), Section 2.3, Conjecture 2).
- **Verdict:** False for every even length $2n \ge 8$ ($n \ge 4$).
- **Result:** The explicit family $W_n = \mathtt{0}^{2n-5}\mathtt{11022}$ ($n \ge 4$) consists of even ternary words that cannot partition into two dihedrally similar length-$n$ subwords: balanced counts force $\{U, V\} = \{\mathtt{0}^{n-2}\mathtt{12}, \mathtt{0}^{n-3}\mathtt{102}\}$, whose cyclic adjacent-$\mathtt{00}$ counts $n - 3 \ne n - 4$ disagree under every rotation or reflection in $D_n$. Exhaustive search confirms `0` counterexamples at $n = 3$ (`90` words) and `48` counterexamples at $n = 4$ (`1260` words, forming one $S_3 \times D_8$ orbit of `00011022`).
- **Package:** [`01-dihedral-shuffle-squares/`](01-dihedral-shuffle-squares/) (`PROOF.md`, `DihedralShuffleDisproof.lean`, `verify_dihedral.py`).

### 02. Constant-block vs. distinct run-sum partitions ✅
- **Source:** Gus Wiseman, [OEIS A382427](https://oeis.org/A382427) / [A381717](https://oeis.org/A381717) (2025).
- **Verdict:** True for all integer partitions.
- **Result:** A multiset partition $\lambda$ admits a constant-block decomposition with pairwise distinct sums iff $\lambda$ admits a permutation whose maximal constant runs have pairwise distinct sums. Taking a minimum-block decomposition of size $m$, merging the largest $v$-block with another $v$-block beats minimality unless $2k_v \le m + 1$ for every part value $v$, guaranteeing conflict-free interleaving. Checked exhaustively through $n = 22$.
- **Package:** [`02-oeis-a382427-a381717/`](02-oeis-a382427-a381717/) (`PROOF.md`, `WisemanA382427.lean`, `verify_a382427.py`).

### 03. Prime-difference greedy deviation bound 🟡
- **Source:** M. F. Hasler, [OEIS A377090](https://oeis.org/A377090) (Feb 2025).
- **Verdict:** The explicit bound fails at $n=370{,}313$.
- **Result:** The conjectured bound
  $$\bigl\lvert \lvert a(n)\rvert - n/2 \bigr\rvert < 2\ln(n+2)$$
  first fails at $n = 370{,}313$ with $a(370{,}313) = -185{,}183$ ($\lvert d(n)\rvert = 26.5 \ge 2\ln(370{,}315) \approx 25.644219$). Computation in C through $n = 10{,}000{,}000$ records `361` violations, peak ratio `1.309077` against $2\ln(n+2) \approx 29.028094$ at $n = 2{,}010{,}806$ ($a(n) = -1{,}005{,}441$, $\lvert d(n)\rvert = 38.0$), and peak deviation $\lvert d(n)\rvert = 39.0$ at $n = 4{,}652{,}436$ ($a(n) = 2{,}326{,}179$).
- **Package:** [`03-oeis-a377090/`](03-oeis-a377090/) (`DISPROOF.md`, `HaslerLogCertificate.lean`, `verify_a377090.c`). The Lean certificate checks the integer comparisons used for the logarithmic threshold at the C-computed witness.

### 04. Anti-run constant-run lengths ✅
- **Source:** Gus Wiseman, [OEIS A384890](https://oeis.org/A384890) (2025).
- **Verdict:** True (every constant run has length $1, 2,$ or $3$).
- **Result:** Using $a(n) = 1 + \operatorname{popcount}(n \mathbin{\&} \lfloor n/2\rfloor)$ for $n \ge 1$ ($a(0) = 0$), modulo-4 and modulo-8 carry recursions exclude any $4$ equal consecutive values while small $n$ realize lengths $1, 2,$ and $3$. Verified against all `87` published OEIS terms and through $n = 1{,}000{,}000$.
- **Package:** [`04-oeis-a384890/`](04-oeis-a384890/) (`PROOF.md`, `WisemanA384890.lean`, `verify_a384890.py`).

### 05. Elementary symmetric polynomial lower bounds 🟡
- **Source:** Nathaniel Johnston, *Bounding elementary symmetric polynomials away from zero* ([MathOverflow #476077](https://mathoverflow.net/questions/476077/bounding-elementary-symmetric-polynomials-away-from-zero), Jul 2024).
- **Verdict:** True for all integers $2 \le m \le n$ and $1 \le k < m$, including uniqueness of equality ($k \ge 2$).
- **Result:** For real vectors $x \in \mathbb{R}^n$ of arbitrary sign with $\max_j x_j \le \frac{1}{m-1}$, $e_1(x) = 1$, and $e_j(x) \ge 0$ ($1 \le j \le m$),
  $$e_k(x) \ge \frac{1}{(m-1)^k}\binom{m-1}{k},$$
  with equality for $2 \le k < m$ iff $(m-1)x$ is a permutation of $(1^{m-1}, 0^{n-m+1})$. After rescaling $y_i = (m-1)x_i \le 1$, boundary minimizers drop from $m$ to $m - 1$ by a Strong Dropping Lemma via Hermite-Biehler and Gauss-Lucas interlacing, while interior minimizers ($y_i < 1$) are eliminated by a 3-variable cubic perturbation $g_\epsilon(t) = g(t) - \epsilon(t + h_{m-2}/h_{m-3})$ via Newton's inequalities and IVT root splitting. Lean checks ring certificates for $m = 3, 4, 5$ and proves $e_2(y)\ge1$ over rational lists with $y_i\le1$, $e_1(y)=2$ and $e_3(y)\ge0$.
- **Package:** [`05-mo476077-johnston/`](05-mo476077-johnston/) (`PROOF.md`, `JohnstonEsymmM345.lean`, `JohnstonM3LowerBound.lean`, `python/`, `cpp/`, `results/search_report.md`).

### 06. Periodic points of `{213, 231}`-avoiding stack sorting ✅
- **Source:** Katalin Berlow, *Restricted stacks as functions* ([arXiv:2008.01164v2](https://arxiv.org/abs/2008.01164), Conj. 5.1); Owen Zhang, *The Order of the (123, 132)-Avoiding Stack Sort* ([arXiv:2405.01854](https://arxiv.org/abs/2405.01854), Conj. 4.2).
- **Verdict:** True for all $n \ge 1$ with explicit transient bound $\le 3n - 7$ ($n \ge 3$).
- **Result:** Under the top-to-bottom stack convention and right-greedy push rule, $s_{\{213, 231\}}$ pops iff $\min(S) < x < \max(S)$, yielding monotonicity $\mathrm{Bad}(f(\pi)) \subseteq \mathrm{Bad}(\pi)$, bottom-of-stack elimination $f(\pi)_n = \pi_1$ (end-to-end proof formalized in Lean 4), at most two consecutive extreme starts outside $\{\mathrm{id}_n, \mathrm{id}_n^r\}$, and one-step convergence from $\mathrm{Av}_n(213, 231)$ via Knuth's theorem.
- **Package:** [`06-berlow-stack-sorting/`](06-berlow-stack-sorting/) (`PROOF.md`, `BerlowStackSorting.lean`, `verify_berlow.py`).

### 07. Disjoint strict-partition families ⬜
- **Source:** Gus Wiseman, [OEIS A384350](https://oeis.org/A384350) (2025).
- **Verdict:** True subset-by-subset for every $S \subseteq \{1, \dots, n\}$ and all $n \ge 0$.
- **Result:** Every non-trivial pairwise disjoint family of strict partitions $\{P_x : x \in S\}$ has $\min\{x \in S : P_x \ne \{x\}\}$ partitioned exclusively inside $\{1, \dots, n\} \setminus S$, giving an elementwise equivalence verified against live OEIS terms for $n = 0 \dots 11$.
- **Package:** [`07-oeis-a384350/`](07-oeis-a384350/) (`PROOF.md`, `verify_a384350.py`).

### 08. Common-sum block partitions Möbius identity ⬜
- **Source:** Gus Wiseman, [OEIS A383093](https://oeis.org/A383093) / [A323774](https://oeis.org/A323774) (2025).
- **Verdict:** True for all $n \ge 1$.
- **Result:** Setting $L(\lambda) = \operatorname{lcm}_i(x_i)$ and $G(\lambda) = \gcd_i(c_i x_i)$, explicit mutually inverse multiplicity-scaling bijections $\Phi, \Psi$ establish
  $$\sum_{d \mid n} a(d) = \sum_{s \mid n} \binom{n/s + \tau(s) - 1}{n/s} = \mathrm{A323774}(n) \qquad (n \ge 1),$$
  checked against live OEIS A383093 ($a(0) = 1$, offset $0$) and A323774 for $n = 0 \dots 24$.
- **Package:** [`08-oeis-a383093/`](08-oeis-a383093/) (`PROOF.md`, `verify_a383093.py`).

### 09. Binary shuffle anti-squares ✅
- **Source:** J. Grytczuk, B. Pawlik, and M. Pleszczynski, *Variations on shuffle squares* ([arXiv:2308.13882v2](https://arxiv.org/abs/2308.13882v2), Section 2.2, Conjecture 1).
- **Verdict:** True for all $n \ge 12$.
- **Result:** The single explicit binary family
  $$W_n := \mathtt{0}^{n-7}\, \mathtt{1}\, \mathtt{0}^2\, \mathtt{1}^4\, \mathtt{0}^{n-8}\, \mathtt{1}^3\, \mathtt{0}\, \mathtt{1}^4 \qquad (n \ge 12)$$
  reduces across all $2n$ cyclic shifts to `12` symbolic cut templates and `568` linear flow systems over $(t = n - 12, x_j, y_j) \ge 0$, every single one certified infeasible for all $t \ge 0$ by an exact integer Farkas dual in $\{-1, 0, 1\}^{11}$. Both the cyclic shift reduction and all `568` Farkas certificates are kernel-checked end-to-end in Lean 4 (`grytczuk_conjecture_1_true`).
- **Package:** [`09-shuffle-antisquares/`](09-shuffle-antisquares/) (`PROOF.md`, `ShuffleAntiSquares.lean`, `verify_antisquares.py`).

### 13. Maximum-diagonal matchings on the $2n \times 2n$ diagonal grid ✅
- **Source:** Dawid Ryłko, [OEIS A403080](https://oeis.org/A403080) (December 2026).
- **Verdict:** True for all $n \ge 1$.
- **Result:** Diagonal-parity counting forces every maximum-diagonal matching ($2n(n-1)$ diagonal edges, $2n$ grid edges) to use exactly one grid edge per odd diagonal and factorize into $n$ independent odd-diagonal pairs meeting on active even diagonals $e = -(2n-2) + 4r$. Each active even diagonal of length $2k$ contributes $2 \binom{k+1}{2} = k(k+1)$ via the Unique Allowed Neighbor Lemma, multiplying to $(n!)^2$ for even $n$ and $(n-1)!(n+1)!$ for odd $n$.
- [Two fewer diagonal edges](13-oeis-a403080-diagonal-grid/PENULTIMATE.md). For $n\ge 2$, the penultimate entry is $2n(n-1)(2n+5)/9$ times the last entry. The proof also counts matchings for each admissible set of marks on a single exceptional line.
- [`DiagonalGrid.lean`](13-oeis-a403080-diagonal-grid/DiagonalGrid.lean) proves both counts and the uniform formula for prescribed marks. The [track directory](13-oeis-a403080-diagonal-grid/) includes both proofs and the independent Python checks.

### 14. Minimally-sorted and $t$-stack-sortable permutations under $s_{123, 132}$ ⬜
- **Source:** Owen Zhang, *The Order of the (123, 132)-Avoiding Stack Sort* ([arXiv:2405.01854](https://arxiv.org/abs/2405.01854)), Conjectures 4.3, 4.4, and 4.5.
- **Verdict:** All three conjectures resolved across all $n$.
- **Result:** Replacing all elements $> m$ by $\infty$ gives a strict semiconjugacy $\Phi_m \circ s_{123,132} = \bar{s} \circ \Phi_m$ (Theorem 1), factoring out $(n-k)!$ on large elements. Combining Suffix Commutation and One-Step Backward Locking proves the bijection $w \mapsto w^{+1} \cdot (1, \infty)$ between $\overline{\mathrm{Sort}}_{t, n}$ and $\overline{\mathrm{Sort}}_{t, n+2}$ for all $t \ge 1, n \ge 2t+1$ (disproving the literal $n$ vs $n-2$ index shift of Conjecture 4.5 and proving the intended $n+2$ vs $n$ formula). Early-$m$ Rigidity (Theorem 5), Backward Suffix Propagation, and Suffix Inflation Commutation prove Conjecture 4.3 for all $n \ge 5$ (noting literal counterexamples at $n = 3, 4$) and Conjecture 4.4 ($|\mathfrak{M}_{2n}| = (n+1)|\mathfrak{M}_{2n-1}|$) for all $n \ge 1$.
- **Package:** [`14-zhang-123-132-stack-sorting/`](14-zhang-123-132-stack-sorting/) (`PROOF.md`, `verify_zhang_123_132.py`).

### 15. Minimum nonzero terms in $1 - \prod_{uv}(1 - x_u x_v)$ over connected graphs ⬜
- **Source:** Paweł Kwaczyński, [OEIS A402716](https://oeis.org/A402716) (November 2026).
- **Verdict:** True for all $n \ge 1$.
- **Result:** Converting every vertex outside a minimum connected dominating set $C$ to a single pendant leaf never increases $F(G) = 1 + f(G)$, forcing every non-cut core vertex to have at least one leaf. Fully whiskered cores are bounded via maximal independent sets and clique exchange (with 10 finite cases up to core order 7 checked exhaustively), while cut vertices with no pendant leaf are closed via branch-product supermultiplicativity $A(p)A(q) \ge A(p+q+1)$, $K_2$-branch refinements, and 3 small two-branch enumerations. Direct polynomial expansion and Möbius inversion agree on every coefficient of the optimal witnesses through $n = 20$.
- **Package:** [`15-oeis-a402716-graph-polynomial/`](15-oeis-a402716-graph-polynomial/) (`PROOF.md`, `verify_a402716.py`, `search_a402716.cpp`).

---

## Further results and reductions (`10` to `12`, `16`)

### 10. Periodic points of `{132, 213}`-avoiding stack sorting 🟡
- **Source:** K. Berlow ([arXiv:2008.01164v2](https://arxiv.org/abs/2008.01164), Conj. 5.1) / O. Zhang ([arXiv:2405.01854](https://arxiv.org/abs/2405.01854), Conj. 4.2); conjugate to $\{231, 312\}$.
- **Verified scope:** Binary-weight descent forces every orbit to hit $1$-first and $n$-first permutations infinitely often ($f(n\rho) = W(\rho)n$), reducing cycles for all $n$ to the first-return map $R_n : S_{n-1} \to S_{n-1}$; nonmonotone least periods $1, 2, 3$ are excluded for all $n \ge 1$. Exhaustive tracing verifies $\{\mathrm{id}_n, \mathrm{id}_n^r\}$ through $n = 13$ (`4,803,696` states at $n = 13$). Open for $n \ge 14$ and least period $\ge 4$. Lean proves the largest-first decomposition.
- **Package:** [`10-berlow-stack-sorting-132-213/`](10-berlow-stack-sorting-132-213/) (`PARTIAL_PROOF.md`, `BerlowMaxStart.lean`, `verify_berlow_132_213.py`).

### 11. Stanley bivariate monomial positivity 🟡

- **Source** Richard P. Stanley, [MathOverflow #475478](https://mathoverflow.net/questions/475478) / [arXiv:2511.08969](https://arxiv.org/html/2511.08969#S5), Conjecture 5.2.
- **Verified scope** Dominance vanishing and principal-slice nonnegativity in every degree. Strict positivity on admissible pairs for width at most three, and for width four when at most one part of size two appears across the outputs or either output matches the input's length or number of fours. Hook inputs and arbitrary-width extreme-rank outputs have nonnegative coefficients. The all-layer recurrence recovers width-four coefficients from width-three Hadamard products. Unrestricted width-four interior positivity remains open.
- **Verification** The width-four scan covers 1,631,500 ordered classes in degrees 1 to 18, including 106,326 single-four identities and 387,697 identities with multiple input fours. The one-two cone adds 36 positive base cases to the unmarked certificate. [Proof and certificate](11-mo475478-stanley-bivariate/ONE_TWO_PROOF.md).
- **Lean** [`TwoColumnIdentity.lean`](11-mo475478-stanley-bivariate/TwoColumnIdentity.lean) checks the factorial cancellation. [`ExtremeRankFactor.lean`](11-mo475478-stanley-bivariate/ExtremeRankFactor.lean) checks the width-three factor expansion, all-order matrix trace relation and trace nonnegativity. [`WidthThreeSupport.lean`](11-mo475478-stanley-bivariate/WidthThreeSupport.lean) checks finite-product coefficient nonnegativity and support invariance under replacing positive integer weights by 1.

### 12. Phan three-layer lattice $C_4$-free density 🟡

- **Source** Veronica Phan, [MathOverflow #507835](https://mathoverflow.net/questions/507835).
- **Verified scope** The universal $3/4$ counting bound proves the stronger proposed upper bound for $n = 2, 3, 4$. A parity pattern is optimal at $n=4$. At $n=5$, an eight-residue construction in the original finite boxes gives limiting density $29/40$, disproving the stronger bound, and wedge counting gives an upper bound of $11/15$. The exact maximum in dimension five remains open. [Proof and finite-box transfer](12-mo507835-phan-lattice/N5_COUNTEREXAMPLE.md).
- **Lean and Python** [`PhanFiniteBlocks.lean`](12-mo507835-phan-lattice/PhanFiniteBlocks.lean) checks the residue shift, square certificate, block decomposition and counts, density comparison, and local wedge inequality. [`verify_phan_n5.py`](12-mo507835-phan-lattice/verify_phan_n5.py) independently checks the full coordinate torus.

### 16. Clifford-Stanley $R - D$ transition-matrix nullity vs OEIS A129528 ⬜

- **Source** [MathOverflow #325899](https://mathoverflow.net/questions/325899) / P. Clifford and R. Stanley (2004) / [OEIS A129528](https://oeis.org/A129528).
- **Verified scope** [Proof](16-mo325899-clifford-stanley/PROOF.md) of $d(n)\le a_n=\mathrm{A129528}(n)$ for every $n$, the full $q$-Catalan formula for the quadratic kernel, automatic lifts for $n<3l+4$, and $\liminf d(n)/a_n\ge 2/e$. Exact equality over $\mathbb Q$ holds through $n=36$. Lifting in all degrees remains open.
- **Package:** [`16-mo325899-clifford-stanley/`](16-mo325899-clifford-stanley/) (`PROOF.md`, `NOTES.md`, `verify_lifting.py`, `verify_mo325899.py`).

---

## Precise scope

- Track `05`: Lean 4 checks pure polynomial-ring certificates for $m = 3, 4, 5$; arbitrary $2 \le m \le n$ is proved by mathematical induction in [`05-mo476077-johnston/PROOF.md`](05-mo476077-johnston/PROOF.md).
- Track `06`: Lean 4 formally proves exact equivalence with literal `{213, 231}`-avoidance (`s213_231_literal_eq`), the $3n - 7$ convergence bound (`berlow_convergence_3n_minus_7`, $n \ge 3$), and full periodic-point classification (`berlow_conjecture_5_1_213_231`, $n \ge 1$) for $T = \{213, 231\}$.
- Track `10` covers $T = \{132, 213\}$ / $\{231, 312\}$; least period $\ge 4$ for $n \ge 14$ remains open.
- Tracks `11`, `12`, and `16` explicitly state their settled cases and open gaps inside their `NOTES.md` files.

## Primary sources

- J. Grytczuk, B. Pawlik, M. Pleszczynski, *Variations on shuffle squares*, https://arxiv.org/abs/2308.13882v2 (Tracks `01`, `09`)
- N. Johnston, MathOverflow #476077, https://mathoverflow.net/questions/476077/bounding-elementary-symmetric-polynomials-away-from-zero (Track `05`)
- K. Berlow, *Restricted stacks as functions*, https://arxiv.org/abs/2008.01164 (Tracks `06`, `10`)
- O. Zhang, *The Order of the (123, 132)-Avoiding Stack Sort*, https://arxiv.org/abs/2405.01854 (Tracks `06`, `10`, `14`)
- R. P. Stanley, MathOverflow #475478, https://mathoverflow.net/questions/475478 & https://arxiv.org/html/2511.08969#S5 (Track `11`)
- V. Phan, MathOverflow #507835, https://mathoverflow.net/questions/507835 (Track `12`)
- P. Clifford and R. Stanley / MathOverflow #325899, https://mathoverflow.net/questions/325899 (Track `16`)
- OEIS sequences [A382427](https://oeis.org/A382427), [A381717](https://oeis.org/A381717), [A377090](https://oeis.org/A377090), [A384890](https://oeis.org/A384890), [A384350](https://oeis.org/A384350), [A383093](https://oeis.org/A383093), [A323774](https://oeis.org/A323774), [A403080](https://oeis.org/A403080), [A402716](https://oeis.org/A402716), [A129528](https://oeis.org/A129528) (Tracks `02`, `03`, `04`, `07`, `08`, `13`, `15`, `16`)
