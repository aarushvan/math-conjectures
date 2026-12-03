# 11. Stanley Bivariate Monomial Positivity

Verified partial theorems, infinite-family proofs, Lean 4 kernel checks, and exact integer verifiers for Richard P. Stanley's bivariate homomorphism positivity conjecture ([MathOverflow #475478](https://mathoverflow.net/questions/475478) / [arXiv:2511.08969](https://arxiv.org/html/2511.08969#S5), Conjecture 5.2).

For all degrees $d \ge 0$, proves:
- Dominance vanishing ($c^\lambda_{\alpha,\beta} = 0$ unless $\alpha, \beta \preceq \lambda$) and principal-slice nonnegativity ($c^\lambda_{\lambda,\beta} = A_{\beta\lambda} \ge 0$, $c^\lambda_{\lambda,\lambda} = 1$).
- **All width-at-most-two partitions** $(2^r, 1^{d-2r})$: exact closed factorial formula, strictly positive on every dominance-allowed pair (factorial cancellation formalized in [`TwoColumnIdentity.lean`](TwoColumnIdentity.lean)).
- **All hook partitions** $(a, 1^k)$: nonnegativity in every degree via independence-polynomial deletion identities.
- **All width-at-most-three partitions** $(3^T, 2^A, 1^B)$: strictly positive iff both output partitions are dominated by the input, proved in every degree via Bessel product factorization and 27 generating cases.
- **Arbitrary-width extreme ranks and width-four slices**: nonnegativity for all $\lambda$ of arbitrary width $n \ge 3$ when both outputs have parts in $\{1, n-1, n\}$; strict positivity at width $\le 4$ whenever at most one part of size $2$ occurs across the outputs or when either output matches $\lambda$'s count of $4$s or length.

The maximal-part layer recurrence gives an exact signed formula for every width-four coefficient from width-three products. The scan checks all 1,631,500 ordered classes in degrees 1 to 18, including 387,697 with at least two input fours that were checked against the recurrence. General interior positivity with two or more twos across the outputs remains open.

- [General partial proofs and exact degree table](NOTES.md)
- [All width-at-most-two partitions proof](TWO_COLUMN_PROOF.md)
- [All hook partitions proof](HOOKS_PROOF.md)
- [All $(3, 2^a, 1^b)$ partitions proof](SINGLE_THREE_PROOF.md)
- [All width-at-most-three partitions $(3^T, 2^A, 1^B)$ proof](WIDTH_THREE_PROOF.md)
- [Width-four and arbitrary-width extreme-rank proofs](WIDTH_FOUR_AND_EXTREME_RANKS_PROOF.md)
- [Width-four proof with one two across the outputs](ONE_TWO_PROOF.md)
- [Lean 4 extreme-rank factor and trace identities](ExtremeRankFactor.lean) 🟡
- [Lean 4 finite width-three coefficient support](WidthThreeSupport.lean) 🟡
- [Lean 4 two-column binomial cancellation](TwoColumnIdentity.lean) (`leanprover/lean4:v4.36.0`, zero `sorry`, `Init` only) 🟡
- [Exact integer matrix verifier](stanley_verify.py)
- [Width-two exact verifier](verify_two_column.py)
- [Hooks exact verifier](verify_hooks.py)
- [Single-three exact verifier](verify_single_three.py)
- [All width-three strict positivity verifier](verify_strict_three.py)
- [Width-three adversarial edge audit](audit_edges.py)
- [Bessel kernel & cone certificates](cone_certificate.py) / [verify_generating.py](verify_generating.py) / [verify_width4.py](verify_width4.py) / [verify_one_two.py](verify_one_two.py) / [verify_three.py](verify_three.py) / [certify_three.py](certify_three.py)

Run:
```bash
lean TwoColumnIdentity.lean
lean ExtremeRankFactor.lean
lean WidthThreeSupport.lean
python3 stanley_verify.py --degree 8
python3 verify_two_column.py
python3 verify_hooks.py
python3 verify_single_three.py --degree 10
python3 verify_strict_three.py
python3 audit_edges.py
python3 verify_width4.py --degree 18
python3 verify_one_two.py
python3 cone_certificate.py
python3 cone_certificate.py --one-two
```
