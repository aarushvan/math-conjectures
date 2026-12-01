# 11. Stanley Bivariate Monomial Positivity

Verified partial theorems, infinite-family proofs, and exact integer checks for Richard P. Stanley's bivariate homomorphism positivity conjecture ([MathOverflow #475478](https://mathoverflow.net/questions/475478) / [arXiv:2511.08969](https://arxiv.org/html/2511.08969#S5), Conjecture 5.2).

For all degrees $d \ge 0$, proves:
- Dominance vanishing ($c^\lambda_{\alpha,\beta} = 0$ unless $\alpha, \beta \preceq \lambda$) and principal-slice nonnegativity ($c^\lambda_{\lambda,\beta} = A_{\beta\lambda} \ge 0$, $c^\lambda_{\lambda,\lambda} = 1$).
- **All width-at-most-two partitions** $(2^r, 1^{d-2r})$: exact closed factorial formula, strictly positive on every dominance-allowed pair.
- **All hook partitions** $(a, 1^k)$: nonnegativity in every degree via independence-polynomial deletion identities.
- **All single-three partitions** $(3, 2^a, 1^b)$: strict positivity iff both output partitions are dominated by the input.

General unrestricted shapes of width $\ge 3$ with multiple parts $\ge 3$ remain open.

- [General partial proofs and exact degree table](NOTES.md)
- [All width-at-most-two partitions proof](TWO_COLUMN_PROOF.md)
- [All hook partitions proof](HOOKS_PROOF.md)
- [All $(3, 2^a, 1^b)$ partitions proof](SINGLE_THREE_PROOF.md)
- [Exact integer matrix verifier ⬜](stanley_verify.py)
- [Width-two exact verifier ⬜](verify_two_column.py)
- [Hooks exact verifier ⬜](verify_hooks.py)
- [Single-three exact verifier ⬜](verify_single_three.py)

Run:
```bash
python3 stanley_verify.py --degree 8
python3 verify_two_column.py
python3 verify_hooks.py
python3 verify_single_three.py --degree 10
```
