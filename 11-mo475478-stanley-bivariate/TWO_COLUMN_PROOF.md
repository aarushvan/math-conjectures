# Stanley positivity for all partitions with at most two columns

Let \(\Phi(e_k)=e_k(x)e_k(y)\), with \(e_0=1\), and write \(c^\lambda_{\alpha,\beta}=[m_\alpha(x)m_\beta(y)]\Phi(m_\lambda)\). In every degree \(d\), we determine the entire coefficient tensor for inputs \(\lambda_1\le2\).

Put \(\lambda_r=(2^r,1^{d-2r})\), \(0\le r\le\lfloor d/2\rfloor\). If either output partition has a part larger than two, the coefficient is zero. Otherwise interchange the alphabets if necessary and write \(\alpha=\lambda_i,\ \beta=\lambda_j,\ i\le j\). Put \(N=d-2j,\ h=j-i\). The coefficient vanishes for \(r<j\). For \(r=j+s\), \(0\le2s\le N\), it is
\[
 c^{\lambda_{j+s}}_{\lambda_i,\lambda_j}
 =\frac{N!(N+2h)!}{(N+h)!\,s!\,(N-2s)!\,(h+s)!}.
\]
In particular it is strictly positive at every pair allowed by dominance. The elementary change of basis below also gives its integrality.

## Proof

For each \(0\le k\le d\), expand \(e_k e_{d-k}\). A variable has exponent at most two. In a prescribed monomial of shape \(\lambda_r\), the \(r\) doubled variables occur in both factors and exactly \(k-r\) of the \(d-2r\) single variables go to the first factor. Consequently
\[
 e_k e_{d-k}=\sum_r {d-2r\choose k-r} m_{\lambda_r}.
\]
Use zero for binomials outside their natural range. For \(0\le k\le\lfloor d/2\rfloor\) the resulting matrix is triangular with unit diagonal. Hence each \(m_{\lambda_r}\) is an integral linear combination of these elementary products. Their images have both output shapes of width at most two, proving the first vanishing assertion.

Apply \(\Phi\), extract the \((\lambda_i,\lambda_j)\) coefficient, multiply by \(t^k\), and sum over **all** \(0\le k\le d\). The binomial theorem gives
\[
 \sum_r c^{\lambda_r}_{\lambda_i,\lambda_j} t^r(1+t)^{d-2r}
 =\sum_k {d-2i\choose k-i}{d-2j\choose k-j}t^k .
\]
The polynomials on the left are linearly independent because their lowest nonzero degrees are distinct. Write \(l=k-j\). Direct factorial cancellation gives
\[
 {N+2h\choose l+h}{N\choose l}
 =K {N+h\choose l}{N+h\choose N-l},\qquad
 K=\frac{N!(N+2h)!}{(N+h)!^2}.
\]
Only \(0\le l\le N\) contributes. Thus the right side becomes
\[
 K t^j[z^N](1+tz)^{N+h}(1+z)^{N+h}
 =K t^j[z^N]\bigl(1+(1+t)z+tz^2\bigr)^{N+h}.
\]
Choosing \(s\) quadratic terms forces \(N-2s\) linear terms and \(h+s\) constant terms. Their contribution is
\[
 K\frac{(N+h)!}{s!(N-2s)!(h+s)!}\,
 t^{j+s}(1+t)^{d-2(j+s)} .
\]
Uniqueness of the expansion gives the asserted formula, including the zero coefficients. Within the width-two family \(\lambda_i\preceq\lambda_r\) precisely when \(i\le r\), by the partial-sum definition of dominance.

For example, the coefficient for \(\lambda=(2,2,1,1)\), \(\alpha=\beta=(1^6)\) is \(90\). This lies strictly inside both dominance inequalities.

## Scope and reproduction

The companion [hook proof](HOOKS_PROOF.md) covers every hook, including inputs wider than two. The formula here establishes the conjugate-two-row family, including rectangles \((2^r)\). Partitions of width at least three remain outside the theorem. Run `python3 verify_two_column.py` in this directory with the adjacent research repository available. The verifier compares the formula with independent binary-margin matrix inversion on all output shapes, and checks the polynomial identities separately.

The formula matched 296,664 ordered coefficient classes through degree fourteen, including the unit. The binomial convolution and coefficient identities passed through degree forty.

As a separate search over unrestricted shapes, the existing Track 11 verifier with `--degree 16` checked 22,017,939 ordered coefficient classes in degrees zero through sixteen. It found 16,439,503 zero coefficients and 5,578,436 positive coefficients. To reproduce from this directory, run `/usr/bin/python3 stanley_verify.py --degree 16`.

Stanley's question and the stated conjecture appear in [MathOverflow 475478](https://mathoverflow.net/questions/475478) and [Conjecture 5.2](https://arxiv.org/html/2511.08969#S5).
