# Stanley positivity for a width-four slice and for extreme output ranks in arbitrary width

Let \(\Phi(e_i)=e_i(x)e_i(y)\) and put
\[
C^\lambda_{\alpha,\beta}=[m_\alpha(x)m_\beta(y)]\Phi(m_\lambda).
\]
All partitions in a coefficient have the same size. Write \(\mu\preceq\lambda\) for dominance, and call a pair admissible if both \(\alpha,\beta\preceq\lambda\).

**Theorem 1.** Fix \(n\ge 3\). If \(\lambda_1\le n\) and both output partitions have parts in \(\{1,n-1,n\}\), then \(C^\lambda_{\alpha,\beta}\ge 0\).

**Theorem 2.** Fix \(\lambda_1\le4\). The coefficient is strictly positive for every admissible pair having either of the following properties.

- Both outputs have no parts of size two.
- At least one output has the same number of fours as the input, or at least one output has the same length as the input.

The [one-two extension](ONE_TWO_PROOF.md) proves the same strict positivity conclusion when exactly one part of size two occurs across the two outputs. All coefficients outside the dominance domain vanish, with no restrictions on the three widths. The empty triple has coefficient one.

## 1. The marker identity

For \(n\) markers \(X=(X_1,\ldots,X_n)\), write \(E_i=e_i(X)\), \(E_0=1\), \(D=E_n\), and \(G_\mu=\prod_j E_{\mu_j}\). An ordered marker coefficient \([X^\nu]G_\mu\) counts binary matrices of row sums \(\mu\) and ordered column sums \(\nu\). It is also \([m_\mu]\prod_{i=1}^n e_{\nu_i}\) by transposition. Thus, comparing each ordered marker coefficient gives
\[
G_\alpha\odot G_\beta=\sum_{\lambda_1\le n} C^\lambda_{\alpha,\beta}G_\lambda, \tag{1}
\]
where \(\odot\) is the ordinary monomial Hadamard product. The \(G_\lambda\) of each fixed size are the monomial basis in the independent \(E_i\).

For dominance, in \(e_{\gamma'}\) the sum of exponents on a prescribed set of \(k\) variables is bounded by \(\sum_j\min(k,\gamma'_j)=\sum_{i\le k}\gamma_i\). On the monomial of shape \(\gamma\), every prefix attains the bound, forcing every factor to select its initial segment and giving coefficient one. This gives the unit triangular restriction on the dominance downset of \(\lambda\) when expressing \(m_\lambda\) in the \(e_{\gamma'}\). Apply \(\Phi\) to obtain the vanishing assertion.

## 2. A positive factor in every width

Write \(\alpha=(n^p,(n-1)^v,1^u)\), \(\beta=(n^q,(n-1)^z,1^w)\), \(s=p+v\), and \(s'=q+z\). Exchange the outputs if necessary so \(\Delta=s-s'\ge0\). The left marker polynomial is
\[
D^s E_1^u(E_{n-1}/D)^v,\qquad E_{n-1}/D=\sum_i X_i^{-1},
\]
with an analogous expression on the right. Using four auxiliary variables \(A,B,C,F\), define
\[
K_\Delta(x)=
\sum_{\substack{a,b,c,f\ge0\\c+b-a-f=\Delta}}
\frac{A^a B^b C^c F^f}{a!b!c!f!}\, x^{a-b}.
\]
The multinomial theorem gives
\[
G_\alpha\odot G_\beta
=u!v!w!z!\,D^s[A^uB^vC^wF^z]\prod_{i=1}^{n}K_\Delta(X_i). \tag{2}
\]
The kernel constraint is exactly \(a-b+s=c-f+s'\) for the exponents of one marker. Grouping the terms with \(k=a+f\) and \(k+\Delta=c+b\) gives
\[
K_\Delta(x)=(C+B/x)^\Delta f_\Delta(AB+CF+ACx+BF/x),
\quad f_\Delta(t)=\sum_{k\ge0}\frac{t^k}{k!(k+\Delta)!}. \tag{3}
\]
The [Bessel series](https://dlmf.nist.gov/10.2.E2) and [Bessel product](https://dlmf.nist.gov/10.21.E15), with \(z^2=-4t\) after dividing out the leading \(z^\Delta\), give
\[
 f_\Delta(t)=\frac1{\Delta!}\prod_{j\ge1}(1+\rho_j t),
 \qquad \rho_j=\frac{4}{j_{\Delta,j}^2}>0.
\]
Here \(j_{\Delta,j}\) runs over the positive zeros of \(J_\Delta\). There are infinitely many. Evaluating at \(t=1\) gives \(\sum_j\rho_j<\infty\), since the product converges to a finite positive number and \(\log(1+\rho_j)\ge\rho_j/2\) for sufficiently large \(j\). The prefactor in the product of (3) is \(Q^\Delta\), where
\[
Q=\prod_i(C+B/X_i)=\sum_{i=0}^n C^{n-i}B^i E_{n-i}/D. \tag{4}
\]

Fix a positive \(\rho\) and put \(\ell_1=\rho AB,\ \ell_2=\rho CF,\ g=1+\ell_1+\ell_2,\ h=\rho AC,\ k=\rho BF\). Then \(hk=\ell_1\ell_2\). For \(m\ge1\), set \(S_m=\operatorname{tr}(M^m)\), where
\[
M=\begin{pmatrix}1+\ell_1&1\\\ell_2&\ell_2\end{pmatrix}.
\]
This matrix has trace \(g\) and determinant \(hk\). Its eigenvalues \(r_1,r_2\) satisfy \(r_1+r_2=g\), \(r_1r_2=hk\), and \(S_m=r_1^m+r_2^m\). Set \(S_0=1\) for the diagonal in the following sum. Then
\[
\boxed{\displaystyle
\prod_{a=1}^n(g+hX_a+k/X_a)
=\frac1D\sum_{0\le i\le j\le n}
 E_iE_j\, h^i k^{n-j} S_{j-i}.} \tag{5}
\]
Indeed, \(g+hx+k/x=(hx+r_1)(hx+r_2)/(hx)\) over the fraction field. Expanding \(\prod_a(hX_a+r_\ell)\) gives \(\sum_i E_i h^i r_\ell^{n-i}\). For \(i<j\), pair the two orders and use \(r_1r_2=hk\), leaving \(r_1^{j-i}+r_2^{j-i}\). For \(i=j\) there is one order and no trace factor. This argument gives an identity in the Laurent polynomial ring, so (5) also holds after specializations such as \(h=0\).

Every entry of \(M\) has nonnegative coefficients in \(\ell_1,\ell_2\), hence so does every \(S_m\). This proves Laurent elementary positivity of (5), with support independent of \(\rho>0\). For \(n=3\), the only nonconstant trace polynomials required are \(g,\ g^2-2hk,\ g^3-3ghk\). The width-three explicit cancellations are these trace identities. [`ExtremeRankFactor.lean`](ExtremeRankFactor.lean) checks the width-three formula after clearing the denominator, the trace recurrence, and nonnegativity of the trace at nonnegative integer parameters. The input forms at width three exhaust the output shapes because \(1,n-1,n\) are then all the ranks.

Only finitely many Laurent elementary monomials can appear in any fixed auxiliary degree. The constant auxiliary term of (5) is one and each term of auxiliary degree \(2j>0\) carries the factor \(\rho^j\). Since the positive \(\rho_i\) are summable, hence bounded, the sum of absolute coefficients over all choices of distinct factor indices converges in each fixed degree. This justifies the regrouping by zero index and the coefficient extraction in (2). The only negative elementary powers allowed at this stage are powers of \(D\). After the shift and extraction in (2), the result equals a symmetric polynomial, so independence of the \(E_i\) forces those negative exponents to vanish. This proves Theorem 1.

The support description also proves an addition property. For oriented triples in the same width, add the counts of each part in each of the three shapes. Consequently \(\Delta\), all four extraction exponents, and the external shift \(s\) add. A positive coefficient has a monomial witness in \(Q^\Delta\) and a finite set of nonconstant choices in factors (5). For two witnesses, multiply their \(Q\) terms and use disjoint new indices for the nonconstant factor choices. Their supports are independent of the value of the Bessel weights. The new witness proves positivity for the summed triple.

## 3. Strict positivity at width four when both outputs have no twos

Use the coordinates \((l_1,l_2,l_3,l_4,p,v,q,z)\), where \(l_i=\lambda'_i\), \(d=\sum_i l_i\), and the two output conjugates are
\[
(d-3p-2v,\ p+v,\ p+v,\ p),\qquad
(d-3q-2z,\ q+z,\ q+z,\ q).
\]
The cone constraints require \(l_1\ge l_2\ge l_3\ge l_4\), \(p,v,q,z\ge0\), \(d-4p-3v,\ d-4q-3z\ge0\), and \(p+v\ge q+z\). For each output, every suffix sum of its conjugate of length \(1,2,3\) must be bounded above by the corresponding suffix sum of \(\lambda'\). Equal total sizes make these exactly the two dominance conditions. In particular \(l_4\ge\max(p,q)\) supplies the last nonnegativity constraint on the input. Integer points are exactly the oriented admissible triples, with addition as in Section 2.

On every nonzero point, \(d>0\): all \(l_i\ge0\), and if they all vanish, so do \(p,v,q,z\). The section \(d=1\) is bounded by the same inequalities. Each vertex therefore gives a ray whose direction spans the kernel of seven independent active homogeneous boundary rows. Conversely, a feasible such kernel line intersects \(d=1\) at a vertex. The certificate iterates all selections of seven rows using exact elimination and normalizes the directions to primitive integer vectors. The degree multiplicities are

| Degree | 1 | 2 | 3 | 4 | 6 | 9 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Primitive rays | 1 | 1 | 3 | 5 | 3 | 3 | 3 |

Carathéodory's theorem on \(d=1\) expresses every point using at most eight distinct rays. An integer point from which none can be subtracted in the cone has every coefficient of that representation less than one. Its degree is strictly less than \(3\cdot12+3\cdot9+2\cdot6=75\). Enumerating all removable and nonremovable cases up to degree \(74\) gives

| Degree | 4 | 6 | 8 | 9 | 12 | 16 | 18 | 20 | 24 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Nonzero points with no subtractable ray | 2 | 1 | 3 | 4 | 12 | 2 | 1 | 1 | 3 |

All 29 points and all 19 rays have positive coefficients by exact binary-margin inversion and independently by multiplying ordinary marker polynomials and converting to the elementary basis by removal of leading monomials. Induction on degree using support addition proves strict positivity for all admissible width-four triples of this form. This part of the proof uses a finite certificate.

## 4. Two boundary reductions

These reductions work from width \(n\) to \(n-1\) whenever strict positivity for admissible pairs is available in width \(n-1\). Suppose \(\lambda\) and \(\alpha\) have \(p\) parts of size \(n\), and \(\alpha,\beta\preceq\lambda\). Write \(\mu^\flat\) for the result of decrementing all \(p\) maximal parts of \(\mu\), when \(\mu\) has exactly \(p\) such parts. From (1), \(G_\alpha\odot G_\beta\) is divisible by \(D^p\) as an ordinary polynomial. Its quotient is symmetric, so it is also divisible by \(E_n^p\) in the elementary basis. Extract the term of degree \(p\) in the last marker \(Z=X_n\). In (1) it only receives contributions from shapes with exactly \(p\) maximal parts, each mapping to \(G_{\mu^\flat}\) in \(n-1\) markers. The map is injective for fixed \(p\). On the left we may take the Hadamard product of the \(Z^p\) layers. The layer of \(G_\alpha\) is \(G_{\alpha^\flat}\). The layer of \(G_\beta\) is the sum of \(G_\gamma\) over all choices of \(p\) distinct rows of \(\beta\) to decrement, with zero parts deleted. Each choice must include all its rows of size \(n\). This follows by expanding each factor as \(E_r^{(n-1)}+ZE_{r-1}^{(n-1)}\). Therefore
\[
 C^\lambda_{\alpha,\beta}=\sum_{\gamma} C^{\lambda^\flat}_{\alpha^\flat,\gamma}, \tag{6}
\]
with multiplicity of row choices.

To see that at least one term is positive, choose the \(p\) largest rows of \(\beta\), breaking ties arbitrarily. This is possible since \(\ell(\beta)\ge\ell(\lambda)\ge p\). For \(i<n\), the first \(i\) columns of \(\gamma\) lose \(\max(0,p-\beta'_{i+1})\) boxes from those of \(\beta\). The first \(i\) columns of \(\lambda^\flat\) are unchanged from \(\lambda\). The slack in the reverse dominance inequalities at \(i\) is nonnegative and is at least \(\lambda'_{i+1}-\beta'_{i+1}\), by the inequality at \(i+1\). Since \(\lambda'_{i+1}\ge p\), it covers this loss. Thus \(\gamma\preceq\lambda^\flat\). Also \(\alpha^\flat\preceq\lambda^\flat\) since both lose boxes only in the \(n\)-th column. This proves strict positivity for (6).

For the length boundary, choose \(R=\max(\ell(\alpha),\ell(\beta))\) and apply \(f(X)\mapsto D^R f(1/X)\) to (1). It reverses the box of monomial exponents and commutes with \(\odot\) there. Every term with nonzero coefficient is in this box by dominance. A shape \(\mu\) acquires \(R-\ell(\mu)\) maximal parts and each original part \(i\) becomes \(n-i\), omitting zeros. The conjugate becomes \((R-\mu'_n,\ldots,R-\mu'_1)\); dominance is preserved by equal sizes. Equality of an output length with \(\ell(\lambda)\) becomes equality of maximal-part counts. Apply (6). For \(n=4\), the width-three theorem audited in [WIDTH_THREE_PROOF.md](WIDTH_THREE_PROOF.md) supplies the strict lower-width result. This finishes Theorem 2, including \(p=0\) and the empty partition.

## 5. Exact first-layer reduction for a single maximal part

This identity applies in arbitrary width \(n\ge3\) to \(\lambda=(n,\tau)\), where \(\tau_1<n\), and both outputs have width below \(n\). Work in the elementary ring on \(n-1\) markers with \(E_0=1\) and use the derivation
\[
\mathcal D=\sum_{i=1}^{n-1} E_{i-1}\frac{\partial}{\partial E_i}.
\]
Take the constant and linear terms in the last marker \(Z\) in (1). Every lower-rank factor has form \(E_i+ZE_{i-1}\); the maximal one is \(ZE_{n-1}\). The constant term is \(G_\alpha\odot G_\beta\) on \(n-1\) markers. The linear term on the left is \((\mathcal D G_\alpha)\odot(\mathcal D G_\beta)\); on the right the contributions of lower-rank input shapes are \(\mathcal D(G_\alpha\odot G_\beta)\). Higher powers of the maximal rank contribute zero. It follows that
\[
\begin{split}
C^{(n,\tau)}_{\alpha,\beta}
=[E_{n-1} G_\tau]\big(
(\mathcal D G_\alpha)\odot(\mathcal D G_\beta)
-\mathcal D(G_\alpha\odot G_\beta)\big), \tag{7}
\end{split}
\]
where the bracket means coefficient of the specified elementary monomial. In fact the entire difference is divisible by \(E_{n-1}\). This formula includes the input \((4,2^A,1^B)\) when \(n=4\) and neither output has a four. It involves subtraction, and no general positivity inequality for the difference is used in Theorem 2.

## Reproduction

Run these commands from this directory with Python 3.10 or newer. The scripts read the adjacent reference verifier using \(\texttt{runpy}\).

~~~sh
python3 -B verify_generating.py --degree 12
python3 -B cone_certificate.py
python3 -B verify_width4.py --degree 16
~~~

The kernel check compares 651 exact rational single-marker coefficients, and checks (5) in widths three through six by explicit ordinary Laurent expansion. It checks 23,912 oriented coefficient classes in degrees 1 through 12 against the binary-margin verifier. The width-four scan checks 665,548 ordered classes in degrees 1 through 16, including 50,601 single-four identities, 44,844 maximal-part boundary identities, and 36,096 length boundary identities. These counts exclude degree zero, whose single coefficient equals one.
