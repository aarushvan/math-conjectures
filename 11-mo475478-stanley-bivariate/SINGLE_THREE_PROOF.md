# Stanley positivity for partitions with exactly one part of size three

Let \(\Phi\) be the homomorphism of symmetric-function rings with
\(\Phi(e_a)=e_a(X)e_a(Y)\). For every \(a,b\ge0\), put
\(\lambda=(3,2^a,1^b)\) and \(d=|\lambda|\). For any two partitions \(\alpha,\beta\) of \(d\), the coefficient
\[
 c^\lambda_{\alpha,\beta}=[m_\alpha(X)m_\beta(Y)]\Phi(m_\lambda)
\]
is a nonnegative integer. It is positive exactly when both \(\alpha\preceq\lambda\) and \(\beta\preceq\lambda\) in dominance order. This proves an infinite family in Stanley's conjecture that includes every \((3,2^a,1^b)\) with \(a\ge1\). [Stanley's question](https://mathoverflow.net/questions/475478/an-m-positivity-conjecture-related-to-bivariate-jacobi-trudi-matrices) · [Angarone, Kim, Oh and Soskin, Conjecture 5.2](https://arxiv.org/html/2511.08969#S5)

## A two-variable coefficient identity

In two variables \(u,v\), set \(P_{d,i}=(uv)^i(u+v)^{d-2i}\) for \(0\le2i\le d\), and set it to zero for invalid indices. Write \(\odot\) for coefficientwise product in the ordinary monomial basis. We use the two-column formula from the [earlier proof](../stanley-bivariate-attack/PROOF.md) in the form
\[
 P_{d,i}\odot P_{d,j}=\sum_s W_d(i,j;s) P_{d,s},\qquad
 W_d(i,j;s)=\frac{(d-2i)!(d-2j)!}{(d-i-j)!(s-i)!(s-j)!(d-2s)!}. \tag{1}
\]
The value is zero unless \(i,j\ge0\) and \(\max(i,j)\le s\le\lfloor d/2\rfloor\).

For completeness, assume \(i\le j\), put \(N=d-2j,\ h=j-i\), and set \(u=t,\ v=1\) in the homogeneous identity. The coefficient of \(t^{j+p}\) on the left is
\[
 {N+2h\choose p+h}{N\choose p}
 =\frac{N!(N+2h)!}{(N+h)!^2}{N+h\choose p}{N+h\choose N-p}.
\]
As usual, out-of-range binomials are zero. Summing over \(p\) makes the left side the constant \(N!(N+2h)!/(N+h)!^2\) times
\[
 t^j[z^N](1+tz)^{N+h}(1+z)^{N+h}
 =t^j[z^N]\bigl(1+(1+t)z+t z^2\bigr)^{N+h}.
\]
Selecting \(s-j\) copies of \(t z^2\) forces \(d-2s\) linear terms and \(s-i\) constant terms, giving (1). The polynomials \(P_{d,s}\) are linearly independent by their distinct lowest powers of \(u\).

## Extracting the terms with one three

Use \(u,v,w\) as marker variables and write \(E_i=e_i(u,v,w)\), with \(E_i=0\) for \(i>3\). For a partition \(\mu\), define \(F_\mu=\prod_{j\in\mu}E_j\). For a third alphabet \(Z\) let \(e_Z(t)=\sum_{j\ge0}e_j(Z)t^j\). Selecting in which marker factors each variable of \(Z\) occurs gives
\[
 e_Z(u)e_Z(v)e_Z(w)
 =\sum_{\mu:\ \mu_1\le3}m_\mu(Z) F_\mu.
\]
Apply \(\Phi\) to the \(Z\) coefficients and extract \(m_\alpha(X)m_\beta(Y)\). The coefficient of each ordinary monomial \(u^iv^jw^k\) is a product of the two coefficients in the single-alphabet expansions, since \(\Phi(e_i e_j e_k)= (e_i e_j e_k)(X)(e_i e_j e_k)(Y)\). Thus, in degree \(d\),
\[
 \sum_{\mu\vdash d:\ \mu_1\le3} c^\mu_{\alpha,\beta} F_\mu
 =F_\alpha\odot F_\beta. \tag{2}
\]

Now
\[
 E_1=u+v+w,\quad E_2=uv+(u+v)w,\quad E_3=uv\,w.
\]
The constant and linear terms in \(w\) for a partition with \(i\) twos and no threes are \(P_{d,i}\) and
\[
 L_{d,i}=i P_{d-1,i-1}+(d-2i)P_{d-1,i},
\]
respectively. For a partition with \(i\) twos and one three they are \(0\) and \(P_{d-1,i+1}\). Both terms vanish for any partition with at least two threes or a part greater than three. Taking \([w^j]\) commutes with coefficientwise product when applied to both factors with the same \(j\).

For \(\lambda=(3,2^a,1^b)\), put \(r=a+1\), so \(1\le r\le\lfloor(d-1)/2\rfloor\). It contributes \(P_{d-1,r}\) to the linear term. If either output shape has at least two threes or a part greater than three, (2) has zero constant and linear terms on the right. Linear independence first forces the coefficients for the partitions with no threes to vanish, then those with exactly one three. If at least one output has exactly one three and both have at most one, the constant term again forces all no-three coefficients to vanish. The linear term on the right is now a coefficientwise product of nonnegative combinations of \(P_{d-1,s}\). Equation (1) gives nonnegative coefficients for each \(P_{d-1,r}\). With two output shapes having one three and \(i,j\) twos, the coefficient is \(W_{d-1}(i+1,j+1;r)\). With one three and \(i\) twos in the first output and \(j\) twos in the second output, it is
\[
 j W_{d-1}(i+1,j-1;r)+(d-2j)W_{d-1}(i+1,j;r). \tag{3}
\]

## Two output shapes of width at most two

Let \(i\le j\) be the numbers of twos in the output shapes. Taking the constant term of (2) identifies the no-three coefficients as \(W_d(i,j;s)\). Taking the linear term and subtracting their contributions gives
\[
\begin{aligned}
 c^\lambda_{\alpha,\beta}
 ={}&ij\,W_{d-1}(i-1,j-1;r)\\
 &+i(d-2j)\,W_{d-1}(i-1,j;r)
 +(d-2i)j\,W_{d-1}(i,j-1;r)\\
 &+(d-2i)(d-2j)\,W_{d-1}(i,j;r)\\
 &-(r+1)W_d(i,j;r+1)-(d-2r)W_d(i,j;r). \tag{4}
\end{aligned}
\]
The first four terms are from \(L_{d,i}\odot L_{d,j}\). The last two are the \(P_{d-1,r}\) terms of \(\sum_s W_d(i,j;s)L_{d,s}\).

All terms in (4) vanish for \(r<j-1\). When \(r=j-1\), put \(h=j-i\), \(a_0=d-2i\), \(M=d-i-j\). Substitution in (4) gives
\[
 \frac{j a_0!}{M!\,h!}
 \left(h-1+\frac{i(a_0+1)}{M+1}\right). \tag{5}
\]
In this calculation, \(ijW_{d-1}(i-1,j-1;j-1)\) contributes \(i(a_0+1)/(M+1)\) times the prefactor, \((d-2i)jW_{d-1}(i,j-1;j-1)\) contributes \(h\) times the prefactor (zero when \(h=0\)), and the subtracted term contributes one prefactor. The expression is positive for \(h\ge2\). For \(h=1\) we have \(j=r+1\ge2\), so \(i\ge1\) and it is positive. For \(h=0\), \(a_0=M\) and (5) is \(j(j-1)>0\).

For \(r\ge j\), define
\[
 A=r-i,\quad B=r-j,\quad C=d-2r,\quad
 a_0=d-2i=C+2A,\quad b_0=d-2j=C+2B,\quad M=C+A+B .
\]
Here \(A,B\ge0,\ C\ge1\). Divide (4) by the positive common factor
\[
 K=\frac{a_0!\,b_0!}{M!\,A!\,B!\,(C-1)!}.
\]
Termwise factorial cancellation yields
\[
 \frac{c^\lambda_{\alpha,\beta}}K
 =M-1+\frac{i(a_0+1)}{A+1}+\frac{j(b_0+1)}{B+1}
   +\frac{ij(a_0+1)(b_0+1)}{(M+1)(A+1)(B+1)}
   -\frac{(r+1)(C-1)}{(A+1)(B+1)}. \tag{6}
\]
The last term is zero for \(C=1\), as is \(W_d(i,j;r+1)\). Using \(r+1=i+A+1\), absorb the subtracted term into the first two terms of (6). They become
\[
 (M-C)+\frac{B(C-1)}{B+1}
 +\frac{i}{A+1}\left(2A+2+\frac{B(C-1)}{B+1}\right).
\]
All terms are nonnegative. If \(A+B>0\) then \(M-C>0\). If \(A=B=0\) then \(j=r\ge1\), so the term \(j(b_0+1)/(B+1)\) in (6) is positive. This proves that (4) is positive precisely when \(j\le r+1\).

## Exact support

For a width-two output with \(i\) twos, dominance by \(\lambda\) is equivalent to \(i\le r+1\). For an output with exactly one three and \(i\) twos, dominance is equivalent to \(i\le r-1\). For the first assertion, dominance requires its length \(d-i\) to be at least the length \(d-r-1\) of \(\lambda\). This condition suffices because the first \(p\) parts sum to at most \(2p\) for \(p\le r\) and \(p+i\) for \(r<p\le d-r-1\). The corresponding sums for \(\lambda\) are \(2p+1\) and \(p+r+1\). For the second assertion the output has length \(d-i-2\), with partial sums bounded by \(2p+1\) and \(p+i+2\) in the same two ranges, which gives the equivalence. A part greater than three violates the first dominance inequality, and two threes violate the second.

Equations (1), (3) and (4) now give the exact positive support. In (3), when \(j\ge1\) the first summand is positive on the dominance-allowed range. When \(j=0\) the second summand is positive there. For the other pairs the required indices agree directly with (1) and (4). Integrality follows because the \(e_i\) freely generate the symmetric-function ring over \(\mathbb Z\) and the ordinary monomial symmetric functions are an integral basis.

For example, for \(\lambda=(3,2)\) and \(\alpha=\beta=(2,1,1,1)\) the coefficient is \(42\). The formula and the support assertion can be checked against binary-margin matrix inversion with [verify_single_three.py](verify_single_three.py).
