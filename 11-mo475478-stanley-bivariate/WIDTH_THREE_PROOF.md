# Stanley positivity for all partitions of width at most three

Let \(\Phi\) be the algebra homomorphism determined by \(\Phi(e_j)=e_j(x)e_j(y)\). Write
\[
C^\lambda_{\alpha,\beta}=[m_\alpha(x)m_\beta(y)]\Phi(m_\lambda).
\]
**Theorem.** For every \(\lambda=(3^T,2^A,1^B)\), with \(T,A,B\ge0\), the coefficient \(C^\lambda_{\alpha,\beta}\) is strictly positive whenever \(\alpha,\beta\preceq\lambda\), and zero otherwise. An analytic factorization proves nonnegativity. A finite exact computation together with closure under addition of parameters proves strict positivity for the full dominance domain. We also give an exact signed coefficient formula and a separate symbolic strict-positivity certificate for \(T\le7\).

The positivity conjecture is [MathOverflow question 475478](https://mathoverflow.net/questions/475478) and [Conjecture 5.2 of Angarone, Kim, Oh, and Soskin](https://arxiv.org/html/2511.08969#S5).

## 1. The three-variable coefficient identity

Fix degree \(d\). For a partition \(\gamma\), a monomial of shape \(\mu\) can occur in \(e_{\gamma'}=\prod_j e_{\gamma'_j}\) only if \(\mu\preceq\gamma\). The total degree on any \(k\) variables is at most \(\sum_j\min(k,\gamma'_j)=\sum_{i\le k}\gamma_i\). For the prescribed monomial of shape \(\gamma\) on variables indexed in decreasing exponent order, all prefixes attain this bound. The factor \(e_{\gamma'_j}\) must therefore choose the first \(\gamma'_j\) variables, so the diagonal coefficient is one. Unit triangularity on the dominance downset of \(\lambda\) expresses \(m_\lambda\) in the \(e_{\gamma'}\) basis using only \(\gamma\preceq\lambda\). This gives the asserted vanishing after applying \(\Phi\). In particular, for width at most three it suffices to consider outputs of width at most three.

For markers \(X,Y,Z\), put \(S=X+Y,\ P=XY\), and write \(E_1=S+Z,\ E_2=P+SZ,\ E_3=PZ\). For a shape \(\mu=(3^t,2^k,1^m)\), set \(G_\mu=E_3^t E_2^k E_1^m\). The coefficient of \(X^iY^jZ^\ell\) in \(G_\mu\) counts binary matrices with row sums \(\mu\) and ordered column sums \(i,j,\ell\). Each row of sum \(s\) chooses \(s\) markers, so the same coefficient equals \([m_\mu]e_i e_j e_\ell\). In the following formula \(\odot\) denotes the coefficientwise product in ordinary marker monomials. Applying \(\Phi\) to \(e_i e_j e_\ell\) and comparing every ordered marker coefficient gives
\[
G_\alpha\odot G_\beta
=\sum_{\lambda_1\le3,\ |\lambda|=d} C^\lambda_{\alpha,\beta}\,G_\lambda. \tag{1}
\]
The empty partition is included in degree zero. The \(G_\lambda\) form a basis of the symmetric homogeneous polynomials in the three markers.

Parameterize the input and outputs as
\[
\begin{aligned}
\lambda&=(3^T,2^{r-T},1^{c-T}), &d&=2r+c,\\
\alpha&=(3^p,2^{r-a-p},1^{U-p}), &U&=c+2a,\\
\beta&=(3^q,2^{r-b-q},1^{V-q}), &V&=c+2b,\qquad M=c+a+b.
\end{aligned}
\]
Here \(c=d-2r\) and \(T\) counts the threes. Dominance reverses under conjugation. Since the conjugate of the input is \((d-r-T,r,T)\), the two dominance conditions and the nonnegative part multiplicities are exactly
\[
0\le p,q\le T,\quad a\ge p-T,\quad b\ge q-T,\quad
r\ge\max(T,a+p,b+q),\quad c\ge\max(T,p-2a,q-2b). \tag{2}
\]

## 2. Nonnegativity in arbitrary degree

Use \(D=E_3\) and the Laurent polynomial \(E_2/D=X^{-1}+Y^{-1}+Z^{-1}\). Write the outputs as \(\alpha=(3^p,2^v,1^u)\) and \(\beta=(3^q,2^z,1^w)\). Let \(s_\alpha=p+v,\ s_\beta=q+z\). By swapping outputs we can take \(\Delta=s_\alpha-s_\beta\ge0\), which is \(a\le b\) in (2). We have
\[
G_\alpha=D^{s_\alpha}E_1^u(E_2/D)^v,\qquad
G_\beta=D^{s_\beta}E_1^w(E_2/D)^z.
\]
Introduce four independent variables \(A,B,C,F\), and for a single marker \(x\) define
\[
K_\Delta(x)=
  \sum_{\substack{m,n,m',n'\ge0\\ m'+n-m-n'=\Delta}}
  \frac{A^m B^n C^{m'}F^{n'}}{m!n!m'!n'!}\,x^{m-n}.
\]
By multiplying the three sums and applying the multinomial theorem,
\[
G_\alpha\odot G_\beta =
u!v!w!z!\,D^{s_\alpha}
[A^uB^vC^wF^z]\,K_\Delta(X)K_\Delta(Y)K_\Delta(Z). \tag{7}
\]
Indeed the shift by \(D^{s_\alpha}\) sends \(m-n\) to \(m-n+s_\alpha=m'-n'+s_\beta\) in each marker. The two ordinary marker monomials therefore agree exactly under the indicated restriction.

Group the terms in the single-marker sum by \(k=m+n'\), so \(m'+n=k+\Delta\). Another application of the binomial theorem gives
\[
K_\Delta(x)=(C+B/x)^\Delta
 \sum_{k\ge0}\frac{(AB+CF+ACx+BF/x)^k}{k!(k+\Delta)!}.
\]
For \(\Delta\ge0\), the series and infinite product of \(J_\Delta\), the Bessel function of the first kind, give
\[
\sum_{k\ge0}\frac{l^k}{k!(k+\Delta)!}
  =\frac{1}{\Delta!}\prod_{j\ge1}(1+\rho_{\Delta,j}l),\qquad
\rho_{\Delta,j}=\frac4{j_{\Delta,j}^2}>0,
\]
where \(j_{\Delta,j}\) is the \(j\)-th positive zero of \(J_\Delta\). There are infinitely many such zeros. The product at \(l=1\) gives summability of the positive weights, and comparison in degree one gives \(\sum_j\rho_{\Delta,j}=1/(\Delta+1)\). See [DLMF 10.2.2](https://dlmf.nist.gov/10.2.E2) and [DLMF 10.21.15](https://dlmf.nist.gov/10.21.E15).

The prefactors \((C+B/x)^\Delta\), multiplied over the markers, give the \(\Delta\)-th power of the Laurent polynomial
\[
Q=C^3+C^2B E_2/D+CB^2 E_1/D+B^3/D.
\]
For each \(j\), set \(\rho=\rho_{\Delta,j}\), \(g=1+\rho(AB+CF)\), \(h=\rho AC\), and \(k=\rho BF\). The remaining three factors with the same \(j\) group into
\[
\begin{aligned}
\prod_{x\in\{X,Y,Z\}}(g+hx+k/x)
={}& g^3-3ghk +h(g^2-2hk)E_1+k(g^2-2hk)E_2/D\\
&+gh^2E_2+gk^2E_1/D+ghkE_1E_2/D\\
&+h^3D+k^3/D+h^2kE_2^2/D+hk^2E_1^2/D. \tag{8}
\end{aligned}
\]
For example, the mixed term of degree \(ghk\) uses \(\sum_{i\ne j}X_i/X_j=E_1E_2/D-3\). The term of degree \(h^2k\) uses \(D\sum_i X_i^{-2}=E_2^2/D-2E_1\), and the term of degree \(hk^2\) uses \(\sum_i X_i^2/D=E_1^2/D-2E_2/D\). These account for all subtractions in (8).

Put \(l_1=\rho AB,\ l_2=\rho CF\), so \(g=1+l_1+l_2\) and \(hk=l_1l_2\). Then
\[
\begin{aligned}
g^2-2hk&=1+2(l_1+l_2)+l_1^2+l_2^2,\\
g^3-3ghk&=1+3(l_1+l_2)+3(l_1^2+l_1l_2+l_2^2)+l_1^3+l_2^3 .
\end{aligned}
\]
Consequently (8) is a polynomial with nonnegative coefficients in \(A,B,C,F,E_1,E_2,D,D^{-1}\), viewed as Laurent in \(D\). Its monomial support is the same for every \(\rho>0\). The same nonnegativity holds for \(Q^\Delta\). The infinite product is coefficientwise convergent in the four auxiliary variables. For a fixed auxiliary degree only finitely many elementary Laurent monomials are possible, and the absolute sums over factor indices converge by \(\sum_j\rho_{\Delta,j}<\infty\): each nonconstant coefficient of (8) is a constant times a positive power of \(\rho\), or a finite sum of such terms. Thus (7) has nonnegative coefficients in \(E_1,E_2,D\), using algebraic independence to compare the Laurent expansion with the original symmetric polynomial. Equation (1) proves nonnegativity for every width-three input.

[WidthThreeSupport.lean](WidthThreeSupport.lean) models the finite product of the denominator-cleared norm factors in a multivariate coefficient list. `besselProduct_nonnegative` proves coefficientwise nonnegativity for any finite list of nonnegative integer weights. `besselProduct_pos_iff_unit_weights` proves that strictly positive integer weights give exactly the coefficient support of the same number of factors with weight 1. Each positive coefficient has a monomial witness by `coeff_pos_iff`. The infinite product and its coefficientwise convergence are handled in the analytic argument above.

## 3. Strict positivity throughout the dominance domain

For an oriented triple satisfying (2) and \(a\le b\), an elementary-basis coefficient is positive exactly when its monomial in (7) can be obtained by choosing one monomial from \(Q^\Delta\) and one from each of finitely many factors (8). All other factors contribute \(1\). This equivalence follows from convergence and nonnegativity of the product. In these selections the elementary exponents before the multiplication by \(D^{s_\alpha}\) are the input multiplicities of ones and twos, and \(T-s_\alpha\) for the exponent of \(D\).

The set of oriented triples with positive coefficient is closed under addition of the parameter vectors \((T,p,q,r,c,a,b)\). The input and output multiplicities, \(s_\alpha\), and \(\Delta\) all add under this operation. For two positive triples, multiply their witnesses from \(Q^{\Delta_1}\) and \(Q^{\Delta_2}\) to obtain one from \(Q^{\Delta_1+\Delta_2}\). Place the two finite collections of choices from (8) in disjoint sets of indices. The support of each factor is independent of \(\rho>0\), so the witnesses still apply with the parameters \(\rho_{\Delta_1+\Delta_2,j}\). Their auxiliary and elementary exponents add as required.

The real cone defined by (2) and \(a\le b\) is cut out by thirteen homogeneous linear inequalities. The functional \(d=2r+c\) is strictly positive on every nonzero point of the cone, and the section \(d=1\) is bounded, by (2). Therefore the cone is generated by the rays through the vertices of that section. Each vertex has at least six independent active homogeneous inequalities in addition to \(d=1\). To enumerate the primitive integer rays, intersect the kernels of each set of six independent boundary equations, take the primitive generator in each direction, and keep those satisfying all inequalities. Exact elimination gives the following degrees, with repetition:
\[
1,\quad 2,2,2,\quad 3,3,3,3,3,\quad 4,4,4,\quad 6,6,6.
\]
The accompanying script performs the elimination over \(\mathbb Q\).

By the convex form of Carathéodory's theorem on the section \(d=1\), every point of the cone is a nonnegative real combination of at most seven distinct primitive rays. If a nonzero integer point cannot have a primitive ray subtracted while staying in the cone, all the coefficients in such a combination are less than one. Its degree is strictly less than the sum of the seven largest listed degrees, which is \(33\). Thus to prove strict positivity everywhere, it suffices to verify positivity on the fifteen primitive rays and the nonzero integer points of degree at most \(32\) from which no ray can be subtracted. Induction on degree then uses closure under addition. Degree zero has coefficient one.

The script `verify_strict_three.py` enumerates all oriented dominance-allowed triples through degree \(32\) using width-three partitions and tests ray subtraction by comparing the thirteen integer slacks. The irreducible points have the following distribution.

| Degree | 3 | 4 | 6 | 9 | 12 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Nonzero points from which no ray can be subtracted | 2 | 1 | 7 | 1 | 1 |

It checks the resulting twelve points and fifteen rays by exact binary-margin matrix inversion. All twenty-seven coefficients are strictly positive. This proves strict positivity for all \(T\) with a finite exact computation. The Bessel product proves nonnegativity independently of the finite computation.

## 4. Two-variable layers

Let \(H_L(k)\) be the coefficient of \(P^k S^{d-L-2k}\) in the \(Z^L\) layer of the left side of (1), written in \(S,P\). It is zero when the indicated exponent of \(S\) is negative. The \(Z^L\) layer of \(G_\alpha\) is
\[
\sum_{i=0}^{L-p}
 {r-a-p\choose i}{U-p\choose L-p-i}\,P^{r-a-i}S^{U-L+2i}.
\]
Terms with an out-of-range binomial are omitted, and the layer is zero for \(L<p\). The corresponding formula for \(G_\beta\) uses \(q,b,V,j\).

For homogeneous \(P^iS^{D-2i}\) and \(P^jS^{D-2j}\), the coefficient of \(P^kS^{D-2k}\) in their ordinary \(X,Y\) coefficientwise product is
\[
\frac{(D-2i)!(D-2j)!}{(D-i-j)!(D-2k)!(k-i)!(k-j)!}. \tag{3}
\]
The coefficient is zero if \(k<i,\ k<j\), or \(2k>D\). To see this, take \(i\le j\) and compare the coefficients at \(X^{j+l}Y^{D-j-l}\). The binomial product there is
\({D-2i\choose l+j-i}{D-2j\choose l}\), equal by factorial cancellation to
\((D-2i)!(D-2j)!/(D-i-j)!^2\) times \({D-i-j\choose l}{D-i-j\choose D-2j-l}\).
The latter product is obtained from \([z^{D-2j}](1+tz)^{D-i-j}(1+z)^{D-i-j}\) at \(t^l\). Writing the product as \((1+(1+t)z+tz^2)^{D-i-j}\) and choosing \(k-j\) quadratic factors gives (3). The same cancellation is checked in the companion Lean theorem.

Now set \(k=r+s\). Multiply the two layer binomials for each output by (3), using \(D=d-L,\ i_{\mathrm{row}}=r-a-i,\ j_{\mathrm{row}}=r-b-j\). Write \((x)_{\underline n}=\prod_{h=0}^{n-1}(x-h)\), including \((x)_{\underline 0}=1\). Cancelling factorials yields
\[
H_L(r+s)=
\sum_{i=0}^{L-p}\sum_{j=0}^{L-q}
\frac{(U-p)!(V-q)!(r-a-p)_{\underline i}(r-b-q)_{\underline j}
 (U-L+2i)_{\underline i}(V-L+2j)_{\underline j}}
{i!(L-p-i)!\,j!(L-q-j)!\,(M-L+i+j)!\,(c-L-2s)!\,(a+s+i)!\,(b+s+j)!}. \tag{4}
\]
For this factorial formula retain only terms with valid original layer binomials and valid indices in (3).

## 5. Recovering an elementary-basis coefficient

Treat \(E_1,E_2\) as independent and \(E_3\) as the series variable, over the field \(\mathbb Q(E_1,E_2)\). With
\[
P(z)=E_2-z(E_1-z),
\]
the identity \(E_3=zP(z)\) has a unique series solution \(z\) with zero constant term, since \(P(0)=E_2\) is invertible. A monomial \(Z^LP^kS^{d-L-2k}\) in the layer expansion becomes \(z^LP(z)^k(E_1-z)^{d-L-2k}\). Changing variables in the coefficient residue gives its contribution at \(E_3^T\) as
\[
[z^{T-L}]\,(E_1-z)^{d-L-2k}P(z)^{k-T}
       \left(1+\frac{zP'(z)}{P(z)}\right).
\]
Indeed the residue substitution multiplies by \((zP(z))'\). Formal residue invariance follows by checking powers of \(E_3\). For powers other than \(-1\) the substituted expression is a derivative, and for power \(-1\) the logarithmic derivative of \(zP(z)\) has residue one.

We need \(E_2^{r-T}E_1^{c-T}\). The number of reductions of the \(E_2\) exponent is \(s=k-r\), so \(s\ge0\). Each reduction costs at least one \(z\), so \(s\le T-L\). Homogeneity fixes the remaining \(E_1\) exponent. Put \(N=T-L-s,\ A_s=r+s-T,\ B_{L,s}=c-L-s\), and define
\[
J_{T,L,s}=
{A_s\choose s}{B_{L,s}\choose N}
+\mathbf{1}_{s\ge1}{A_s-1\choose s-1}{B_{L,s}\choose N}
+\mathbf{1}_{s\ge1,N\ge1}{A_s-1\choose s-1}{B_{L,s}-1\choose N-1}.
\]
An absent term means zero. Expand \(P(z)\) as \(E_2-z(E_1-z)\) and \(zP'(z)\) as \(-z(E_1-z)+z^2\). The three terms come respectively from the \(1\), \(-z(E_1-z)/P(z)\), and \(z^2/P(z)\) parts of the residue factor. In the first two parts the remaining power of \(z\) from binomial expansion of \(E_1-z\) is \(N\), and in the third part it is \(N-1\). All three terms have sign \((-1)^{T-L}\). Thus
\[
 C^\lambda_{\alpha,\beta}
 =\sum_{L=\max(p,q)}^T(-1)^{T-L}
       \sum_{s=0}^{T-L} J_{T,L,s}\,H_L(r+s). \tag{5}
\]
If \(c-L-2s<0\) the layer has no corresponding monomial and contributes zero.

## 6. Clearing denominators and proving strict positivity

Scale (5) by the positive factor
\[
D_T=\frac{(T!)^3\,c!\,(M+T)!\,(a+T)!\,(b+T)!}{(U-p)!\,(V-q)!}.
\]
Call the scaled coefficient \(F_{T,p,q}\). Replace each factorial ratio in \(D_TH_L(r+s)\) by a falling factorial. In (5) the resulting summand for \(L,s,i,j\) is
\[
\begin{aligned}
&\frac{(-1)^{T-L}(T!)^3 J^*_{T,L,s}}{(T-L)!\,i!(L-p-i)!\,j!(L-q-j)!}\\
&\quad{}\times(c)_{\underline{L+2s}}\,
 (r-a-p)_{\underline i}(r-b-q)_{\underline j}
 (U-L+2i)_{\underline i}(V-L+2j)_{\underline j}\\
&\quad{}\times(M+T)_{\underline{T+L-i-j}}
 (a+T)_{\underline{T-s-i}}(b+T)_{\underline{T-s-j}},
\end{aligned} \tag{6}
\]
where \(J^*_{T,L,s}=(T-L)!J_{T,L,s}\) is expressed by expanding its binomial coefficients in falling factorials. The displayed fraction excluding \(J^*\) and the sign is an integer: the two factorial pairs divide \(T!\) separately, and \((T-L)!\) divides a third \(T!\). The multipliers in \(J^*\) are also integers since the denominator factorial arguments sum to at most \(T-L\). Hence (6) defines an integer polynomial for every fixed \(T,p,q\).

The cleared expression also gives the correct zero at invalid indices. The factors starting at \(c,\ a+T,\ b+T\) vanish if \(c-L-2s,\ a+s+i,\ b+s+j\), respectively, is negative. Their starting values are nonnegative by (2). When all three tests pass, \(U-L+2i=(c-L-2s)+2(a+s+i)\) and \(V-L+2j=(c-L-2s)+2(b+s+j)\) are nonnegative, and their average is \(M-L+i+j\). The \(U-L+2i\) and \(V-L+2j\) falling factorials vanish if their upper arguments are less than \(i\) and \(j\), respectively, exactly the remaining single-row binomial restrictions. The \(r-a-p\) and \(r-b-q\) falling factorials enforce the double-row restrictions. Thus polynomial evaluation adds no spurious terms at the boundary.

Here is a finite covering of the domain (2) for each \(T,p,q\). Give \(a\) each fixed integer value from \(p-T\) through \(T-p-1\), and one unbounded range \(a\ge T-p\). Give \(b\) the corresponding split with \(q\) in place of \(p\).

- On a fixed range neither \(a+p\) nor \(b+q\), respectively, can raise the lower bound \(T\) for \(r\). An unbounded \(a\) or \(b\) cannot raise the lower bound for \(c\).
- With neither side unbounded, write \(r=T+z\). With one side unbounded, write its excess over \(T-p\) or \(T-q\) as \(u\) and use \(r=T+u+z\). In each case set \(c=c_0+w\), where \(c_0\) is the maximum of \(T\) and the constraints \(p-2a,\ q-2b\) from fixed sides only.
- With both sides unbounded, write their two excesses as \((u+v,u)\) or \((u,u+v)\) and set \(r=T+u+v+z,\ c=T+w\).

All four parameters \(u,v,z,w\) range over the nonnegative integers, including any unused parameters. These substitutions cover (2). Expand (6) exactly on each such range, and convert its polynomial to the basis
\[
{u\choose i_1}{v\choose i_2}{z\choose i_3}{w\choose i_4}.
\]
The conversion iterates \(x{x\choose k}=k{x\choose k}+(k+1){x\choose k+1}\), starting with \(1={x\choose 0}\). The certificate checks every resulting integer coefficient for nonnegativity and the constant coefficient for strict positivity. These signs imply \(F_{T,p,q}>0\) throughout that range. This is a finite calculation with symbolic polynomials in four variables.

## 7. Reductions and the range in the number of threes

Swapping \(\alpha,\beta\) leaves (1) unchanged. Also multiplication of both operands of a coefficientwise product by the marker monomial \(E_3^h=(XYZ)^h\) multiplies their product by \(E_3^h\). Thus if \(h=\min(p,q)\), subtracting \(h\) threes from the input and both outputs preserves the coefficient. This proves that the tests with \(p=0,\ 0\le q\le T\) suffice when checking every \(T\) through the desired bound.

For a second reduction let \(R=\max(\ell(\alpha),\ell(\beta))\), and apply \(f(X,Y,Z)\mapsto E_3^R f(1/X,1/Y,1/Z)\) to (1). This reverses each exponent \(\nu_i\) to \(R-\nu_i\), and therefore commutes with the coefficientwise product. Each operand is a polynomial of individual marker degree at most \(R\). Every nonzero term on the right has length at most \(R\) by dominance. Under this reversal, the shape \(\mu=(3^t,2^k,1^m)\) is replaced by \((3^{R-\ell(\mu)},2^m,1^k)\), as follows by substituting in \(E_1,E_2,E_3\). In the transformed triple the input has \(R-\ell(\lambda)\) threes and one output has zero threes. Dominance is preserved: the conjugate changes from \((\mu'_1,\mu'_2,\mu'_3)\) to \((R-\mu'_3,R-\mu'_2,R-\mu'_1)\). This gives a second sufficient condition for applying the bounded symbolic check.

For any \(T\), the last layer \(H_T(r)\) is strictly positive on (2). For the \(\alpha\) terms choose \(i=\max(0,-a,T-U)\), and for \(\beta\) choose \(j=\max(0,-b,T-V)\). To verify the first choice, \(i\le T-p\) follows from \(a\ge p-T\) and \(U\ge p\). Also \(i\le r-a-p\) follows from \(r\ge a+p,\ r\ge p,\ c+a\ge p\), with the last inequality following from \(c\ge T\) and \(a\ge p-T\). The choice ensures \(U-T+i\ge0\) and \(a+i\ge0\). The second choice satisfies the corresponding inequalities. Thus both layer binomials and the contribution (3) are positive, using \(c\ge T\). If \(p=T\) or \(q=T\), (5) consists of \(H_T(r)\) alone. The reversal gives the analogous result when one output has the same length as the input.

A direct proof from (5) would still have to control cancellation. Even the two highest layers cannot always be paired directly. For \(\lambda=(3^T)\) and \(\alpha=\beta=(1^{3T})\), take \(a=b=r=c=T\) and \(p=q=0\). At \(L=T-1\) only \(s=0\) is active and its multiplier is \(J_{T,T-1,0}=1\). Formula (4) gives
\[
H_T(T)=\frac{(3T)!^2}{(2T)!(T!)^4},\qquad
\frac{H_{T-1}(T)}{H_T(T)}=\frac{T^2}{2T+1}.
\]
Thus the top two signed terms have negative sum for every \(T\ge3\), including arbitrarily large \(T\) for which the two reductions give \(T\) and \(2T\), respectively. The next section proves positivity on this particular slice by a separate factorization.

## 8. The all-ones output pair in every width

For any partition \(\lambda\) of \(d\), the coefficient \(C^\lambda_{(1^d),(1^d)}\) is strictly positive. To prove this, use \(n\ge\lambda_1\) markers \(X_1,\ldots,X_n\), with \(E_j\) their elementary symmetric polynomials. The proof of (1) works verbatim with \(n\) columns. The marker polynomial for \((1^d)\) is \(E_1^d\), so the ordinary multinomial theorem gives
\[
\sum_{d\ge0}\frac{t^d}{(d!)^2}\left(E_1^d\odot E_1^d\right)
=\prod_{i=1}^n\sum_{k\ge0}\frac{(tX_i)^k}{(k!)^2}.
\]
Let \(j_{0,m}\) be the positive zeros of \(J_0\), and put \(\rho_m=4/j_{0,m}^2\). The series and product of \(J_0\) yield \(\sum_{k\ge0}v^k/(k!)^2=\prod_{m\ge1}(1+\rho_m v)\) with infinitely many strictly positive \(\rho_m\) and \(\sum_m\rho_m=1\). See [DLMF 10.2.2](https://dlmf.nist.gov/10.2.E2) and [DLMF 10.21.15](https://dlmf.nist.gov/10.21.E15).

Multiplying first over the markers rewrites the right side as \(\prod_{m\ge1}(1+\sum_{j=1}^n \rho_m^j t^j E_j)\). The coefficient of \(t^d\prod_j E_j^{m_j(\lambda)}\), where \(m_j(\lambda)\) counts parts equal to \(j\), is \(m_\lambda(\rho_1,\rho_2,\ldots)\). Indeed the factors selected for the parts must have distinct indices, with equal parts indistinguishable. These coefficient sums converge absolutely since \(\sum_m\rho_m=1\), and at least one selection contributes positively. By (1) the desired coefficient is \((d!)^2m_\lambda(\rho_1,\rho_2,\ldots)\). The empty partition gives one. For width three, removing common triples and reversing markers when applicable also proves the slice where both outputs are identical and have no parts of size two, or both are identical and have no parts of size one.

Positivity across all output pairs for \((r,2^A,1^B)\) with general \(r>3\) remains open in this work.

## 9. Reproduction

Use the following two exact certificate commands.

~~~sh
python3 -B verify_strict_three.py
python3 -B certify_three.py --reduced --newton 0 1 2 3 4 5 6 7
~~~

The first command verifies the finite checks for the all-width-three theorem in Section 3. The second verifies the independent symbolic proof through seven threes in Sections 4 through 7. The Newton run produced the following counts, with zero failures in each row.

| Threes | Affine cases | Nonzero Newton coefficients | Minimum constant coefficient |
| ---: | ---: | ---: | ---: |
| 0 | 2 | 2 | 1 |
| 1 | 14 | 540 | 4 |
| 2 | 48 | 6,911 | 384 |
| 3 | 116 | 36,904 | 3,732,480 |
| 4 | 230 | 128,949 | 13,377,208,320 |
| 5 | 402 | 350,266 | 4,514,807,808,000,000 |
| 6 | 644 | 805,014 | 128,726,200,221,696,000,000 |
| 7 | 968 | 1,642,440 | 450,008,259,402,217,291,776,000,000 |

Run the following from this directory with Python 3.9 or newer. The oracle commands look for `stanley_verify.py` beside the scripts, then in the adjacent research checkout. Use `--oracle PATH` to specify another copy of the reference verifier. The reference source is read directly.

```sh
python3 -B verify_three.py --degree 16
python3 -B verify_three.py --degree 24 --width-three-only
lean --version
lean TwoColumnIdentity.lean
lean ExtremeRankFactor.lean
lean ../07-oeis-a384350/WisemanA384350.lean
```

The oracle constructs and inverts the elementary-to-monomial matrix using independent binary-margin enumeration. It compares every ordered output pair in the selected range, including dominance zeros, with the formula. These finite matrix comparisons check the formula and implementation. The formula matched 3,294,995 ordered coefficient classes through degree 16 with unrestricted output widths. With output widths at most three it matched 976,847 ordered classes through degree 24, including cases with eight threes.

The repository root `lean-toolchain` pins Lean 4.36.0. All three Lean files use the default `Init` import only. [`ExtremeRankFactor.lean`](ExtremeRankFactor.lean) checks the denominator-cleared factor (8), its positive cancellation polynomials, and the matrix trace identities in arbitrary order. `StanleyTwoColumn.binomial_balance` proves the cross-multiplied identity in Section 4. `WisemanA384350.wiseman_A384350_iff` proves the subset-by-subset equivalence underlying the enumerative identity in [OEIS A384350](https://oeis.org/A384350). A strict partition is represented by a list of distinct positive parts. Comparison with the singleton family depends only on its parts, so ordering does not affect the equivalence. These theorems compile without proof placeholders or custom axioms.
