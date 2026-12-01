# Positivity for every hook

For every \(a\ge2,\ k\ge0\), all coefficients of \(\Phi(m_{(a,1^k)})\) in the bivariate monomial basis are nonnegative integers. For \(a=1\) the input is elementary and the result follows from the defining rule. We prove the hook statement for a more general substitution by weighted independence polynomials of finite simple graphs.

## A graph identity with positive coefficients

Give each vertex \(v\) a variable \(w_v\). Write
\[
 I_G(s)=\sum_{S\ {\rm independent}} s^{|S|}\prod_{v\in S}w_v .
\]
For induced subgraphs \(H\subseteq G\), set
\[
 R(G,H)=\frac{I_H(-t)}{I_G(-t)},\qquad
 D(G,H)=\frac{ I_G(u)R(G,H)-I_H(u)}{t+u}.
\]
The first quotient is a formal series in \(t\) because the denominator has constant term one. To interpret the second, the polynomial \(I_G(u)I_H(-t)-I_H(u)I_G(-t)\) vanishes at \(u=-t\), so divide this polynomial by \(u+t\) before inverting \(I_G(-t)\).

**Lemma.** Both \(R(G,H)\) and \(D(G,H)\) have nonnegative integer coefficients in the vertex weights and the series variables.

**Proof.** Induct on \(|V(G)|\) simultaneously for all induced \(H\). For \(G=H\), the two expressions are 1 and 0. Otherwise choose \(v\notin H\), let \(K=G-v\), and let \(J=G-N[v]\) where \(N[v]\) consists of \(v\) and its neighbors. Partitioning independent sets according to membership of \(v\) gives \(I_G(s)=I_K(s)+s w_v I_J(s)\). Hence
\[
 R(G,K)=\frac1{1-tw_vR(K,J)},\qquad R(G,H)=R(G,K)R(K,H).
\]
The geometric series and the inductive hypothesis prove positivity for \(R\). The same deletion identity gives
\[
 D(G,K)=w_v R(G,K)\bigl(I_J(u)+t D(K,J)\bigr).
\]
Indeed multiplying through by \((t+u)I_G(-t)\) gives \(w_v[u I_J(u)I_K(-t)+t I_K(u)I_J(-t)]\) on both sides. Finally,
\[
 D(G,H)=D(G,K)R(K,H)+D(K,H)
\]
by substituting the definitions. All factors on the right have nonnegative coefficients by the preceding identity for the single deletion and the inductive hypothesis on the smaller graphs. This proves the lemma, including the empty graph.

## The hook series

For an auxiliary alphabet \(z\), put \(E(s)=\prod_i(1+s z_i)\) and \(P(t)=E'(-t)/E(-t)=\sum_i z_i/(1-tz_i)\). The prime denotes differentiation in the argument of \(E\), followed by evaluation. The identity
\[
 \sum_{a\ge2,\,k\ge0}m_{(a,1^k)}(z)t^{a-2}u^k
 = E(u)\frac{P(t)-P(-u)}{t+u}
\]
holds first on finite alphabets, hence degreewise as an identity of symmetric functions. Indeed the summand indexed by \(i\) on the right simplifies to \(z_i^2\prod_{j\ne i}(1+uz_j)/(1-tz_i)\). It selects the unique variable of exponent \(a\) and the \(k\) distinct variables of exponent one.

Now substitute \([s^r]I_G(s)\) for \(e_r(z)\). Marking a vertex of each independent set gives \(I'_G(s)=\sum_v w_v I_{G-N[v]}(s)\). The hook series becomes exactly
\[
 \sum_{v\in V(G)} w_v D(G,G-N[v]).
\]
Its coefficients are nonnegative by the lemma.

## Specialization to Stanley's map

For finite alphabets \(x_1,\ldots,x_p\) and \(y_1,\ldots,y_q\), take vertices \((i,j)\in[p]\times[q]\). Two distinct vertices are adjacent unless their coordinates are strictly increasing in the same order. Give \((i,j)\) weight \(x_i y_j\). An independent set of size \(r\) has distinct row and column indices. Each choice of \(r\) rows and \(r\) columns gives exactly one independent set, pairing them in increasing order. Thus \([s^r]I_G(s)=e_r(x)e_r(y)\), as required.

Substitution of the vertex weights preserves nonnegativity. For fixed output shapes \(\alpha,\beta\), take \(p\ge\ell(\alpha)\), \(q\ge\ell(\beta)\). The coefficient of any ordinary monomial of those shapes equals its coefficient in the separately symmetric monomial basis. This proves the claim in all degrees. For example \(a=3,k=2\) gives an input of width three and length three.

The proof covers arbitrary hooks and the separate two-column formula gives all coefficients for every input of width at most two. The general assertion for other input shapes remains unresolved here. The graph lemma establishes only hook positivity for the general graph substitution.

## Computational checks

Run `PYTHONDONTWRITEBYTECODE=1 /usr/bin/python3 verify_hooks.py` in this directory. For every labeled graph on four vertices and every induced subgraph, the checker builds the two series from the positive recurrences and verifies their defining identities with four independent vertex weights through weight degree five. It checks the marked-vertex derivative separately. On the two-by-three grid it compares every ordinary hook coefficient through degree six with the elementary-basis oracle. Across all alphabets it also checks all 525,701 ordered hook coefficient classes of degrees one through fourteen against nonnegativity using that oracle.
