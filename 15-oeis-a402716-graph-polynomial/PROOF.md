# Proof of OEIS A402716

For a graph \(G\) and \(S\subseteq V(G)\), write

\[
q_G(S)=\sum_{T\subseteq S\, :\, T\text{ independent in }G}(-1)^{|T|},
\qquad F(G)=\#\{S\subseteq V(G):q_G(S)\ne0\}.
\]

The Boolean-lattice coefficient formula gives \(F(G)=1+f(G)\), since \(q_G(\varnothing)=1\). For \(1\le k\le n\), let \(A_k(n)\) be the candidate for \(1+a(n)\) using a clique of order \(k\) and balanced leaf counts. Explicitly, if \(n-k=k b+r\) with \(0\le r<k\), put

\[
A_k(n)=2^k-k+2^{k-1}\big((k+r)2^b-k\big),
\qquad A(n)=\min_{1\le k\le n} A_k(n).
\]

We prove that every connected graph on \(n\) vertices satisfies \(F(G)\ge A(n)\). Cliques with leaves attain equality for a minimizing \(k\). The proof uses finite integer checks and enumeration of connected cores of order at most seven. The standalone [verifier](verify_a402716.py) performs all of these checks without assuming the previously published terms.

## Reducing to a core with pendant leaves

Let \(C\) be a connected dominating set of \(G\), and let \(H=G[C]\). Choose a neighbor \(p(u)\in C\) for each \(u\notin C\). Construct \(G'\) by keeping \(H\) and making each \(u\notin C\) adjacent only to \(p(u)\). Then \(G'\) is connected and \(F(G')\le F(G)\).

To prove the inequality, fix \(U\subseteq V(G)\setminus C\) and set \(J=\{p(u):u\in U\}\). For \(D\subseteq C\), grouping the independent subsets according to their intersection with \(C\) gives

\[
q_G(D\cup U)=\sum_{T\subseteq D\, :\, T\text{ independent in }H}
(-1)^{|T|}q_G(U\setminus N_G(T)),
\]

where \(N_G(T)\) is the union of the open neighborhoods of vertices of \(T\). For \(G'\), the analogous summand vanishes unless \(T\supseteq J\), since any selected leaf whose designated neighbor is absent from \(T\) can be included or omitted with opposite signs. If \(J\) has an edge, there is no support in \(G'\) for this \(U\).

Now let \(J\) be independent. For each fixed \(R\subseteq C\setminus J\), vary \(L\subseteq J\) and take the alternating sum

\[
\sum_{L\subseteq J}(-1)^{|J|-|L|} q_G(R\cup L\cup U)
=(-1)^{|J|}q_H(R\setminus N_H(J)).
\]

Indeed, the alternating sum cancels every term indexed by \(T\) unless \(T\supseteq J\). Every such \(T\) dominates \(U\) in \(G\), so the remaining factor \(q_G(U\setminus N_G(T))\) is 1. The displayed value is also \(q_{G'}(R\cup J\cup U)\), the only entry of this family that can be nonzero in \(G'\). Whenever it is nonzero, an entry of the family is nonzero in \(G\). Summing over the disjoint families indexed by \(U,R\) proves the inequality. The argument includes \(U=J=\varnothing\).

Choose \(C\) of minimum cardinality. Write \(l_v\) for the number of leaves assigned to \(v\in C\). If \(|C|\ge2\) and \(v\) is a non-cut vertex of \(H\), then \(C\setminus\{v\}\) is connected and dominates \(v\). Some vertex outside \(C\) must have \(v\) as its sole neighbor in \(C\), since otherwise removing \(v\) would yield a smaller connected dominating set. This forces \(l_v\ge1\). If \(|C|=1\) and \(n\ge2\), its sole vertex also has at least one leaf. Thus if any core vertex \(v\) has \(l_v=0\), it is a cut vertex and every component of \(G'-v\) has order at least two. A singleton component would have to be a neighbor of \(v\) that is a leaf of \(G'\). It could neither be a leaf assigned to \(v\) nor be a vertex of degree one in \(H\), since such a core vertex is non-cut and has its own leaf.

## Counting support over a core

For any \(H\) and any leaf counts \(l_v\), write \(w_v=2^{l_v}-1\). If the selected leaves come from exactly the centers in a nonempty set \(J\), the selected core vertices must contain \(J\). For an independent \(J\) and \(D\supseteq J\), the alternating count is

\[
q_{G'}(D\cup U)=(-1)^{|J|}q_H(D\setminus (J\cup N_H(J))).
\]

This follows by grouping by the independent subsets of \(D\), which must contain \(J\) to avoid cancellation over the selected leaves. In particular, the contribution of a fixed nonempty independent \(J\) is

\[
\left(\prod_{v\in J}w_v\right)2^{|N_H(J)|} F(H-(J\cup N_H(J))). \tag{1}
\]

The choices on \(N_H(J)\) are free. The leaf-free contribution to \(f(G')\) is \(f(H)\). When \(H=K_k\), the nonempty independent sets are precisely the singletons, each with multiplier \(2^{k-1}\) in (1). Exactly the core subsets of size at least two have nonzero \(q_H\), apart from the empty set. Thus \(F(G')=2^k-k+2^{k-1}\sum_v(2^{l_v}-1)\) for this construction. If two leaf counts differ by at least two, moving one leaf from the larger group to the smaller strictly reduces the sum. This proves the upper bound \(A(n)\) and the stated balancing rule.

## When every core vertex has a leaf

Suppose every \(l_v\ge1\), let \(k=|C|\), let \(t\) be the number of vertices with \(l_v\ge2\), and let \(h=k-t\). Fix \(D\subseteq C\). For each maximal independent set \(J\) of \(H[D]\), (1) or its preceding identity guarantees \(\prod_{v\in J}w_v\) nonzero subsets with core part \(D\), since \(D\subseteq J\cup N_H(J)\). Different \(J\)'s give disjoint choices. Every vertex of \(D\) belongs to some such \(J\). For each \(J\), the product of its weights is at least the sum of the weights of its vertices with at least two leaves. Weights at vertices with one leaf are 1. If two or more vertices have at least two leaves, the inequality follows from \(xy\ge x+y+1\) for integers \(x,y\ge3\) and induction.

Summing these weights over all \(D\) counts each vertex with at least two leaves \(2^{k-1}\) times. For each nonempty \(D\) consisting only of vertices with one leaf, a maximal independent set additionally yields at least one nonzero choice with leaves. The leaf-free terms are disjoint from all these choices. Hence

\[
f(G')\ge 2^{k-1}\sum_{v\, :\, l_v\ge2}w_v + (2^h-1)+f(H). \tag{2}
\]

If \(h=0\), for each \(D\) of size at least two we can count one more term beyond its weight sum. If \(H[D]\) is complete, use its leaf-free term \(q_H(D)=1-|D|\). Otherwise a nonadjacent pair extends to a maximal independent set with at least two weights of size at least three, giving at least one extra in the product bound. It follows that \(f(G')\ge 2^k-k-1+2^{k-1}\sum_v w_v\), the value of the clique with those same leaves.

If \(h\ge1\) and \(t\ge3\), consider the clique with the \(t\) centers with at least two leaves and their original leaves, plus \(h\) extra leaves on each of any two distinct centers. Its order is \(n\). Subtract its \(f\) from the first term of (2) and divide by \(2^{t-1}\). The difference is

\[
(2^h-1)\left(\sum_{v\text{ not given extra leaves}}2^{l_v}-t\right)-2+\frac{t+1}{2^{t-1}},
\]

where the sum is over the remaining centers of that clique. The quantity in parentheses is at least \(4(t-2)-t=3t-8\). For \(t=3\) the difference is at least \(2^h-2\). For \(t\ge4\) it is positive. This gives \(F(G')\ge A(n)\) in both cases.

For \(t\le2\), (2) implies \(f(G')\ge 2^{\lfloor n/2\rfloor}-1\). For \(t=0\), use \(n=2h\). For \(t=1\) with leaf count \(l\ge2\), use \(2^l-1\ge2^{\lfloor(l+1)/2\rfloor}\) and \(n=2h+l+1\). For \(t=2\), use \(2^{l_1}+2^{l_2}-2\ge2^{\lfloor(l_1+l_2)/2\rfloor}\), since the larger of \(l_1,l_2\) is at least their average and the smaller is at least two. In this case \(n=2h+l_1+l_2+2\). For \(n\ge18\), the numerical bounds below give \(A(n)\le2^{\lfloor n/2\rfloor}\).

For \(n\le17\), use strong induction on \(n\) and replace \(f(H)\) in (2) by \(A(k)-1\), since \(k<n\). For each feasible \((n,t,h)\) with \(h\ge1\) and \(t\le2\), the total number of leaves at centers with at least two is \(n-t-2h\). The minimum sum of weights for those centers is obtained by balancing these leaves, by the same exchange as for a clique. `check_small_whiskered` checks this lower bound and computes the exact minimum using (1) in the ten cases where (2) is insufficient. Those cases use connected cores of order at most seven and test all choices of centers with at least two leaves and all their leaf allocations. The enumeration generates all connected cores by adjoining a vertex with a nonempty neighborhood to each smaller connected core. Completeness follows because any connected graph of order at least two has a non-cut vertex, for example a leaf of any spanning tree, so arises by this procedure. The least adjacency code among degree-sorted vertex permutations identifies the isomorphism classes. This establishes the required bound for all fully whiskered cores.

## When a cut vertex has no pendant leaf

Let \(v\) be the core cut vertex described above, and let the components \(G_i\) of \(G'-v\) have orders \(s_i\ge2\). For choices of subsets \(S_i\subseteq V(G_i)\), define \(a_i=q_{G_i}(S_i)\) and \(b_i=q_{G_i}(S_i\setminus N_{G'}(v))\). The two alternating sums according to whether \(v\) is selected are \(\prod_i a_i\) and \(\prod_i a_i-\prod_i b_i\). Thus \(F(G')\ge P=\prod_i F(G_i)\). By strong induction, \(P\ge \prod_i A(s_i)\).

For \(n\ge19\), if all \(s_i\le14\), the numerical bounds below give \(\prod_i A(s_i)\ge 2^{(n-1)/2}\ge A(n)\). Otherwise start with a part of size at least 15. Merge it with the other parts one at a time. For every merge except the last, use \(A(p)A(q)\ge A(p+q+1)\ge A(p+q)\), valid when \(p,q\ge2\) and \(\max(p,q)\ge15\). The final merge uses the stronger bound \(A(p+q+1)\) to include \(v\). This proves \(F(G')\ge A(n)\).

For \(n\le18\), use the following refinements. The edges incident to \(v\) give at least one additional supported subset per branch, so \(F(G')\ge P+\#\{i\}\). If one branch is a \(K_2\), then \(F(G')\ge2P\). To see this, fix all other branch choices and put \(a=\prod_{i\ne j}a_i\), \(b=\prod_{i\ne j}b_i\), where \(j\) is the two-vertex branch. For \(a\ne0\), two choices on that branch give nonzero support without \(v\). If \(v\) has one neighbor in that branch, selecting both endpoints gives \(-a\) with \(v\), and choosing the empty set or the adjacent singleton gives \(a-b\) or \(-b\), at least one nonzero. If \(v\) has both endpoints as neighbors, the empty set and the full edge give \(a,-a\) when \(b=0\), and the two singletons give \(-b\) when \(b\ne0\). This yields at least two additional choices with \(v\) per nonzero \(a\), proving the bound.

If all \(r\) branches are \(K_2\)'s, and \(d\) of them have both endpoints adjacent to \(v\), there are \(2^r\) choices with \(\prod a_i\ne0\), \(2^{r+d}\) with \(\prod b_i\ne0\), and \(2^d\) with both products nonzero. Choices with exactly one product nonzero also have nonzero support with \(v\). Consequently \(F(G')\ge 2^{r+1}+2^{r+d}-2^{d+1}\ge3\cdot2^r-2\).

`check_small_cuts` enumerates the partitions of \(n-1\) into parts \(s_i\ge2\) and applies these bounds with \(P\ge\prod_i A(s_i)\). The only remaining partitions are \((3,3),(3,4),(4,4)\), at orders 7, 8, 9, respectively. The verifier checks these directly by taking every connected graph of each branch order and every nonempty set of neighbors of \(v\) within that branch. It counts the two supported choices using the product formula for \(a_i,b_i\). This establishes the cut case for all \(n\le18\).

## Numerical bounds on the clique minimum

The sequence \(A(n)\) is nondecreasing. For \(k\le n\), the balanced value \(A_k(n+1)\ge A_k(n)\) follows by removing a leaf from any nonempty leaf group, and the new candidate \(A_{n+1}(n+1)=2^{n+1}-n-1\) is at least \(A_n(n)\). The verifier checks \(A(s)^2\ge2^s\) for \(2\le s\le14\). For the upper bounds, use the fixed core order four. Adding a leaf to each of the two smallest groups keeps the groups balanced. When the groups all have leaves, this operation gives \(A_4(n+2)\le2A_4(n)\). Indeed, if the increased groups have weights \(w_1,w_2\), the increment is \(8(w_1+w_2+2)\), at most \(12+8\sum_i w_i=A_4(n)\) since the other two weights are each at least one. The values at 18, 19, and 20 verify the bases for

\[
 A(n)\le2^{\lfloor n/2\rfloor}\quad(n\ge18),\qquad
 A(n)\le2^{\lfloor(n-1)/2\rfloor}\quad(n\ge19).
\]

It remains to prove the pair inequality

\[
A(p)A(q)\ge A(p+q+1)\qquad(2\le p\le q,\ q\ge15). \tag{3}
\]

First, for \(m\ge16\), with \(s=\sqrt m\), we have the bounds

\[
s\,2^{2s-4}\le A(m)\le 2s\,2^{2s}. \tag{4}
\]

For the upper bound, take \(k=\lceil s\rceil\), whose largest balanced leaf count is at most \(k-1\). In the formula for \(A_k(m)\), write \(A_k(m)=2^{k-1}\sum_i 2^{l_i}-D_k\) where \(D_k=2^{k-1}(k-2)+k\ge0\). It follows that \(A_k(m)\le k2^{2k-2}\le2s2^{2s}\). For the lower bound, if \(k\le m/2\), the mean leaf count is at least one. Convexity of \(2^x\) gives \(\sum_i 2^{l_i}\ge k2^{m/k-1}\), and in particular subtracting \(k\) from this sum leaves at least half. Therefore

\[
 A_k(m)\ge k2^{k+m/k-3}.
\]

If \(k\ge s/2\), this is at least \(s2^{2s-4}\). If \(k<s/2\), let \(e=k+m/k-2s=(s-k)^2/k\ge s-k\ge2\). Then \(k2^e\ge k(1+e)\ge s\). Finally, if \(k>m/2\), use \(A_k(m)\ge2^k-k\ge2^{m/2-1}\ge s2^{2s-4}\). The last inequality follows from \(\log_2 s\le s-2\) and \(s^2/2-1\ge3s-6\) for \(s\ge4\). The logarithmic bound follows from equality at 4 and the derivative of \(s-2-\log_2 s\) being positive on \([4,\infty)\).

For \(p\ge64\), put \(m=p+q+1\). We have \(m\le3q\) and \(\sqrt p+\sqrt q-\sqrt m\ge 2\sqrt p-\sqrt{2p+1}\ge \sqrt p/2\). The first lower bound follows by rationalizing \(\sqrt{q+p+1}-\sqrt q\), which decreases with \(q\), and the second follows from \(2p+1\le9p/4\). By (4),

\[
\frac{A(p)A(q)}{A(m)}\ge\frac{\sqrt p\,2^{\sqrt p}}{512\sqrt3}\ge\frac4{\sqrt3}>1.
\]

For \(p\le63\) and \(q\ge1600\), choose a minimizing \(k\) for \(q\). Then \(12\le k\le q/2\). To see this, put \(s=\sqrt q\ge40\). The bound used in (4) gives \(A_k(q)\ge2^{q/11-2}\) if \(k\le11\), and \(A_k(q)\ge2^{q/2-1}\) if \(k>q/2\). Both exponents exceed \(3s-1\), whereas \(A(q)\le2^{3s-1}\) by (4) and \(\log_2 s\le s-2\).

Write \(b\ge1\) for the smallest balanced leaf count at this minimizing \(k\). If \(p=2\), add one leaf to each of three distinct vertices. The increase is at most \(3\cdot 2^{k-1}2^{b+1}\le k2^{k-1}(2^b-1)\le A(q)\), because \(k\ge12\) and \(b\ge1\). Hence \(A(q+3)\le2A(q)=A(2)A(q)\). For \(3\le p\le63\), add \(p+1\) leaves with at most \(r=\lceil(p+1)/12\rceil\) per center. Since \(D_k\le k2^{k-1}\le A(q)\), we get

\[
 A(p+q+1)\le 2^r A(q)+(2^r-1)D_k\le (2^{r+1}-1) A(q).
\]

`check_numerical_bounds` verifies \(2^{r+1}-1\le A(p)\) for these 61 values of \(p\). It also verifies (3) by integer arithmetic for the remaining range \(p\le63\), \(15\le q<1600\), \(p\le q\). This completes the numerical bounds.

## Induction and conclusion

For \(n=1\) the sole graph has \(F(G)=1=A(1)\). For \(n\ge2\), assume the result at all smaller orders and perform the connected-dominating-set reduction. Either all core vertices have leaves or some core cut vertex without a pendant leaf has branches of order at least two. The respective arguments give \(F(G)\ge F(G')\ge A(n)\). The explicit clique constructions attain \(A(n)\), so \(a(n)=A(n)-1\) for every \(n\).
