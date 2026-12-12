# A Dyck path upper bound for the Clifford-Stanley nullity

[The MathOverflow question](https://mathoverflow.net/questions/325899) asks
for as many independent null vectors as there are Dyck paths of peak sum
$n$. We prove the reverse bound in all degrees, and construct the requested
number of vectors on a range of semilengths. The remaining issue is a
lifting problem. This is a partial answer.

Write $R$ for the degree-$n$ transition matrix from power sums to monomial
symmetric functions, $D$ for its diagonal, and $d(n)$ for the nullity of
$R-D$ over $\mathbb Q$. Let $a_{n,l}$ count Dyck paths of semilength $l$
whose peaks have abscissas summing to $n$, and let $a_n=\sum_l a_{n,l}$
([A129528](https://oeis.org/A129528)). For every $n\ge1$ we have

$$
\boxed{\displaystyle
\sum_{3l+4>n} a_{n,l}\ \le\ d(n)\ \le\ a_n.}
$$

The argument identifies the exact space behind the upper bound. In
particular it proves Conjecture A in the earlier [notes](NOTES.md).
Section 5 gives an exact formula for the possible deficit. Section 6
proves that the limit inferior of $d(n)/a_n$ is at least $2/e$.

The two bounds in the box also apply to the weight-$n$ fixed space of
every substitution $C \mapsto C+uC^2+O(C^3)$ over the rationals with
$u\ne0$. In Sections 1 and 4 replace $2(S-I)$ by $(S-I)/u$. The upper
bound is attained for $C\mapsto C/(1-uC)$, the time-$u$ flow of $E$,
since $\exp(uE)-I$ is $E$ times an invertible operator on each weight.

## 1. The first nonzero layer

Use $c_i=p_i/i$ as independent variables of weight $i$ and length one,
and put $C(t)=\sum_{i\ge1}c_i t^i$. Let $A_{n,l}$ denote weight $n$,
length $l$. The automorphism $S$ sending $C$ to $\exp(C)-1$ sends $c_i$
to $h_i$. If $u=(u_\mu)$, then

$$
\langle p_\lambda,(S-I)\sum_\mu u_\mu c_\mu\rangle
= ((R-D)u)_\lambda.
$$

Indeed $h_\mu$ is Hall-dual to $m_\mu$, while
$\langle p_\lambda,c_\mu\rangle=\delta_{\lambda\mu}\prod_j m_j(\lambda)!$,
the diagonal count of permutations of equal parts. Thus the right kernel
is the fixed space of $S$.

Let $E$ be the derivation $E(C)=C^2$. The length-$l+1$ part of
$2(S-I)f$ for $f\in A_{n,l}$ is $Ef$, by expanding the substitution in
each factor. The lowest length of any fixed vector therefore gives a
vector in $K_{n,l}=\ker(E|_{A_{n,l}})$. More precisely the length filtration
induces injections from the associated graded pieces of the fixed space
into $K_{n,l}$. Consequently $d(n)\le\sum_l\dim K_{n,l}$.

## 2. Homogenizing a jet

Fix $l\ge1$ and set $r=2l$. Take two independent series
$U=\sum_{i\ge0}u_i t^i$, $V=\sum_{i\ge0}v_i t^i$, where the subscript is
the weight. Consider polynomials of ordinary degree $r$ in their coefficients,
invariant under both of the following operations.

* A constant matrix in $\mathrm{SL}_2$ acts on the column $(U,V)^T$.
* Both series are multiplied by the same scalar series $h(t)$ with $h(0)=1$.

**Lemma.** In weight $n$ this space is isomorphic to $K_{n,l}$ by
restriction to $(U,V)=(C,1)$.

**Proof.** The flow of $E$ sends $C$ to $C/(1-sC)$, as follows by
differentiating in $s$. For $f\in K_{n,l}$ set

$$
F(U,V)=v_0^{2l} f(W),\qquad W=U/V-u_0/v_0.
$$

Here $f(W)$ substitutes the positive coefficients of $W$. All operations
can be truncated after $t^n$. For a determinant-one matrix with rows
$(a,b),(c,d)$, put $z=cu_0/v_0+d$. On the common domain the new positive
part of the ratio is
$z^{-2}W/(1+(c/z)W)$, and the new denominator has constant term $v_0z$.
Length homogeneity and flow invariance cancel both changes. Scalar series
invariance is immediate.

The displayed expression initially has denominators only in $v_0$.
Applying the matrix $(U,V)\mapsto(-V,U)$ gives the same rational function
with denominators only in $u_0$. Since the two variables are coprime, $F$
is a polynomial. It has weight $n$ and ordinary degree $2l$.

Conversely, the diagonal torus forces degree $l$ in each row. Thus
$F(C,1)$ has length $l$. Acting by $(C,1)\mapsto(C,1-sC)$ and then
multiplying by $(1-sC)^{-1}$ proves flow invariance. Finally, on $v_0\ne0$,
multiply by $v_0/V$ and subtract $(u_0/v_0)$ times the second row from
the first. The result is $(v_0W,v_0)$. Homogeneity recovers the displayed
formula, proving injectivity as well as surjectivity. $\square$

## 3. Counting the invariant polynomials

Polarize a degree-$r$ polynomial in the column of series to a symmetric
$r$-linear form. In total weight $n$ this pairs with the degree-$n$ part
of

$$
(\mathbb Q^2)^{\otimes r}\otimes
\mathbb Q[z_1,\ldots,z_r].
$$

In slot $i$, a column vector times $t^j$ is represented by that vector
times $z_i^j$. The symmetric group permutes slots and variables together.
Differentiating simultaneous scalar multiplication by $\exp(s t^j)$,
$j\ge1$, says precisely that the form kills multiples of
$\sum_i z_i^j$. Conversely these infinitesimal conditions imply invariance
by exponentiating and taking the truncated logarithm of $h$. In
characteristic zero the power sums generate the positive symmetric ideal
by Newton's identities. Thus the polynomial factor becomes the coinvariant
ring

$$
B_r=\mathbb Q[z_1,\ldots,z_r]/(e_1,\ldots,e_r).
$$

In particular $z_i^r=0$ by substituting $z_i$ into
$\prod_j(X-z_j)=X^r$ in $B_r[X]$. This proves the additional support bound
$f\in\mathbb Q[c_1,\ldots,c_{2l-1}]$ for every length-$l$ constant of $E$.

For completeness we compute the multiplicity without needing the graded
character theorem for the coinvariant ring. In
$((\mathbb Q^2)^{\otimes r}\otimes B_r)^{S_r}$ the torus weight $2a-r$
space is isomorphic to $B_r^{S_a\times S_{r-a}}$. Indeed a tensor word
with $a$ first-row entries has exactly this stabilizer, and its coefficient
determines the whole orbit. The Hilbert series of this space is

$$
\frac{(q)_r}{(q)_a(q)_{r-a}}={r\brack a}_q,
\qquad (q)_b=\prod_{j=1}^b(1-q^j).
$$

To see this, before quotienting, the two sets of elementary symmetric
generators give the denominator. The full $e_1,\ldots,e_r$ form a regular
sequence in the polynomial ring (a homogeneous system of parameters in
a polynomial ring is regular, and here the quotient is finite by $z_i^r=0$).
At each step multiplication by $e_j$ is injective on the previous quotient.
Taking block invariants preserves the resulting short exact sequence by
finite-group averaging, giving the factor $1-q^j$.

Every finite-dimensional rational $\mathrm{SL}_2$ representation decomposes
in characteristic zero into symmetric powers of the standard representation.
The trivial multiplicity is the dimension of weight zero minus that of
weight two, since every nontrivial even symmetric power contributes one
to each and odd powers contribute neither. Dualizing leaves this multiplicity
unchanged. Taking $r=2l$ gives

$$
\sum_n \dim K_{n,l}\,q^n
={2l\brack l}_q-{2l\brack l+1}_q
=q^l\prod_{j=2}^l\frac{1-q^{l+j}}{1-q^j}.
$$

This is also the major-index polynomial of standard tableaux of shape
$(l,l)$ by the standard $q$-hook-length formula. Record an up step for
each entry in the first row and a down step for each in the second.
The ballot condition is column increase, and descents are precisely peak
abscissas. Thus $\dim K_{n,l}=a_{n,l}$. In particular $l\le n\le l^2$
is necessary for a nonzero layer. This proves the upper bound.

## 4. Which layers lift automatically?

Let $b_{n,j}$ be the cokernel dimension of
$E:A_{n,j-1}\to A_{n,j}$ for $j\ge2$. By rank-nullity and Section 3,

$$
\sum_n b_{n,j}q^n =
\frac{q^{j-1}}{(q)_j}
\left[q-1+q^j+(1-q)\prod_{i=j}^{2j-2}(1-q^i)\right].
$$

Indeed the length-$i$ source series is $q^i/(q)_i$. In the bracket,
the linear terms of the product telescope after multiplication by $1-q$.
The first surviving term is $q^{2j-1}$ with coefficient one, and all
products of two different powers start at degree at least $2j+1$.
Consequently $E$ is onto in weight $n<3j-2$, with a one-dimensional
cokernel at $n=3j-2$.

Start with any $f_l\in K_{n,l}$. Its first possible error under $2(S-I)$
has length $l+2$. If $n<3l+4$, every target length $j\ge l+2$ is in the
surjective range. Cancel the length-$j$ error by adding a term of length
$j-1$ whose $E$-image is its negative. This leaves earlier lengths
unchanged and terminates at $j=n$. Applying the procedure to a basis in
each eligible layer gives independent fixed vectors by their lowest
lengths. Section 1 converts them into right null vectors, proving the
lower bound.

At $n=3l+4$ the first correction faces exactly one scalar condition.
Subsequent corrections are automatic. The first nonvacuous example is
$l=4$, $n=16$, where $K_{16,4}$ is one-dimensional. The verifier
solves the first correction for a basis of this space, then checks the
resulting vector and the 38 automatic lifts directly against $R-D$.
Run `python3 verify_lifting.py --vectors 16` to print their coordinates.

## 5. An exact, smaller test for equality

Set $a=\lceil\sqrt n\rceil$ and $b=\lfloor(n+2)/3\rfloor$. Use the
normal form $L(C)=C^2+C^3$ from [Theorems 4 and 5](NOTES.md).
It has the same nullity as $S-I$ and its first length increment is $E$.
Form the matrix $T_n$ of $L$ on source lengths $a,\ldots,b-1$, retaining
only target lengths $a+1,\ldots,b$. Empty ranges give zero. Then

$$
a_n-d(n)=\operatorname{rank} T_n -
\sum_{i=a}^{b-1}\big(\dim A_{n,i}-a_{n,i}\big).
$$

In fact a kernel vector cannot start below $a$. Its terms through length
$b-1$ solve the truncated equations. Conversely every truncated solution
extends by surjectivity in lengths $>b$, using the same cancellation as
in Section 4. The kernel of truncation consists of the automatic layers
of lengths $\ge b$, each counted in full. Subtracting dimensions yields
the formula, including the case $a\ge b$ where all layers lift.

The remaining open assertion is that the cubic part never increases this
truncated rank. An upper bound by itself does not give the independent
vectors requested on MathOverflow.

## 6. Dyson ranks and the asymptotic size of the gap

Let $N(m,n)$ count partitions of $n$ with Dyson rank $m$, the largest
part minus the number of parts. Then for $n\ge1$,

$$
a_n=N(0,n)+N(1,n).
$$

Indeed sum the difference of the two Gaussian polynomials in Section 3
over $l$. The first counts partitions in an $l$ by $l$ square, the second
those with height at most $l-1$ and width at most $l+1$. For a partition
of height $h$ and width $w$, the contributions cancel beyond the larger
of the two starting indices, leaving

$$
\max(h+1,w-1)-\max(h,w).
$$

This is $1$ for $w\le h$, zero for $w=h+1$ and $-1$ for $w\ge h+2$.
Pairing transposes proves the identity.

Put $T=\sqrt{6n}/\pi$ and write $p(n)$ for the partition number.
The fixed-rank case of [Dousse and Mertens, *Asymptotic formulae for
partition ranks*](https://arxiv.org/abs/1406.6848), Theorem 1.2, gives
$N(m,n)\sim p(n)/(4T)$ for each fixed $m$. Hence
$a_n\sim p(n)/(2T)$.

For a lower bound let $p_j(n)=\dim A_{n,j}$. The restriction of $S-I$
to length at least $j$ takes values in length at least $j+1$, so
$d(n)\ge\max_j p_j(n)$. The classical Erdős-Lehner theorem
([*The distribution of the number of summands in the partitions of a
positive integer*](https://doi.org/10.1215/S0012-7094-41-00826-8))
says that $h/T-\log T$ for a uniform random partition converges in
distribution to $G(x)=\exp(-e^{-x})$. In any fixed interval
$[-\epsilon,\epsilon]$ there are at most $2\epsilon T+1$ possible heights.
Averaging the corresponding layer sizes gives

$$
\liminf_{n\to\infty}\frac{T d(n)}{p(n)}
\ge \frac{G(\epsilon)-G(-\epsilon)}{2\epsilon}.
$$

Letting $\epsilon$ decrease to zero gives $G'(0)=1/e$. Thus

$$
\boxed{\frac{2}{e}\le\liminf_{n\to\infty}\frac{d(n)}{a_n}
\le\limsup_{n\to\infty}\frac{d(n)}{a_n}\le1.}
$$

This establishes the order of growth of the nullity without assuming the
conjectured equality. The lower estimate uses weak convergence only.
