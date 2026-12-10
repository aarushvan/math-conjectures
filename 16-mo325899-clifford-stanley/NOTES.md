# MO 325899: dim ker(R - D) versus OEIS A129528

Status: **partial resolution**. The coincidence is confirmed by exact
computation well past n = 14 (no divergence through n = 30), one inequality
is reduced to a clean conjecture about a single quadratic derivation, and
several structural theorems are proved. A complete proof that
d(n) = A129528(n) for all n is **not** obtained. Every statement below is
labelled **Proved**, **Computed (exact)**, or **Conjecture**.

Notation. Λ^n is the degree-n part of the ring of symmetric functions over Q.
R is defined by p_λ = Σ_μ R_{λμ} m_μ, D = diag(R), d(n) = dim ker(R - D).
m(λ)! = Π_i m_i(λ)!, where m_i(λ) is the multiplicity of i in λ. The augmented
monomial is m̃_λ = m(λ)! m_λ. We write b_k = p_k / k and b_λ = Π b_{λ_i}.
For a partition λ, ℓ(λ) is its length.

Basic facts (standard, also machine-checked for n ≤ 9 in the verifier):
R_{λμ} is the number of maps f from the parts of λ to the positions of μ with
Σ_{f(i)=j} λ_i = μ_j. So R_{λμ} ≠ 0 iff μ is a coarsening of λ, and
R_{λλ} = m(λ)!. Hence R - D is strictly triangular and nilpotent. It is a
square matrix, so its left and right kernels have the same dimension d(n).

---------------------------------------------------------------------------

## 1. Computed (exact): the numbers

All ranks are exact ranks over Q, computed by fraction-free integer
elimination. No floating point and no modular arithmetic is used for these
values.

| n | p(n) | d(n) = dim ker(R - D) | A129528(n) |
|---|------|------------------------|------------|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 1 |
| 3 | 3 | 1 | 1 |
| 4 | 5 | 2 | 2 |
| 5 | 7 | 2 | 2 |
| 6 | 11 | 3 | 3 |
| 7 | 15 | 4 | 4 |
| 8 | 22 | 5 | 5 |
| 9 | 30 | 7 | 7 |
| 10 | 42 | 9 | 9 |
| 11 | 56 | 11 | 11 |
| 12 | 77 | 15 | 15 |
| 13 | 101 | 19 | 19 |
| 14 | 135 | 24 | 24 |
| 15 | 176 | 30 | 30 |
| 16 | 231 | 39 | 39 |
| 17 | 297 | 48 | 48 |
| 18 | 385 | 60 | 60 |
| 19 | 490 | 75 | 75 |
| 20 | 627 | 93 | 93 |
| 21 | 792 | 115 | 115 |
| 22 | 1002 | 142 | 142 |
| 23 | 1255 | 173 | 173 |
| 24 | 1575 | 213 | 213 |
| 25 | 1958 | 260 | 260 |
| 26 | 2436 | 316 | 316 |
| 27 | 3010 | 383 | 383 |
| 28 | 3718 | 465 | 465 |
| 29 | 4565 | 560 | 560 |
| 30 | 5604 | 676 | 676 |

* n = 1..25: rank of R - D computed directly from R, both the matrix and its
  transpose (right and left kernel). The question's values
  1,1,1,2,2,3,4,5,7,9,11,15,19,24 for n = 1..14 are reproduced exactly.
* n = 1..30: d(n) computed exactly through the equivalent sparse derivation of
  Theorem 5. For n ≤ 25 this agrees with the direct computation, which
  cross-checks Theorem 5.
* A129528(n) is computed three independent ways that agree for n ≤ 60:
  (i) a dynamic program over Dyck paths with peak-abscissa sum n;
  (ii) Hanna's generating function Σ_m x^m Π_{k=2}^m (1 - x^{m+k})/(1 - x^k);
  (iii) the 52 DATA terms of the OEIS entry.

**Verdict on the coincidence.** d(n) = A129528(n) for every n ≤ 30, and
d(n) ≤ A129528(n) for every n ≤ 38 (Corollary 7). There is **no divergence
at n ≥ 15** in the range checked. The agreement also holds in a finer bigraded
sense (Section 4), which makes an accidental coincidence very unlikely.

---------------------------------------------------------------------------

## 2. Proved: the two kernels as fixed spaces

**Theorem 1.**
(a) x ∈ Q^{Par(n)} lies in the right kernel of R - D iff
    Σ_μ x_μ h_μ = Σ_μ x_μ b_μ.
    Equivalently, the map x ↦ Σ x_μ b_μ is an isomorphism from ker(R - D)
    onto the fixed space (Λ^n)^σ of the algebra automorphism σ of Λ_Q
    defined by σ(b_k) = h_k.
(b) y lies in the left kernel iff P_y := Σ_λ y_λ p_λ satisfies τ(P_y) = P_y,
    where τ is the linear map p_λ ↦ m̃_λ.

*Proof.* (a) Under the Hall inner product, ⟨m_μ, h_ν⟩ = δ_{μν}, so
R_{λμ} = ⟨p_λ, h_μ⟩. Hence (Rx)_λ = ⟨p_λ, F⟩ with F = Σ x_μ h_μ. Write
F = Σ a_ν p_ν. Then ⟨p_λ, F⟩ = z_λ a_λ, while (Dx)_λ = m(λ)! x_λ. Since
z_λ = (Π_i λ_i) m(λ)!, the condition (R - D)x = 0 is equivalent to
a_λ = x_λ / Π λ_i for all λ, that is F = Σ x_λ b_λ. Both {b_k} and {h_k}
are free generating sets of Λ_Q, so σ is an automorphism, and
σ(Σ x_λ b_λ) = Σ x_λ h_λ.
(b) (yᵀR)_μ is the coefficient of m_μ in Σ y_λ p_λ, and (yᵀD)_μ = y_μ m(μ)!
is the coefficient of m_μ in Σ y_λ m̃_λ. ∎

Since h_k = Σ_{λ ⊢ k} b_λ / m(λ)! = b_k + (terms of length ≥ 2), σ - 1
strictly raises length in the b-basis. So σ is unipotent on each Λ^n.

**Theorem 2 (explicit left-kernel vectors; d(n) ≥ max(1, ⌊n/2⌋)).** The
vector e_{(n)} and the vectors e_{(a,b)} - e_{(n-1,1)}, for the two-part
partitions (a,b) ≠ (n-1,1), lie in the left kernel. Hence
d(n) ≥ max(1, ⌊n/2⌋).

*Proof.* τ(p_n) = m̃_n = p_n. For a two-part λ = (a,b),
p_a p_b = Σ_{i≠j} x_i^a x_j^b + p_{a+b} = m̃_{(a,b)} + p_n. So p_λ - m̃_λ = p_n
is the same for every two-part λ. ∎

**Theorem 3 (monotonicity).** d(n) ≥ d(n-1).

*Proof.* σ(b_1) = h_1 = p_1 = b_1. The fixed space of an algebra automorphism
is a subalgebra, and Λ_Q is a domain. So multiplication by b_1 injects
(Λ^{n-1})^σ into (Λ^n)^σ. ∎

---------------------------------------------------------------------------

## 3. Proved: reduction to a sparse derivation

**Theorem 4 (logarithm of σ).** Let f(x) = e^x - 1 and B(t) = Σ_{k≥1} b_k t^k.
1. σ^s(B) = f^{∘s}(B) coefficientwise for s = 0, 1, 2, ...
2. There is a derivation δ of Λ_Q, preserving each Λ^n, with
   ker(σ - 1) = ker δ on each Λ^n.
3. δ(B) = v(B), where v(x) = ∂_s f^{∘s}(x) at s = 0 is the iterative logarithm
   of e^x - 1:
   v = x²/2 - x³/12 + x⁴/48 - x⁵/180 + 11x⁶/8640 - x⁷/6720 + ...

*Proof.*
1. σ(B) = Σ_{k≥1} h_k t^k = exp(Σ p_k t^k / k) - 1 = f(B). Induction on s:
   σ^{s+1}(B) = σ(f^{∘s}(B)) = f^{∘s}(σ(B)) = f^{∘s+1}(B), because σ is a
   ring map acting on t-coefficients. Each t-coefficient is a finite
   expression.
2. Let N = σ - 1, which is nilpotent on Λ^n. Put σ^s := Σ_j C(s,j) N^j for
   s ∈ Q. The coefficients of f^{∘s}(x) are polynomials in s, because
   composition with f is a unipotent operator on Q[[x]]/(x^{K+1}). Both sides
   of σ^s(b_k) = [t^k] f^{∘s}(B) are polynomials in s that agree for s ∈ N,
   so they agree identically. The same argument applied to
   σ^s(ab) = σ^s(a) σ^s(b) shows that δ := d/ds σ^s at s = 0 is a derivation.
   Explicitly δ = Σ_{j≥1} (-1)^{j-1} N^j / j = N (1 - N/2 + N²/3 - ...). The
   second factor is invertible, so ker δ = ker N.
3. Differentiate part 1 at s = 0. ∎

The verifier recomputes v from the interpolation definition and checks Julia's
equation v(f(x)) = f'(x) v(x).

**Theorem 5 (normal form).** There is a weight-preserving algebra automorphism
of Λ_Q = Q[c_1, c_2, ...] (c_k of weight k), namely
C(t) := Σ c_k t^k = -g(B(t))/6 for an explicit series g(x) = x + O(x³), and a
nonzero constant κ, such that D := κδ acts by

    D(C) = C² + C³,  i.e.  D(c_k) = Σ_{i+j=k} c_i c_j + Σ_{i+j+l=k} c_i c_j c_l

with ordered sums over positive integers. Consequently
d(n) = dim ker(D restricted to the weight-n part A_n). This is a very sparse
integer matrix, and it is what makes n = 30 computable.

*Proof.* We seek g = x + Σ_{k≥3} g_k x^k with g'(x) v(x) = w(g(x)), where
w(y) = y²/2 - y³/12.
* At order x² both sides equal 1/2.
* At order x³ both sides equal -1/12, because v_3 = -1/12 and g_2 = 0.
* At order x^{k+1} for k ≥ 3, the unknown g_k appears with coefficient
  k/2 - 1 ≠ 0, and every other term involves only g_j with j < k. So g_k is
  uniquely determined.

Then C_0 := g(B) has coefficients b_k + (polynomial in b_1, ..., b_{k-1}),
so they are free weight-k generators. The chain rule for the derivation δ
gives δ(C_0) = g'(B) v(B) = w(C_0). Put C = -C_0/6 and D = -δ/3. Then
D(C) = (-1/3)(-1/6)(C_0²/2 - C_0³/12) = C² + C³. ∎

Remark: rescaling shows that D_β(C) = C² + βC³ has the same kernel
dimensions for every β ≠ 0. The value β = 0 is genuinely different: its
residue is 0, so it is not formally conjugate to the others.

---------------------------------------------------------------------------

## 4. Proved: the degeneration inequality, and the q-Catalan refinement

Let D_0(C) = C², so D = D_0 + D_1 with D_1(C) = C³. Grade A_n by length ℓ
(polynomial degree in the c's). D_0 maps A_{n,ℓ} to A_{n,ℓ+1}, and D_1 maps
A_{n,ℓ} to A_{n,ℓ+2}. Put

    k(n,ℓ) := dim ker(D_0 : A_{n,ℓ} → A_{n,ℓ+1}),   d_0(n) := Σ_ℓ k(n,ℓ).

**Theorem 6.** d(n) ≤ d_0(n). Equality holds iff, for every ℓ, every
D_0-constant of length ℓ is the lowest-length component of some D-constant.

*Proof.* Let F_ℓ be the span of the A_{n,ℓ'} with ℓ' ≥ ℓ. Taking the
length-ℓ component maps ker D ∩ F_ℓ into ker(D_0 on A_{n,ℓ}), because the
length-(ℓ+1) component of Df is D_0 f_ℓ. The kernel of this map is
ker D ∩ F_{ℓ+1}. Summing over ℓ gives the inequality. ∎

**Corollary 7 (proved for n ≤ 38).** d(n) ≤ A129528(n) for all n ≤ 38.

*Proof.* For any prime p, rank over F_p ≤ rank over Q, so k(n,ℓ) is at most
its mod-p analogue. The mod-p kernel dimensions (p = 2^61 - 1) sum to
A129528(n) for n ≤ 38 (reproduce with `--modp-upto 38`). Apply Theorem 6. ∎

**Theorem 8 (A129528 is a bigraded sum of q-Catalan numbers).**

    A129528(n) = Σ_{m≥0} [q^{n-m}] Cat_m(q),
    Cat_m(q) = [2m choose m]_q / [m+1]_q = Π_{k=2}^m (1 - q^{m+k})/(1 - q^k).

The m-th summand counts Dyck paths of semilength m. The proof is the identity
Π_{k=2}^m (1-q^{m+k})/(1-q^k) = [2m,m]_q/[m+1]_q applied to Hanna's
generating function, which is listed in OEIS A129528. The semilength
refinement is Deutsch's A129174 (row polynomial t^m [2m,m]/[m+1]). The
verifier also checks this refinement by brute force for m ≤ 11 and the full
sequence for n ≤ 60.

**Computed (exact).** For every n ≤ 26 and every ℓ:

    k(n,ℓ) = [q^{n-ℓ}] Cat_ℓ(q).

So in this range D_0 has exactly as many constants of length ℓ as there are
Dyck paths of semilength ℓ with peak-abscissa sum n. With the mod-p upper
bound this extends to totals through n = 38.

**Conjecture A (q-Catalan Hilbert series).** The algebra of constants of
D_0(C) = C² on Q[c_1, c_2, ...] has bigraded Hilbert series

    Σ_{n,ℓ} k(n,ℓ) q^n x^ℓ = Σ_{ℓ≥0} x^ℓ q^ℓ Cat_ℓ(q).

**Conjecture B (no jump).** d(n) = d_0(n) for all n. In other words, every
D_0-constant lifts to a constant of D_0 + D_1.

Conjectures A and B together imply d(n) = A129528(n) for all n. Conjecture A
alone, if proved, gives the unconditional bound d(n) ≤ A129528(n) for all n.

---------------------------------------------------------------------------

## 5. Structure of the kernel (proved facts and observations)

**Proposition 9 (Hankel determinants; proved).** For every r ≥ 1,
H_r := det(c_{i+j+1})_{0≤i,j<r} is a D_0-constant of weight r² and length r.
These are exactly the top-weight terms q^{ℓ(ℓ-1)} of Cat_ℓ(q).

*Proof.* exp(sD_0) acts by C ↦ C/(1 - sC), because D_0^j C = j! C^{j+1}.
Write the series M = C/t = Σ c_{k+1} t^k as a J-fraction
c_1/(1 - α_0 t - β_1 t²/(1 - α_1 t - ...)) over the fraction field. Then
1/C - s = (1 - (α_0 + s c_1) t - β_1 t²/...)/(c_1 t), so the flow changes only
α_0. By Heilermann's formula H_r = c_1^r Π_{i=1}^{r-1} β_i^{r-i}, which does
not involve α_0. So H_r is invariant under the flow, and D_0 H_r = 0. ∎
The verifier checks r ≤ 5 directly.

**Proposition 10 (divided-difference model; derivation in Section 6).**
Polarization along atomic measures (c_k = Σ_i λ_i x_i^k, multilinear part in
λ) identifies A_{·,ℓ} with symmetric polynomials φ = e_ℓ g in ℓ variables. It
identifies D_0 with

    (∇g)(x_1, ..., x_{ℓ+1}) = Σ_{i<j} (g(x̂_j) - g(x̂_i)) / (x_i - x_j),

where x̂_j means "all variables except x_j". So k(n,ℓ) is the dimension of
ker ∇ on symmetric polynomials of degree n - ℓ in ℓ variables. The verifier
checks dim ker ∇_ℓ = coefficients of Cat_ℓ(q) independently for ℓ ≤ 4. The
discriminant Π_{i<j}(x_i - x_j)² lies in ker ∇_ℓ. This follows from
Σ_j Res_{x_j} V(t)^{-2} = 0 for V(t) = Π(t - x_i), and is Heine's integral
form of Proposition 9.

**Observations (computed, not proved).**
* Constants of D_0 of length ℓ involve only c_1, ..., c_{2ℓ-1}
  (checked for n ≤ 20).
* ker D_0 is stable under the translation operator T(c_k) = (k-1) c_{k-1},
  which commutes with D_0. The constants are not all T-invariant.
* D_0 does **not** have maximal rank between length layers. For example
  D_0 : A_{13,4} → A_{13,5} is an 18 × 18 matrix with a 1-dimensional kernel.
  Correspondingly, the naive guess max_k p(n,k) (OEIS A002569) agrees with
  A129528 for n ≤ 12 but fails at n = 13 (18 versus 19). A129528 survives.
* Cat_ℓ(q) = Π_{k=2}^ℓ (1 - q^{ℓ+k})/(1 - q^k) is also the graded character
  of L_{(ℓ+1)/ℓ}(triv)^{S_ℓ} for the rational Cherednik algebra of S_ℓ, the
  "Catalan" quotient of Berest, Etingof and Ginzburg and of Gordon. That is,
  it is a complete intersection of degrees ℓ+2, ..., 2ℓ in Q[p̄_2, ..., p̄_ℓ].
  This suggests that ker ∇_ℓ is the inverse system of such a complete
  intersection. A naive version, "symmetric partial derivatives of the
  discriminant", was tested and is **false**.

---------------------------------------------------------------------------

## 6. Derivation sketch for Proposition 10

Let f ∈ A_{·,ℓ} have polarization φ(x_1, ..., x_ℓ). This is the multilinear
coefficient of λ_1 ⋯ λ_ℓ in f evaluated at c_k = Σ_i λ_i x_i^k, which is
C = Σ λ_i E_i with E_i = x_i t/(1 - x_i t). By the partial-fraction identity
E_a E_b = (b E_a - a E_b)/(a - b), the polarization of D_0 f (in ℓ + 1
variables) is

    2 ℓ! Σ_{i<j} (x_j φ(x_i, x̂_{ij}) - x_i φ(x_j, x̂_{ij})) / (x_i - x_j),

and with φ = e_ℓ g this equals 2 ℓ! e_{ℓ+1} ∇g. Polarization is injective on
each length layer, so ker D_0 on A_{·,ℓ} corresponds to ker ∇_ℓ.

---------------------------------------------------------------------------

## 7. What remains open

1. Conjecture A: a proof that ker ∇_ℓ (equivalently ker D_0 in length ℓ) has
   Hilbert series Cat_ℓ(q). This would give d(n) ≤ A129528(n) for all n.
2. Conjecture B: lifting D_0-constants to constants of C ↦ C² + C³.
   Equivalently, the rank of D_0 + βD_1 does not drop at β = 0.
3. If both hold, then asymptotically
   d(n) = A129528(n) ~ π e^{π√(2n/3)} / (3 · 2^{7/2} n^{3/2})
   (Kotesovec, OEIS), which is about c/√n times p(n).

Sources:
* OEIS A129528 (Deutsch; Hanna g.f.; Kotesovec asymptotics) and A129174:
  https://oeis.org/A129528
* The MathOverflow page itself could not be fetched from this environment.
  The problem statement used is the one supplied with the task, and the
  content of the Clifford-Stanley "non-conjecture" was not independently
  checked.
