# 16: MO 325899, kernel of the power-sum to monomial transition matrix vs OEIS A129528

**Question (MO 325899).** R is defined by p_λ = Σ_μ R_{λμ} m_μ in degree n,
D is its diagonal, and d(n) = dim ker(R - D). Does d(n) equal A129528(n),
the number of Dyck paths with peak-abscissa sum n, for all n?

## Verdict

* **No divergence found.** d(n) = A129528(n) holds exactly (ranks over Q)
  for every n ≤ 30. That is 16 terms past the 14 in the question.
  - For n ≤ 25 this is computed directly from R - D, using both the matrix
    and its transpose, so it covers both the right and the left kernel.
  - For n ≤ 30 it is computed via a proved equivalent sparse derivation.
* **Proved upper bound in a larger range.** d(n) ≤ A129528(n) for every
  n ≤ 38.
* **Not proved for all n.** The full identity is reduced to two precise
  conjectures about the quadratic derivation D_0(c_k) = Σ_{i+j=k} c_i c_j
  (see `NOTES.md`, Section 4).
* **The coincidence has a structural explanation in the data.** A129528(n)
  equals Σ_ℓ [q^{n-ℓ}] Cat_ℓ(q), where Cat_ℓ(q) = [2ℓ,ℓ]_q/[ℓ+1]_q is
  MacMahon's q-Catalan. Exactly, for all n ≤ 26, the constants of D_0 of
  length ℓ number [q^{n-ℓ}] Cat_ℓ(q). So the match holds layer by layer
  (Dyck semilength corresponds to polynomial degree), not just in total.

## Proved results (details in `NOTES.md`)

1. **Kernels as fixed spaces.** The right kernel is isomorphic to the fixed
   space of the algebra automorphism σ: p_k/k ↦ h_k. The left kernel is
   isomorphic to the fixed space of the linear map τ: p_λ ↦ m̃_λ (augmented
   monomials).
2. **Lower bounds.** d(n) ≥ max(1, ⌊n/2⌋), from explicit two-part left-kernel
   vectors, and d(n) ≥ d(n-1).
3. **Reduction to a derivation.** σ = exp(δ) for a derivation δ with
   δ(B) = v(B), where v is the iterative logarithm of e^x - 1. In suitable
   coordinates, a multiple of δ is D(C) = C² + C³. So d(n) = dim ker D on
   weight n, which is a very sparse integer matrix.
4. **Degeneration.** d(n) ≤ Σ_ℓ dim ker(D_0 on length ℓ), where D_0(C) = C².
5. **Explicit constants.** The Hankel determinants det(c_{i+j+1}) are
   D_0-constants of weight r² (top coefficient of Cat_r). D_0 also has an
   equivalent divided-difference model on symmetric polynomials.

## Files

* `NOTES.md`: theorems with proofs, exact data table, conjectures, and open
  gaps.
* `verify_mo325899.py`: standalone Python 3 verifier with no dependencies and
  exact integer arithmetic.

```
python3 verify_mo325899.py                 # default (about 7 min): direct R - D for n <= 25,
                                           # derivation n <= 28, q-Catalan layers n <= 26
python3 verify_mo325899.py --quick         # n <= 16, about 1 s
python3 verify_mo325899.py --deriv-upto 30 # exact d(n) through n = 30 (about 15 min extra)
python3 verify_mo325899.py --modp-upto 38  # proved upper bound d(n) <= A129528(n), n <= 38
```

Exit code 0 means every check passed.

## Values

```
n       :  1  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18 19 20  21  22  23  24  25  26  27  28  29  30
d(n)    :  1  1  1  2  2  3  4  5  7  9 11 15 19 24 30 39 48 60 75 93 115 142 173 213 260 316 383 465 560 676
A129528 :  1  1  1  2  2  3  4  5  7  9 11 15 19 24 30 39 48 60 75 93 115 142 173 213 260 316 383 465 560 676
```
