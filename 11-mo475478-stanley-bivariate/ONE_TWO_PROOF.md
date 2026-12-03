# Width four with one part of size two across the outputs

Use the notation of [the width-four and extreme-rank proof](WIDTH_FOUR_AND_EXTREME_RANKS_PROOF.md), including the marker Hadamard identity (1), the kernel (3) and the norm (5).

**Theorem.** If the input has width at most four and the two outputs contain at most one part of size two in total, the coefficient is strictly positive whenever both outputs are dominated by the input. It vanishes outside that domain.

## 1. The marked kernel

The zero-twos case is already proved by the 48-generator certificate. With one two, exchange the outputs so the marked output is on the left. Write them as
$$
\alpha=(4^p,3^v,2,1^u),\qquad \beta=(4^q,3^z,1^w),\qquad
s=p+v,\quad s'=q+z,\quad \Delta=s-s'.
$$
We may assume `Δ ≥ 0`. Indeed, the rectangular complement from Section 4 of the width-four proof preserves coefficients, preserves the number of twos, and replaces `Δ` by `−Δ−1`. For an admissible triple the height of the rectangle can be the larger of the two output lengths.

Expand the marked factor `E_2 = Σ_{i<j} X_i X_j`. The extra unit at a selected marker `x` changes its matching condition from `a-b+s=c-f+s'` to `a-b+s+1=c-f+s'`, so the selected marker contributes `x K_{Δ+1}(x)` and the other markers contribute `K_Δ(x)`. The common external factor and extraction remain `D^s u!v!w!z! [A^u B^v C^w F^z]`.

Put `L(x) = AB + CF + ACx + BF/x`. The factorial series satisfies `f'_Δ(l)=f_{Δ+1}(l)` by termwise differentiation. Consequently
$$
x K_{\Delta+1}(x)=(C+B/x)^\Delta (B+Cx) f'_\Delta(L(x)).
$$
After removing the common prefactor `Q^Δ / (Δ!)^4`, the product for a chosen pair of markers expands by selecting one Bessel index for each of the two derivatives. At an unselected pair of marker and Bessel index, the factor is `1 + ρ L(x)`. At a selected pair it is `ρ(B+Cx)`. This follows either by differentiating the locally uniformly convergent product or by termwise coefficient extraction, since the Bessel weights are summable.

## 2. The two derivative assignments

The unmarked Bessel indices contribute the ordinary positive norms from (5). For the marked indices there are two cases.

- **The two derivatives use the same index.** The sum over pairs of distinct markers is the coefficient of `t²` in the norm after substituting `A+t` for `A`. Each marker factor is affine in `t`, so `[t²]` selects two distinct markers. Formula (5) has nonnegative coefficients in the auxiliary and Laurent elementary variables. Substitution and extraction preserve that property.
- **The derivatives use distinct indices.** Take an unordered pair of indices with weights `ρ,σ`, giving the two factors fixed names. The remaining expression is
  $$
  \sum_{i\ne j}\rho\sigma(B+CX_i)(B+CX_j)
    \prod_{m\ne i}(1+\rho L(X_m))
    \prod_{m\ne j}(1+\sigma L(X_m)).
  $$
  The [exact finite certificate](verify_one_two.py) multiplies the twelve ordered selections. It treats `ρ,σ` as independent indeterminates. After multiplying by `D²` to clear negative marker powers, it converts each of the 424 auxiliary-monomial slices to the elementary basis. The 11,306 ordinary terms give 1,198 positive elementary terms. For each slice, repeatedly removing the lexicographically leading monomial times the unique elementary product with that leading monomial is exact because the leading coefficient of that product is one, and the possible monomials are finite in each homogeneous slice. Dividing by `D²` preserves Laurent elementary nonnegativity.

The coefficient sums converge absolutely in each auxiliary degree: every selected index supplies at least one positive power of its weight, as does every nonconstant unmarked norm. The weight sequence is bounded and summable. There are only finitely many elementary exponents and degrees per factor at fixed auxiliary degree. The regrouping is therefore valid, and after the external shift and extraction the expression equals the symmetric marker Hadamard product, so algebraic independence eliminates negative powers of `D`. This proves nonnegativity.

The support of each norm and each marked group is independent of its strictly positive weight or weights. If a marked triple and an unmarked oriented triple have positive coefficients, they each have a finite product witness. Put the unmarked choices at indices disjoint from the marked witness, multiply the `Q` choices, and replace the weights by those for the new order. The auxiliary exponents, external shifts, and orders add. Thus the sum of the triples, formed by adding the multiplicities of each part in each shape, has positive coefficient.

## 3. Strict positivity certificate

Write the input conjugate as `(l₁,l₂,l₃,l₄)`, and allow a nonnegative left two-count `t` as a ninth cone coordinate alongside `(l₁,l₂,l₃,l₄,p,v,q,z)`. With `d = Σlᵢ`, the output conjugates are
$$
(d-3p-2v-t,\ p+v+t,\ p+v,\ p),\qquad
(d-3q-2z,\ q+z,\ q+z,\ q).
$$
Require weakly decreasing input columns, nonnegative multiplicities, `p+v ≥ q+z`, and all suffix dominance inequalities as in the unmarked cone. This gives exactly the oriented admissible triples on integer points at `t=1`. As before, `d=1` is a bounded section.

The exact ray enumeration in [the cone certificate](cone_certificate.py) gives 26 primitive rays. The 19 rays on `t=0` are the original unmarked rays. For each of the seven other rays, `d/t ≤ 8`. A section point uses at most nine distinct rays by Carathéodory's theorem. At `t=1`, at least one ray has positive `t`, and together the positive-`t` rays contribute at most 8 to the degree. If no unmarked ray can be subtracted, each unmarked coefficient is less than one. The eight largest unmarked ray degrees sum to 75, so such an integer point has degree below 83.

The script enumerates the integer triples through degree 82, retaining 36 that admit no unmarked ray subtraction. Their largest degree is 20. For each base case it checks the coefficient by both binary-margin inversion and direct marker expansion and verifies strict positivity. All other points admit a ray subtraction and the result has strictly smaller degree in the same slice. The added-back ray is positive by the unmarked certificate, and the support addition in Section 2 proves positivity by induction.

## Scope and reproduction

This extends the all-degree slice to outputs with zero or one two in total. For example, the interior triple with input `(4,4)` and outputs `(4,2,1,1)` and `(4,3,1)` has coefficient 28. The two boundary reductions continue to allow any number of twos. For general interior pairs with two or more twos, the [maximal-part layer recurrence](WIDTH_FOUR_AND_EXTREME_RANKS_PROOF.md#6-all-maximal-part-layers-from-products-in-one-fewer-marker) gives exact signed formulas at every layer. The full width-four scan checks 1,631,500 ordered classes in degrees 1 to 18, including 32,350 admissible width-four one-two classes and 106,326 single-four identities. General positivity beyond the finite range in the unresolved interior remains open.

~~~sh
python3 -B verify_one_two.py
python3 -B cone_certificate.py --one-two
python3 -B verify_width4.py --degree 18
~~~
