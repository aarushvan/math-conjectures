# A dimension-five counterexample to Phan's stronger density bound

[Phan's MathOverflow post](https://mathoverflow.net/questions/507835) proposes the upper bound `1/2 + 1/(2√n) + o_N(1)` for the maximum `C₄`-free density in the three-layer finite boxes. The construction below gives a limiting density of `29/40 = 0.725` for `n=5`. This exceeds the proposed bound `1/2 + 1/(2√5)`. For these boxes the maximum asymptotic density lies between `29/40` and `11/15`.

## The pattern and square check

On a site `a ∈ ℤ⁵` use the residue `r(a) = (6a₁+4a₂+5a₃+5a₄) mod 8`. In the lower layer an edge of direction `i` goes from `a` to `a+eᵢ`, and in the upper layer from `b` to `b−eᵢ`. Keep directions indexed by the set bits of the following masks, with bit zero corresponding to direction 1.

| Residue | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Kept per eight sites |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Lower | 27 | 28 | 27 | 14 | 25 | 13 | 11 | 13 | 26 |
| Upper | 30 | 23 | 30 | 23 | 29 | 23 | 15 | 23 | 32 |

Two distinct outer vertices in the same layer have at most one common middle neighbor. A square with endpoints on opposite layers has upper site `b=a+eᵢ+eⱼ` for distinct directions `i,j`. The candidate middle vertices are `a+eᵢ` and `a+eⱼ`. For each of the `8·10=80` residue and direction-pair choices, let `r=r(a)` and `s=r(b)=r+label(i)+label(j) mod 8`, with labels `(6,4,5,5,0)`. In each case either the lower mask at `r` or the upper mask at `s` lacks at least one of the two bits. The [Lean check](PhanFiniteBlocks.lean) verifies this finite test with `decide`. The [Python verifier](verify_phan_n5.py) also checks the full period-eight quotient in the first four coordinates by enumerating all kept pairs of middle neighbors. It finds 29,696 kept edges out of 40,960 and 39,936 distinct such pairs.

## Restriction to Phan's finite boxes

Let `P_{-,N}` and `P_{+,N}` denote the sites with coordinate sum `−1` and `+1`, respectively, and with all five coordinates bounded by `N` in absolute value. Negation gives the common size `S_N`. Every outer site has all five middle neighbors in Phan's box because the middle coordinates are bounded by `N+1`. The total edge count is exactly `10 S_N`.

On each layer, fix `a₁,a₂,a₄`. Since `a₅` is determined by the layer sum and `a₃`, the permitted `a₃` values form a possibly empty consecutive integer interval. In each complete block of eight such values, addition by 5 cycles through all residues. The lower mask keeps 26 edges per block and the upper mask keeps 32. A remainder of at most seven sites gives a bounded counting error on each fiber. The theorem `fiber_counts` in [the Lean file](PhanFiniteBlocks.lean) checks the complete block and tail decomposition for arbitrary integer starts and phases.

There are at most `(2N+1)^3` fibers per layer. Also `S_N=Ω(N⁴)`, since the first four coordinates can be chosen independently in `[−⌊(N−1)/4⌋,⌊(N−1)/4⌋]` with the fifth coordinate still bounded by `N`. Therefore the edge count is `(26+32)S_N/8 + O(N³)`, and the density tends to `58/80 = 29/40`. The square check survives restriction to the box. The strict comparison is exact because `29/40 > 1/2` and `5(2·29/40−1)² = 81/80 > 1`.

## Upper bound in dimension five

A kept wedge is a pair of kept edges incident at an outer site. For a site of kept degree `k`, the number of wedges is `binom(k,2) ≥ 3k−6` for every integer `0 ≤ k ≤ 5`. Each wedge corresponds to a square specified by its lower site and its two directions. The lower site is in `P_{-,N+1}` because for an upper wedge it is obtained by subtracting two distinct unit vectors from a site in `P_{+,N}`. There can be at most one kept wedge for each square, giving at most `10 S_{N+1}` wedges in total. Thus if `K` edges are kept,
$$
3K-12S_N\le 10 S_{N+1}.
$$
The difference `S_{N+1}−S_N` is `O(N³)` by fixing a boundary coordinate and using the layer sum to determine one of the four remaining coordinates. Dividing by `30S_N` yields the asymptotic upper bound `11/15`. The optimum inside this interval is open. On any translation-periodic model with `S` sites per layer and the same direction-indexed square constraints, the finite bound is `K ≤ ⌊22S/3⌋`, which the eight-residue pattern attains for `S=8`.

~~~sh
lean PhanFiniteBlocks.lean
python3 -B verify_phan_n5.py
~~~
