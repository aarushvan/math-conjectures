#!/usr/bin/env python3
"""Exact Laurent elementary certificate for two distinct marked Bessel factors."""

from collections import Counter, defaultdict
from itertools import permutations

from verify_generating import elementary_expansion, multiply


WIDTH = 4
ZERO_MARKER = (0,) * WIDTH


def marked_norm(weight_index, marked_index):
    """Expand one norm, differentiating its factor at a specified marker.

    Keys store exponents of (A, B, C, F, rho, sigma, X1, ..., X4).
    """
    weight = tuple(int(i == weight_index) for i in range(2))
    block = {(0,) * (6 + WIDTH): 1}
    for i in range(WIDTH):
        marker = tuple(int(i == j) for j in range(WIDTH))
        if i == marked_index:
            factor = {
                (0, 1, 0, 0) + weight + ZERO_MARKER: 1,
                (0, 0, 1, 0) + weight + marker: 1,
            }
        else:
            factor = {
                (0,) * (6 + WIDTH): 1,
                (1, 1, 0, 0) + weight + ZERO_MARKER: 1,
                (0, 0, 1, 1) + weight + ZERO_MARKER: 1,
                (1, 0, 1, 0) + weight + marker: 1,
                (0, 1, 0, 1) + weight + tuple(-v for v in marker): 1,
            }
        block = multiply(block, factor)
    return block


def verify():
    left = [marked_norm(0, i) for i in range(WIDTH)]
    right = [marked_norm(1, i) for i in range(WIDTH)]
    distinct = Counter()
    for i, j in permutations(range(WIDTH), 2):
        distinct.update(multiply(left[i], right[j]))

    # Clear Laurent powers with D^2 before converting each auxiliary slice.
    slices = defaultdict(dict)
    for exponents, coefficient in distinct.items():
        marker_powers = tuple(power + 2 for power in exponents[6:])
        assert min(marker_powers) >= 0
        slices[exponents[:6]][marker_powers] = coefficient

    elementary_terms = 0
    for auxiliary, ordinary in sorted(slices.items()):
        expansion = elementary_expansion(ordinary)
        assert all(value > 0 for value in expansion.values()), (auxiliary, expansion)
        elementary_terms += len(expansion)
    assert (len(slices), len(distinct), elementary_terms) == (424, 11306, 1198)
    print(f"Distinct marked Bessel factors: {len(slices)} auxiliary slices, "
          f"{len(distinct)} ordinary terms, {elementary_terms} positive elementary terms")


if __name__ == "__main__":
    verify()
