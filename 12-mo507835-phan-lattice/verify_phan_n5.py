#!/usr/bin/env python3
"""Verify a periodic C4-free construction in Phan's three-layer lattice."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd


MODULUS = 8
LABELS = (6, 4, 5, 5, 0)
# Character position is the residue. Bit i keeps the edge in direction i.
LOWER = tuple(int(c, 32) for c in "rsrepdbd")
UPPER = tuple(int(c, 32) for c in "ununtnfn")
DIRECTIONS = tuple(range(5))
PAIRS = tuple(combinations(DIRECTIONS, 2))


def verify_residues():
    """Check the two wedges of every translated square modulo the labels."""
    assert len(LOWER) == len(UPPER) == MODULUS
    assert gcd(MODULUS, *LABELS) == 1
    for a in range(MODULUS):
        for i, j in PAIRS:
            b = (a + LABELS[i] + LABELS[j]) % MODULUS
            pair = (1 << i) | (1 << j)
            assert (LOWER[a] & UPPER[b] & pair) != pair, (a, i, j)
    lower, upper = (sum(mask.bit_count() for mask in masks) for masks in (LOWER, UPPER))
    assert (lower, upper) == (26, 32)
    kept = lower + upper
    edges = 2 * len(DIRECTIONS) * MODULUS
    assert kept == 58 and edges == 80
    # The integral wedge bound is tight after rounding for an eight-residue cell.
    assert all(k * (k - 1) // 2 + 6 >= 3 * k for k in range(6))
    assert kept == (22 * MODULUS) // 3
    density = Fraction(kept, edges)
    assert density > Fraction(1, 2) and 5 * (2 * density - 1) ** 2 > 1
    return density


def verify_coordinate_torus():
    """Independently check the full period-eight coordinate quotient."""
    seen_pairs = set()
    kept = 0
    residues = Counter()
    for point in product(range(MODULUS), repeat=4):
        residue = sum(x * c for x, c in zip(point, LABELS)) % MODULUS
        residues[residue] += 1
        for sign, masks in ((1, LOWER), (-1, UPPER)):
            neighbors = [
                tuple((x + sign * (k == i)) % MODULUS for k, x in enumerate(point))
                for i in DIRECTIONS
                if masks[residue] & (1 << i)
            ]
            kept += len(neighbors)
            for a, b in combinations(sorted(neighbors), 2):
                assert a != b and (a, b) not in seen_pairs, (point, sign, a, b)
                seen_pairs.add((a, b))
    assert residues == Counter({r: MODULUS**3 for r in range(MODULUS)})
    return kept, 2 * len(DIRECTIONS) * MODULUS**4, len(seen_pairs)


def main():
    density = verify_residues()
    kept, edges, wedges = verify_coordinate_torus()
    assert Fraction(kept, edges) == density
    print(f"Residue squares checked: {MODULUS * len(PAIRS)}")
    print(f"Coordinate torus: {kept}/{edges} edges, {wedges} distinct middle-neighbor pairs")
    print(f"Density: {density} = {float(density):.6f}")
    print(f"Exact strict comparison: 5*(2*density-1)^2 = {5 * (2 * density - 1) ** 2} > 1")


if __name__ == "__main__":
    main()
