#!/usr/bin/env python3
"""Exact checks and right null vectors for MO 325899. Standard library only."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from math import isqrt, lcm

from verify_mo325899 import (
    D_image, dyck_peak_bigraded, p_in_m_rows, partitions, rank_Z,
)


def truncated_ranks(n, counts):
    """Return dimensions, actual rank and predicted rank in PROOF.md, Section 5."""
    a, b = isqrt(n - 1) + 1, (n + 2) // 3
    layers = defaultdict(list)
    for mu in partitions(n):
        if a <= len(mu) <= b:
            layers[len(mu)].append(mu)
    index = {mu: (k, i) for k in layers for i, mu in enumerate(layers[k])}

    def images():
        for k in reversed(range(a, b)):
            # Omit cubic terms exactly when their target lies beyond the cutoff.
            for mu in reversed(layers[k]):
                yield {index[nu]: c for nu, c in D_image(mu, int(k + 2 <= b)).items()}

    sources = sum(len(layers[k]) for k in range(a, b))
    targets = sum(len(layers[k]) for k in range(a + 1, b + 1))
    predicted = sources - sum(counts[n, k] for k in range(a, b))
    return sources, targets, rank_Z(images()), predicted


def reduce_column(column, pivots):
    """Subtract pivot columns, tracking the source coefficients used."""
    residual = dict(column)
    used = Counter()
    while residual:
        lead = min(residual)
        if lead not in pivots:
            break
        image, source = pivots[lead]
        ratio = Fraction(residual[lead], image[lead])
        for key, value in image.items():
            residual[key] = residual.get(key, 0) - ratio * value
            if not residual[key]:
                del residual[key]
        for key, value in source.items():
            used[key] += ratio * value
    return residual, used


def layer(parts, length):
    """A basis of the quadratic kernel and a right inverse on its image."""
    pivots, basis = {}, []
    for mu in parts[length]:
        image, used = reduce_column(D_image(mu, 0), pivots)
        vector = {k: -v for k, v in used.items() if v}
        vector[mu] = 1
        if image:
            pivots[min(image)] = (image, vector)
        else:
            basis.append(vector)
    return basis, pivots


def check_vectors(n, counts, display=False):
    """Lift via the literal transition matrix, including the first exceptional case."""
    matrix = p_in_m_rows(n)
    parts = defaultdict(list)
    for mu in matrix:
        parts[len(mu)].append(mu)
    layers = {i: layer(parts, i) for i in range(1, n + 1)}

    def error(row, vector):
        return sum(v * vector.get(key, 0) for key, v in matrix[row].items() if key != row)

    vectors = []
    for i, (basis, pivots) in layers.items():
        assert len(basis) == counts[n, i], (n, i)
        assert all(mu[0] < 2 * i for vec in basis for mu in vec)
        if i < n and n < 3 * (i + 1) - 2:
            assert len(pivots) == len(parts[i + 1])
        # At equality only the very first correction can be obstructed.
        # Test it explicitly instead of assuming that it is soluble.
        if n > 3 * i + 4:
            continue
        for f in basis:
            vector = f.copy()
            for j in range(i + 2, n + 1):
                rhs = {}
                for row in parts[j]:
                    value = error(row, vector)
                    if value:
                        # Divide the Hall pairing by the diagonal, and use 2(S-I).
                        rhs[row] = Fraction(-2 * value, matrix[row][row])
                residual, correction = reduce_column(rhs, layers[j - 1][1])
                if residual and j == i + 2 and n == 3 * i + 4:
                    raise ArithmeticError(f"first obstruction nonzero at weight {n}, length {i}")
                assert not residual, (n, i, j)
                vector.update({k: v for k, v in correction.items() if v})
            assert all(error(row, vector) == 0 for row in matrix)
            vectors.append(vector)
            if display:
                print(f"  length {i}:", "  ".join(f"{mu}: {v}" for mu, v in vector.items()))
    expected = sum(counts[n, i] for i in parts if 3 * i + 4 >= n)
    assert len(vectors) == expected
    if n <= 16:
        assert expected == sum(counts[n, i] for i in parts)

    def integral(vec):
        scale = lcm(*(Fraction(v).denominator for v in vec.values()))
        return {k: int(scale * v) for k, v in vec.items()}

    assert rank_Z(map(integral, vectors)) == expected
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=16)
    parser.add_argument("--from-n", type=int, default=1)
    parser.add_argument("--vectors", type=int, help="print lifts through the first obstruction in this weight only")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run without -O so all checks are active")
    if args.vectors is not None:
        args.from_n = args.through = args.vectors
    if not 1 <= args.from_n <= args.through:
        parser.error("require 1 <= from-n <= through")
    counts = dyck_peak_bigraded(args.through)
    for n in range(args.from_n, args.through + 1):
        src, tgt, actual, predicted = truncated_ranks(n, counts)
        upper = sum(counts[n, k] for k in range(1, n + 1))
        dyson = sum(mu[0] - len(mu) in (0, 1) for mu in partitions(n))
        assert dyson == upper, (n, dyson, upper)
        if actual != predicted:
            raise ArithmeticError(f"weight {n}: deficit {actual - predicted}")
        print(f"n={n}: {src} sources, {tgt} targets, rank={actual}, d={upper}", flush=True)
        if n <= 16 or args.vectors:
            total = check_vectors(n, counts, display=args.vectors is not None)
            print(f"  {total} independent right null vectors checked against R-D")


if __name__ == "__main__":
    main()
