#!/usr/bin/env python3
"""Exact finite support check for strict positivity in arbitrary width-three degree."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import runpy


def default_oracle():
    return Path(__file__).resolve().with_name("stanley_verify.py")

# Coordinates T, p, q, r, c, a, b, oriented by a <= b.
DIMENSION = 7
INEQUALITIES = (
    (0, 1, 0, 0, 0, 0, 0),        # p
    (0, 0, 1, 0, 0, 0, 0),        # q
    (1, -1, 0, 0, 0, 0, 0),       # T - p
    (1, 0, -1, 0, 0, 0, 0),       # T - q
    (1, -1, 0, 0, 0, 1, 0),       # T - p + a
    (1, 0, -1, 0, 0, 0, 1),       # T - q + b
    (-1, 0, 0, 1, 0, 0, 0),       # r - T
    (0, -1, 0, 1, 0, -1, 0),      # r - p - a
    (0, 0, -1, 1, 0, 0, -1),      # r - q - b
    (-1, 0, 0, 0, 1, 0, 0),       # c - T
    (0, -1, 0, 0, 1, 2, 0),       # c + 2a - p
    (0, 0, -1, 0, 1, 0, 2),       # c + 2b - q
    (0, 0, 0, 0, 0, -1, 1),       # b - a
)


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def primitive_null_direction(rows):
    """Find a primitive integer null vector if the kernel is one-dimensional."""
    rows = [list(map(Fraction, row)) for row in rows]
    pivots = []
    for col in range(DIMENSION):
        row = next((i for i in range(len(pivots), len(rows)) if rows[i][col]), None)
        if row is None:
            continue
        k = len(pivots)
        rows[k], rows[row] = rows[row], rows[k]
        rows[k] = [v / rows[k][col] for v in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][col]:
                rows[i] = [x - rows[i][col] * y for x,y in zip(rows[i], rows[k])]
        pivots.append(col)
    if len(pivots) != DIMENSION - 1:
        return
    free, = set(range(DIMENSION)) - set(pivots)
    v = [Fraction(0)] * DIMENSION
    v[free] = 1
    for col, row in zip(pivots,rows):
        v[col] = -row[free]
    scale = lcm(*(x.denominator for x in v))
    integers = tuple(int(scale * x) for x in v)
    primitive = gcd(*integers)
    return tuple(x // primitive for x in integers)


def primitive_rays():
    rays = set()
    for rows in combinations(INEQUALITIES, DIMENSION - 1):
        direction = primitive_null_direction(rows)
        if direction is None:
            continue
        for ray in (direction, tuple(-x for x in direction)):
            if all(dot(ray, row) >= 0 for row in INEQUALITIES):
                rays.add(ray)
    return sorted(rays)


def degree(point):
    return 2 * point[3] + point[4]


def shape_coordinates(shape):
    tops = shape.count(3)
    return tops, tops + shape.count(2)


def irreducible_triples(shapes, rays, size):
    """Enumerate allowed oriented triples from which no ray can be subtracted."""
    coordinates = [shape_coordinates(shape) for shape in shapes]
    ray_slacks = [tuple(dot(ray, row) for row in INEQUALITIES) for ray in rays]
    for index, (tops, r) in enumerate(coordinates):
        c = size - 2 * r
        possible = [
            (i, p, r - second)
            for i, (p, second) in enumerate(coordinates)
            if p <= tops and r - second >= p - tops
        ]
        for i, p, a in possible:
            for j, q, b in possible:
                if a > b:
                    continue
                point = (tops, p, q, r, c, a, b)
                slacks = tuple(dot(point, row) for row in INEQUALITIES)
                if not any(all(x >= y for x, y in zip(slacks, ray)) for ray in ray_slacks):
                    yield index, i, j


def verify(oracle_path):
    oracle = runpy.run_path(str(oracle_path))
    rays = primitive_rays()
    # At most seven independent rays in an inclusion-minimal conic representation.
    limit = sum(sorted(map(degree, rays), reverse=True)[:DIMENSION]) - 1
    print(f"Primitive rays: {len(rays)}, irreducible degree bound: {limit}", flush=True)
    ray_triples = {}
    for tops, p, q, r, c, a, b in rays:
        size = 2 * r + c
        shapes = (
            (3,) * tops + (2,) * (r - tops) + (1,) * (c - tops),
            (3,) * p + (2,) * (r - a - p) + (1,) * (c + 2 * a - p),
            (3,) * q + (2,) * (r - b - q) + (1,) * (c + 2 * b - q),
        )
        ray_triples.setdefault(size, []).append(shapes)

    checked_rays = checked_irreducibles = max_irreducible_degree = 0
    for size in range(1, max(limit, max(map(degree, rays))) + 1):
        shapes = list(oracle["partitions"](size, 3))
        index = {shape: i for i, shape in enumerate(shapes)}
        irreducibles = list(irreducible_triples(shapes, rays, size))
        ray_indices = [tuple(index[shape] for shape in triple)
                       for triple in ray_triples.get(size, ())]
        if not irreducibles and not ray_indices:
            continue
        _, columns, inverse = oracle["basis_change"](shapes)
        for lam, alpha, beta in irreducibles + ray_indices:
            coefficient = sum(
                factor * columns[j].get(alpha, 0) * columns[j].get(beta, 0)
                for j, factor in inverse[lam].items()
            )
            if coefficient <= 0:
                raise AssertionError((shapes[lam], shapes[alpha], shapes[beta], coefficient))
        print(f"d={size}: irreducible={len(irreducibles)} rays={len(ray_indices)}", flush=True)
        checked_irreducibles += len(irreducibles)
        checked_rays += len(ray_indices)
        if irreducibles:
            max_irreducible_degree = size
    if checked_rays != len(rays):
        raise AssertionError("Some primitive rays were not checked")
    print(f"Positive: {checked_rays} rays and {checked_irreducibles} nonzero irreducibles; "
          f"maximum irreducible degree {max_irreducible_degree}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--oracle", type=Path, default=default_oracle())
    verify(parser.parse_args().oracle)
