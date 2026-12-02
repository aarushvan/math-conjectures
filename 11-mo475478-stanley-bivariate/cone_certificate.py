#!/usr/bin/env python3
"""Enumerate dominance-cone generators in conjugate-partition coordinates."""

import argparse
import runpy
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations, product
from math import ceil, gcd, lcm
from pathlib import Path

from verify_generating import elementary_expansion, shape_poly


def load_oracle():
    return runpy.run_path(str(Path(__file__).resolve().with_name("stanley_verify.py")))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def scale(a, k):
    return tuple(k * x for x in a)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def sum_rows(rows):
    return tuple(map(sum, zip(*rows)))


def constraints(width, marked=False):
    # Coordinates: lambda's padded conjugate, then (# maximal, # penultimate)
    # for each output. The marked width-four cone appends the left count of twos.
    # Equal degree determines each output's number of ones.
    n = width + 4 + marked
    units = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    lam = units[:width]
    p, v, q, z = units[width:width + 4]
    degree = sum_rows(lam)
    left_middle, right_middle = add(p, v), add(q, z)

    def output(top, middle):
        first = sum_rows((degree, scale(middle, -(width - 2)), scale(top, -1)))
        return (first, *((middle,) * (width - 2)), top)

    left, right = output(p, left_middle), output(q, right_middle)
    if marked:
        twos = units[-1]
        left = (add(left[0], scale(twos, -1)), add(left[1], twos), *left[2:])
    rows = [
        *(add(a, scale(b, -1)) for a, b in zip(lam, lam[1:])),
        p, v, q, z,
        *([twos] if marked else []),
        add(left[0], scale(left[1], -1)),
        add(right[0], scale(right[1], -1)),
        add(left_middle, scale(right_middle, -1)),
    ]
    for output in (left, right):
        rows.extend(add(sum_rows(lam[i:]), scale(sum_rows(output[i:]), -1))
                    for i in range(1, width))
    return rows, degree


def null_line(rows):
    """Fraction-free elimination followed by rational back substitution."""
    a = list(map(list, rows))
    n = len(rows) + 1
    pivots = []
    for j in range(n):
        i = len(pivots)
        if i == len(rows):
            break
        pivot = next((k for k in range(i, len(rows)) if a[k][j]), None)
        if pivot is None:
            continue
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(i + 1, len(rows)):
            if a[k][j]:
                b = [a[i][j] * x - a[k][j] * y for x, y in zip(a[k], a[i])]
                content = gcd(*b) or 1
                a[k] = [x // content for x in b]
        pivots.append(j)
    if len(pivots) < len(rows):
        return None
    free, = set(range(n)) - set(pivots)
    line = [Fraction(0)] * n
    line[free] = Fraction(1)
    for i, j in reversed(list(enumerate(pivots))):
        line[j] = -dot(a[i], line) / a[i][j]
    integer = scale(line, lcm(*(x.denominator for x in line)))
    integer = tuple(map(int, integer))
    content = gcd(*integer)
    return tuple(x // content for x in integer)


def rays(rows, degree):
    result = set()
    for active in combinations(rows, len(degree) - 1):
        line = null_line(active)
        if line is None:
            continue
        if dot(line, degree) < 0:
            line = scale(line, -1)
        if all(dot(row, line) >= 0 for row in rows):
            result.add(line)
    return sorted(result)


def columns(shape, width):
    return tuple(sum(part >= i for part in shape) for i in range(1, width + 1))


def decode(point, width):
    lam = tuple(sum(column > i for column in point[:width]) for i in range(point[0]))
    d = sum(lam)
    shapes = [lam]
    for p, v in (point[width:width + 2], point[width + 2:]):
        shapes.append((width,) * p + (width - 1,) * v
                      + (1,) * (d - width * p - (width - 1) * v))
    return tuple(shapes)


def explore(width):
    rows, degree = constraints(width)
    ray_list = rays(rows, degree)
    degrees = sorted(dot(ray, degree) for ray in ray_list)
    limit = sum(degrees[-len(degree):]) - 1
    print(f"width={width}, rays={len(ray_list)}, degrees={Counter(degrees)}, bound={limit}",
          flush=True)
    return ray_list, limit


def encode(shapes, width):
    lam, alpha, beta = shapes
    return (*columns(lam, width), alpha.count(width), alpha.count(width - 1),
            beta.count(width), beta.count(width - 1))


def at_least(left, right):
    return all(a >= b for a, b in zip(left, right))


def output_slacks(shape, width):
    conjugate = columns(shape, width)
    return (shape.count(width), shape.count(width - 1), shape.count(1),
            *tuple(accumulate(reversed(conjugate)))[:-1])


def input_slacks(shape, width):
    return tuple(shape.count(i) for i in range(1, width + 1))


def irreducibles(width, ray_list, limit, oracle, marked=False):
    ray_data = [(input_slacks(lam, width), output_slacks(alpha, width),
                 output_slacks(beta, width),
                 tuple(accumulate(reversed(columns(lam, width))))[:-1],
                 sum(x >= width - 1 for x in alpha) - sum(x >= width - 1 for x in beta))
                for lam, alpha, beta in (decode(ray, width) for ray in ray_list)]

    @cache
    def orientation_mask(gap):
        return sum(1 << i for i, (*_, ray_gap) in enumerate(ray_data) if gap >= ray_gap)

    # The two outputs interact only through orientation. Split the remaining
    # subtraction checks into masks, one for each output.
    left_twos = int(marked)
    for size in range(1, limit + 1):
        shapes = list(oracle["partitions"](size, width))
        outputs = []
        for shape in shapes:
            if marked:
                twos = shape.count(2)
                if twos > 1:
                    continue
            elif not set(shape) <= {1, width - 1, width}:
                continue
            else:
                twos = 0
            outputs.append((shape, sum(part >= width - 1 for part in shape),
                            output_slacks(shape, width), twos))
        outputs.sort(key=lambda item: item[1])
        for lam in shapes:
            counts = input_slacks(lam, width)
            suffix = tuple(accumulate(reversed(columns(lam, width))))[:-1]
            candidates = []
            for index, (ray_counts, left, right, ray_suffix, _) in enumerate(ray_data):
                if at_least(counts, ray_counts):
                    candidates.append((1 << index, left[:3], right[:3],
                                       tuple(a - b for a, b in zip(ray_suffix, left[3:])),
                                       tuple(a - b for a, b in zip(ray_suffix, right[3:]))))
            left_eligible, right_eligible = defaultdict(list), defaultdict(list)
            for shape, weight, slacks, twos in outputs:
                margin = tuple(a - b for a, b in zip(suffix, slacks[3:]))
                if min(margin) < 0:
                    continue
                counts = slacks[:3]
                if twos == left_twos:
                    left_mask = sum(bit for bit, left, _, left_margin, _ in candidates
                                    if at_least(counts, left) and at_least(margin, left_margin))
                    left_eligible[weight, left_mask].append(shape)
                if twos == 0:
                    right_mask = sum(bit for bit, _, right, _, right_margin in candidates
                                     if at_least(counts, right) and at_least(margin, right_margin))
                    right_eligible[weight, right_mask].append(shape)
            for (left_weight, left_mask), left_shapes in left_eligible.items():
                for (right_weight, right_mask), right_shapes in right_eligible.items():
                    if left_weight < right_weight:
                        break
                    if not (left_mask & right_mask & orientation_mask(left_weight - right_weight)):
                        for alpha, beta in product(left_shapes, right_shapes):
                            yield lam, alpha, beta


def certify(width):
    oracle = load_oracle()
    ray_list, limit = explore(width)
    exceptions = list(irreducibles(width, ray_list, limit, oracle))
    print(f"width={width}, irreducibles={Counter(map(lambda t: sum(t[0]), exceptions))}",
          flush=True)
    generators = [decode(ray, width) for ray in ray_list] + exceptions
    minima = check_generators(width, generators, oracle)
    print(f"width={width}, positive generators={len(generators)}, minima={minima}", flush=True)
    return generators


def check_generators(width, generators, oracle):
    minima = {}
    for size in sorted({sum(lam) for lam, _, _ in generators}):
        shapes = list(oracle["partitions"](size, width))
        index = {shape: i for i, shape in enumerate(shapes)}
        _, columns_by_shape, inverse = oracle["basis_change"](shapes)
        for triple in (t for t in generators if sum(t[0]) == size):
            lam, alpha, beta = map(index.__getitem__, triple)
            value = sum(weight * columns_by_shape[j].get(alpha, 0)
                        * columns_by_shape[j].get(beta, 0) for j, weight in inverse[lam].items())
            left, right = shape_poly(width, triple[1]), shape_poly(width, triple[2])
            direct = elementary_expansion({powers: x * right[powers]
                                           for powers, x in left.items() if powers in right})
            assert value > 0 and value == direct.get(triple[0], 0), (triple, value)
            minima[size] = min(minima.get(size, value), value)
    return minima


def certify_one_two():
    width = 4
    rows, degree = constraints(width, marked=True)
    full_rays = rays(rows, degree)
    unmarked_rays = [ray[:-1] for ray in full_rays if not ray[-1]]
    old_rows, old_degree = constraints(width)
    assert unmarked_rays == rays(old_rows, old_degree)
    max_marked_degree = max(Fraction(dot(ray, degree), ray[-1])
                            for ray in full_rays if ray[-1])
    max_unmarked_degree = sum(sorted(dot(ray, old_degree) for ray in unmarked_rays)[-8:])
    # At most eight unmarked rays can occur. Each weight is strictly below one
    # if its ray cannot be subtracted from the point.
    limit = ceil(max_marked_degree + max_unmarked_degree) - 1
    assert (len(full_rays), max_marked_degree, limit) == (26, 8, 82)
    print(f"One-two cone: {len(full_rays)} rays, {len(unmarked_rays)} unmarked, "
          f"marked degree bound {max_marked_degree}, search through {limit}", flush=True)

    oracle = load_oracle()
    exceptions = list(irreducibles(width, unmarked_rays, limit, oracle, marked=True))
    counts = Counter(sum(lam) for lam, _, _ in exceptions)
    assert counts == {2: 1, 3: 1, 4: 1, 5: 3, 6: 2, 8: 9, 12: 4,
                      14: 3, 16: 3, 17: 1, 20: 8}
    for triple in exceptions:
        point = (*encode(triple, width), 1)
        assert all(dot(row, point) >= 0 for row in rows)
        assert not any(all(dot(row, add(point, scale((*ray, 0), -1))) >= 0 for row in rows)
                       for ray in unmarked_rays)
    print(f"One-two cone irreducibles: {dict(sorted(counts.items()))}", flush=True)
    minima = check_generators(width, exceptions, oracle)
    print(f"One-two cone: {len(exceptions)} positive base cases, minima={minima}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--one-two", action="store_true", help="certify the marked width-four slice")
    args = parser.parse_args()
    if args.one_two:
        certify_one_two()
    else:
        for width in (3, 4):
            certify(width)
