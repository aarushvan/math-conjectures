#!/usr/bin/env python3
"""Exact width-four boundary and maximal-part formulas, and a finite sign scan."""

import argparse
import runpy
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod
from pathlib import Path

from audit_edges import marker_coefficients


def load_oracle():
    return runpy.run_path(str(Path(__file__).resolve().with_name("stanley_verify.py")))


def lower_largest(shape, count):
    return tuple(sorted(filter(None, (*(p - 1 for p in shape[:count]), *shape[count:])),
                        reverse=True))


@cache
def lowerings(shape, count):
    """Decrement one box in each of count distinct rows, with multiplicity."""
    counts = Counter(shape)
    result = Counter()
    for choices in product(*(range(min(count, n) + 1) for n in counts.values())):
        if sum(choices) != count:
            continue
        lowered = tuple(part for (rank, n), k in zip(counts.items(), choices)
                        for part in (rank,) * (n - k) + (rank - 1,) * k if part)
        result[tuple(sorted(lowered, reverse=True))] += prod(
            comb(n, k) for n, k in zip(counts.values(), choices)
        )
    return result


def reverse(shape, height):
    return (4,) * (height - len(shape)) + tuple(4 - p for p in reversed(shape) if p < 4)


def top_boundary(lam, alpha, beta):
    top = lam.count(4)
    if alpha.count(4) != top:
        alpha, beta = beta, alpha
    assert alpha.count(4) == top
    target = lower_largest(lam, top)
    left = lower_largest(alpha, top)
    expanded = ((mu, mult) for mu, mult in lowerings(beta, top).items() if 4 not in mu)
    return sum(mult * marker_coefficients(3, left, mu).get(target, 0)
               for mu, mult in expanded)


def maximal_layers(alpha, beta, tops):
    """Recover coefficients with up to tops fours using only width-three products."""
    result = {}
    for layer in range(max(alpha.count(4), beta.count(4)), tops + 1):
        residual = Counter()
        left = lowerings(alpha, layer)
        right = lowerings(beta, layer)
        for (a, amult), (b, bmult) in product(left.items(), right.items()):
            if 4 in a or 4 in b:
                continue
            for tail, coefficient in marker_coefficients(3, a, b).items():
                residual[tail] += amult * bmult * coefficient
        for previous, coefficients in result.items():
            for tail, coefficient in coefficients.items():
                for lowered, count in lowerings(tail, layer - previous).items():
                    restored = (3,) * previous + lowered
                    residual[restored] -= coefficient * count
        current = {}
        for shape, coefficient in residual.items():
            if coefficient:
                assert shape[:layer] == (3,) * layer, (layer, shape, coefficient)
                current[shape[layer:]] = coefficient
        result[layer] = current
    return result


def verify(max_degree):
    oracle = load_oracle()
    totals = Counter()
    for d in range(1, max_degree + 1):
        shapes = list(oracle["partitions"](d, 4))
        _, columns, inverse = oracle["basis_change"](shapes)

        @cache
        def recover(a, b, tops):
            return maximal_layers(shapes[a], shapes[b], tops)

        for i, lam in enumerate(shapes):
            tops = lam.count(4)
            tail = lam[tops:]
            allowed = [oracle["dominates"](lam, mu) for mu in shapes]
            coefficients = Counter()
            for j, weight in inverse[i].items():
                for a, left in columns[j].items():
                    for b, right in columns[j].items():
                        coefficients[a, b] += weight * left * right
            for a, alpha in enumerate(shapes):
                for b, beta in enumerate(shapes):
                    value = coefficients[a, b]
                    assert value > 0 if allowed[a] and allowed[b] else value == 0
                    totals["ordered classes"] += 1
                    if value == 0:
                        totals["dominance zeros"] += 1
                    if tops == 1 and 4 not in alpha and 4 not in beta:
                        left, right = sorted((a, b))
                        assert value == recover(left, right, 1)[1].get(tail, 0)
                        totals["single-four identities"] += 1
                    if tops >= 2:
                        left, right = sorted((a, b))
                        layers = recover(left, right, d // 4)
                        assert value == layers.get(tops, {}).get(tail, 0)
                        totals["multiple-four identities"] += 1
                        if (len(lam) < min(len(alpha), len(beta))
                                and tops > max(alpha.count(4), beta.count(4))
                                and alpha.count(2) + beta.count(2) >= 2
                                and value):
                            totals["multiple-four interior positives"] += 1
                    if not (value and lam[0] == 4):
                        continue
                    assert value > 0
                    twos = alpha.count(2) + beta.count(2)
                    if twos == 0:
                        totals["no-twos positives"] += 1
                    if twos == 1:
                        totals["one-two positives"] += 1
                    if lam.count(4) == max(alpha.count(4), beta.count(4)):
                        assert value == top_boundary(lam, alpha, beta)
                        totals["maximal-part boundary identities"] += 1
                    if len(lam) == min(len(alpha), len(beta)):
                        r = max(len(alpha), len(beta))
                        assert value == top_boundary(*(reverse(mu, r) for mu in (lam, alpha, beta)))
                        totals["length boundary identities"] += 1
        recover.cache_clear()
    print(dict(totals))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=14)
    verify(parser.parse_args().degree)
