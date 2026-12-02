import runpy
from pathlib import Path
#!/usr/bin/env python3
"""Exact width-four boundary and single-four formulas, and a finite sign scan."""

import argparse
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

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


@cache
def single_four(alpha, beta):
    first = Counter()
    for (left, lmult), (right, rmult) in product(
            lowerings(alpha, 1).items(), lowerings(beta, 1).items()):
        for shape, value in marker_coefficients(3, left, right).items():
            first[shape] += lmult * rmult * value
    for shape, value in marker_coefficients(3, alpha, beta).items():
        for lowered, mult in lowerings(shape, 1).items():
            first[lowered] -= value * mult
    return first


def verify(max_degree):
    oracle = load_oracle()
    totals = Counter()
    for d in range(1, max_degree + 1):
        shapes = list(oracle["partitions"](d, 4))
        _, columns, inverse = oracle["basis_change"](shapes)
        for i, lam in enumerate(shapes):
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
                    if lam.count(4) == 1 and 4 not in alpha and 4 not in beta:
                        assert value == single_four(alpha, beta)[lower_largest(lam, 1)]
                        totals["single-four identities"] += 1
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
    print(dict(totals))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=14)
    verify(parser.parse_args().degree)
