#!/usr/bin/env python3
"""Compare the width-three formula with exact binary-margin inversion."""

import argparse
from collections import Counter
from fractions import Fraction
from math import factorial
from pathlib import Path
import runpy

from certify_three import Polynomial, normalized_polynomial


def coefficient(lam, alpha, beta):
    """Evaluate the normalized formula with the dominance zeros included."""
    if (alpha and alpha[0] > 3) or (beta and beta[0] > 3):
        return 0
    tops = lam.count(3)
    r = tops + lam.count(2)
    c = sum(lam) - 2 * r
    p, q = alpha.count(3), beta.count(3)
    a, b = r - p - alpha.count(2), r - q - beta.count(2)
    if p > tops or q > tops or a < p - tops or b < q - tops:
        return 0

    value = normalized_polynomial(tops, p, q, *map(Polynomial.lift, (a, b, r, c)))
    return Fraction(
        value.evaluate((0, 0, 0, 0)) * factorial(c + 2 * a - p) * factorial(c + 2 * b - q),
        factorial(tops)**3 * factorial(c) * factorial(c + a + b + tops)
        * factorial(a + tops) * factorial(b + tops),
    )


def verify(max_degree, oracle_path, width_three_only=False):
    # run_path reads the reference source without writing a cache beside it.
    oracle = runpy.run_path(str(oracle_path))
    totals = Counter()
    for degree in range(max_degree + 1):
        # The reference conjugate() expects a nonempty shape.
        if degree == 0:
            if coefficient((), (), ()) != 1:
                raise AssertionError("Incorrect degree-zero coefficient")
            totals["checked"] += 1
            totals["positive"] += 1
            continue
        # Products of at most three elementary functions have width at most three.
        shapes = list(oracle["partitions"](degree, 3 if width_three_only else None))
        _, columns, inverse = oracle["basis_change"](shapes)
        counts = Counter()
        for lam, expansion in zip(shapes, inverse):
            if lam[0] > 3:
                continue
            expected = Counter()
            for index, weight in expansion.items():
                for i, left in columns[index].items():
                    for j, right in columns[index].items():
                        expected[i, j] += weight * left * right
            for i, alpha in enumerate(shapes):
                for j, beta in enumerate(shapes):
                    value = coefficient(lam, alpha, beta)
                    allowed = oracle["dominates"](lam, alpha) and oracle["dominates"](lam, beta)
                    sign_ok = value > 0 if allowed else value == 0
                    if value != expected[i, j] or not sign_ok:
                        raise AssertionError((lam, alpha, beta, value, expected[i, j], allowed))
                    counts["checked"] += 1
                    counts["positive" if allowed else "zero"] += 1
        totals.update(counts)
        print(f"d={degree}: {dict(counts)}", flush=True)
    print(f"Total: {dict(totals)}")


def default_oracle():
    here = Path(__file__).resolve()
    neighbor = here.with_name("stanley_verify.py")
    if neighbor.is_file():
        return neighbor
    return (
        here.parents[2] / "math-conjectures"
        / "11-mo475478-stanley-bivariate" / "stanley_verify.py"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=14)
    parser.add_argument("--oracle", type=Path, default=default_oracle())
    parser.add_argument("--width-three-only", action="store_true",
                        help="restrict the independent oracle to width-three output shapes")
    args = parser.parse_args()
    if args.degree < 0:
        parser.error("--degree must be nonnegative")
    verify(args.degree, args.oracle, args.width_three_only)


if __name__ == "__main__":
    main()
