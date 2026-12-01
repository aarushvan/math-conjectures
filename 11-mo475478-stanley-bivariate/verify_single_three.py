#!/usr/bin/env python3
"""Check the one-3 coefficient formula by independent basis inversion."""

import argparse
from fractions import Fraction
from functools import cache
from math import factorial
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(
    0,
    str(Path(__file__).resolve().parent),
)
from stanley_verify import basis_change, dominates, partitions


@cache
def two_columns(degree, i, j, r):
    if min(i, j) < 0 or r < max(i, j) or 2 * r > degree:
        return 0
    value, remainder = divmod(
        factorial(degree - 2 * i) * factorial(degree - 2 * j),
        factorial(degree - i - j) * factorial(r - i)
        * factorial(r - j) * factorial(degree - 2 * r),
    )
    if remainder:
        raise ArithmeticError((degree, i, j, r))
    return value


def linear_terms(degree, threes, twos):
    if threes == 1:
        return [(twos + 1, 1)]
    if threes == 0:
        return [(twos - 1, twos), (twos, degree - 2 * twos)]
    return []


def coefficient(degree, r, alpha, beta):
    if max(alpha[0], beta[0]) > 3:
        return 0
    a3, b3 = alpha.count(3), beta.count(3)
    i, j = alpha.count(2), beta.count(2)

    result = sum(
        x * y * two_columns(degree - 1, u, v, r)
        for u, x in linear_terms(degree, a3, i)
        for v, y in linear_terms(degree, b3, j)
        if x and y
    )
    if a3 == b3 == 0:
        result -= ((r + 1) * two_columns(degree, i, j, r + 1)
                   + (degree - 2 * r) * two_columns(degree, i, j, r))
    return result


def positive_form(degree, i, j, r):
    """The factorial cancellations and positive rearrangement in STANLEY.md."""
    if r < j - 1:
        return 0
    a, b = degree - 2 * i, degree - 2 * j
    middle = degree - i - j
    if r == j - 1:
        h = j - i
        prefactor = Fraction(j * factorial(a), factorial(middle) * factorial(h))
        return prefactor * (h - 1 + Fraction(i * (a + 1), middle + 1))
    x, y, c = r - i, r - j, degree - 2 * r
    common = Fraction(
        factorial(a) * factorial(b),
        factorial(middle) * factorial(x) * factorial(y) * factorial(c - 1),
    )
    residual = Fraction(y * (c - 1), y + 1)
    return common * (
        x + y + residual
        + Fraction(i, x + 1) * (2 * x + 2 + residual)
        + Fraction(j * (b + 1), y + 1)
        + Fraction(i * j * (a + 1) * (b + 1), (middle + 1) * (x + 1) * (y + 1))
    )


def check_positive_form(max_degree):
    checked = 0
    for degree in range(3, max_degree + 1):
        for j in range(degree // 2 + 1):
            beta = (2,) * j + (1,) * (degree - 2 * j)
            for i in range(j + 1):
                alpha = (2,) * i + (1,) * (degree - 2 * i)
                for r in range(1, (degree - 1) // 2 + 1):
                    expected = positive_form(degree, i, j, r)
                    actual = coefficient(degree, r, alpha, beta)
                    if actual != expected or (actual > 0) != (j <= r + 1) or actual < 0:
                        raise AssertionError((degree, i, j, r, expected, actual))
                    checked += 1
    return checked


def check(degree):
    shapes = list(partitions(degree))
    _, columns, inverse = basis_change(shapes)
    checked = positive = 0
    for idx, shape in enumerate(shapes):
        if shape[0] != 3 or shape.count(3) != 1:
            continue
        r = shape.count(2) + 1
        allowed = [dominates(shape, alpha) for alpha in shapes]
        expansion = [(columns[key], factor) for key, factor in inverse[idx].items()]
        for a, alpha in enumerate(shapes):
            for b, beta in enumerate(shapes):
                expected = coefficient(degree, r, alpha, beta)
                actual = sum(f * col.get(a, 0) * col.get(b, 0) for col, f in expansion)
                if expected != actual or (expected > 0) != (allowed[a] and allowed[b]):
                    raise AssertionError((degree, shape, alpha, beta, expected, actual))
                if actual < 0:
                    raise AssertionError((degree, shape, alpha, beta, actual))
                checked += 1
                positive += actual > 0
    return checked, positive


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=16)
    args = parser.parse_args()
    if args.degree < 3:
        parser.error("--degree must be at least 3")

    if coefficient(5, 2, (2, 1, 1, 1), (2, 1, 1, 1)) != 42:
        raise AssertionError("degree-five interior coefficient")
    checked = positive = 0
    for degree in range(3, args.degree + 1):
        count, nonzero = check(degree)
        checked += count
        positive += nonzero
    print(f"Degrees 3..{args.degree}: {checked:,} ordered coefficient classes matched, "
          f"{positive:,} positive and {checked - positive:,} zero. "
          "Positive support agrees with both dominance inequalities.")
    max_identity_degree = max(48, args.degree)
    algebraic_checks = check_positive_form(max_identity_degree)
    print(f"{algebraic_checks:,} exact cancellations and support checks "
          f"for two width-two outputs through degree {max_identity_degree}.")


if __name__ == "__main__":
    main()
