import runpy
from pathlib import Path
#!/usr/bin/env python3
"""Exact checks of the Bessel kernel and its elementary-factor expansion."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod




def load_oracle():
    return runpy.run_path(str(Path(__file__).resolve().with_name("stanley_verify.py")))

def multiply(left, right):
    result = Counter()
    for a, x in left.items():
        for b, y in right.items():
            result[tuple(i + j for i, j in zip(a, b))] += x * y
    return {key: value for key, value in result.items() if value}


@cache
def elementary(width, rank):
    return {tuple(int(i in indices) for i in range(width)): 1
            for indices in combinations(range(width), rank)}


@cache
def shape_poly(width, shape):
    if not shape:
        return {(0,) * width: 1}
    return multiply(elementary(width, shape[0]), shape_poly(width, shape[1:]))


def elementary_expansion(poly):
    """Recover elementary coefficients by removing lexicographic leaders."""
    remainder = Counter(poly)
    result = {}
    while remainder:
        leader = max(remainder)
        assert tuple(sorted(leader, reverse=True)) == leader
        shape = tuple(sum(exponent > i for exponent in leader) for i in range(leader[0]))
        value = remainder[leader]
        result[shape] = value
        for powers, coefficient in shape_poly(len(leader), shape).items():
            remainder[powers] -= value * coefficient
            if not remainder[powers]:
                del remainder[powers]
    return result


def power(poly, exponent, unit):
    result = unit
    for _ in range(exponent):
        result = multiply(result, poly)
    return result


def check_norm(width):
    # Exponents carry (A,B,C,F, X_1,...,X_w); rho is recovered by grading.
    zero = (0,) * (4 + width)
    direct = {zero: 1}
    for i in range(width):
        marker = tuple(int(i == k) for k in range(width))
        direct = multiply(direct, {
            zero: 1,
            (1, 1, 0, 0) + zero[4:]: 1,
            (0, 0, 1, 1) + zero[4:]: 1,
            (1, 0, 1, 0) + marker: 1,
            (0, 1, 0, 1) + tuple(-v for v in marker): 1,
        })

    # An independent trace expansion over two-state closed walks.
    matrix = (({(0, 0): 1, (1, 0): 1}, {(0, 0): 1}),
              ({(0, 1): 1}, {(0, 1): 1}))
    traces = [{(0, 0): 1}]
    for length in range(1, width + 1):
        trace = Counter()
        for walk in product(range(2), repeat=length):
            term = {(0, 0): 1}
            for i in range(length):
                term = multiply(term, matrix[walk[i - 1]][walk[i]])
            trace.update(term)
        traces.append(trace)

    grouped = Counter()
    for i in range(width + 1):
        for j in range(i, width + 1):
            markers = multiply(elementary(width, i), elementary(width, j))
            for (a, b), coefficient in traces[j - i].items():
                aux = (i + a, width - j + a, i + b, width - j + b)
                for powers, multiplicity in markers.items():
                    grouped[aux + tuple(x - 1 for x in powers)] += coefficient * multiplicity
    assert direct == grouped
    return len(grouped)


def check_local_kernel(delta, bound):
    # Coefficient arrays for (C+B/x)^delta f_delta(AB+CF+ACx+BF/x).
    one = {(0, 0, 0, 0, 0): 1}
    prefactor = {(0, 0, 1, 0, 0): 1, (0, 1, 0, 0, -1): 1}
    argument = {(1, 1, 0, 0, 0): 1, (0, 0, 1, 1, 0): 1,
                (1, 0, 1, 0, 1): 1, (0, 1, 0, 1, -1): 1}
    prefactor = power(prefactor, delta, one)
    argument_power = one
    grouped = {}
    for k in range(2 * bound + 1):
        scale = factorial(k) * factorial(k + delta)
        for key, value in multiply(prefactor, argument_power).items():
            if max(key[:4]) <= bound:
                grouped[key] = Fraction(value, scale)
        argument_power = multiply(argument_power, argument)
    direct = {(a, b, c, f, a - b): Fraction(1, prod(map(factorial, (a, b, c, f))))
              for a, b, c, f in product(range(bound + 1), repeat=4) if c + b - a - f == delta}
    assert direct == grouped
    return len(direct)


@cache
def extract_kernel(powers, a, b, c, f, delta):
    """Factorial-scaled coefficient extraction from the product of local kernels."""
    if not powers:
        return int(a == b == c == f == 0)
    x = powers[0]
    value = 0
    for ab in range(b + 1):
        aa = ab + x
        if not 0 <= aa <= a:
            continue
        for cf in range(f + 1):
            cc = cf + x + delta
            if 0 <= cc <= c:
                term = extract_kernel(powers[1:], a - aa, b - ab, c - cc, f - cf, delta)
                value += comb(a, aa) * comb(b, ab) * comb(c, cc) * comb(f, cf) * term
    return value


def check_basis(width, max_degree):
    oracle = load_oracle()
    checked = zeros = 0
    for degree in range(1, max_degree + 1):
        shapes = list(oracle["partitions"](degree, width))
        elementary_indices, columns, inverse = oracle["basis_change"](shapes)
        outputs = [(i, shape.count(1), shape.count(width - 1), shape.count(width))
                   for i, shape in enumerate(shapes) if set(shape) <= {1, width - 1, width}]
        for left, a, b, p in outputs:
            for right, c, f, q in outputs:
                shift_left, shift_right = p + b, q + f
                if shift_left < shift_right:
                    continue
                delta = shift_left - shift_right
                marker_coefficients = []
                for j, marker_shape in enumerate(elementary_indices):
                    padded = marker_shape + (0,) * (width - len(marker_shape))
                    value = extract_kernel(tuple(k - shift_left for k in padded),
                                           a, b, c, f, delta)
                    assert value == columns[j].get(left, 0) * columns[j].get(right, 0)
                    marker_coefficients.append(value)
                for i, row in enumerate(inverse):
                    value = sum(weight * marker_coefficients[j] for j, weight in row.items())
                    expected = sum(weight * columns[j].get(left, 0) * columns[j].get(right, 0)
                                   for j, weight in row.items())
                    allowed = oracle["dominates"](shapes[i], shapes[left]) and oracle[
                        "dominates"](shapes[i], shapes[right])
                    assert value == expected and (value > 0 if allowed else value == 0)
                    checked += 1
                    zeros += not allowed
    print(f"width={width}, degrees 1..{max_degree}, coefficient classes={checked}, zeros={zeros}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, default=12)
    args = parser.parse_args()
    print("Local coefficients:", sum(check_local_kernel(delta, 5) for delta in range(6)))
    for width in range(3, 7):
        print(f"width={width}, norm terms={check_norm(width)}")
        check_basis(width, args.degree)


if __name__ == "__main__":
    main()
