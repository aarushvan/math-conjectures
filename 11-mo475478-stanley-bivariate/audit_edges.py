import runpy
#!/usr/bin/env python3
"""Adversarial width-three checks using direct marker multiplication and elimination."""

from collections import Counter
from functools import cache
from itertools import accumulate, product
from math import comb, factorial, prod
from pathlib import Path
import sys

from cone_certificate import decode, explore, irreducibles
from verify_generating import elementary_expansion, shape_poly


@cache

def load_oracle():
    return runpy.run_path(str(Path(__file__).resolve().with_name("stanley_verify.py")))

def hadamard(width, alpha, beta):
    left, right = shape_poly(width, alpha), shape_poly(width, beta)
    return {powers: coefficient * right[powers]
            for powers, coefficient in left.items() if powers in right}


@cache
def marker_coefficients(width, alpha, beta):
    return elementary_expansion(hadamard(width, alpha, beta))


def dominates(lam, mu):
    return all(a >= b for a, b in zip(accumulate((*lam, *(0,) * len(mu))), accumulate(mu)))


def two_column_formula(degree, i, j, k):
    if k < max(i, j) or 2 * k > degree:
        return 0
    return (factorial(degree - 2 * i) * factorial(degree - 2 * j)
            // (factorial(degree - i - j) * factorial(degree - 2 * k)
                * factorial(k - i) * factorial(k - j)))


def check_two_columns():
    count = 0
    for degree in range(21):
        shapes = [(2,) * i + (1,) * (degree - 2 * i) for i in range(degree // 2 + 1)]
        for i, alpha in enumerate(shapes):
            for j, beta in enumerate(shapes):
                actual = marker_coefficients(2, alpha, beta)
                for k, lam in enumerate(shapes):
                    assert actual.get(lam, 0) == two_column_formula(degree, i, j, k)
                    count += 1
    return count


@cache
def layers(alpha, beta):
    sliced = {}
    for (x, y, z), value in hadamard(3, alpha, beta).items():
        sliced.setdefault(z, {})[x, y] = value
    return {z: {shape.count(2): value for shape, value in elementary_expansion(poly).items()}
            for z, poly in sliced.items()}


def fall(n, k):
    return prod(range(n - k + 1, n + 1))


def layer_formula(tops, r, c, a, b, p, q, layer, k):
    size = 2 * r + c
    u, v = c + 2 * a, c + 2 * b
    if layer < max(p, q) or size - layer - 2 * k < 0:
        return 0
    total = 0
    indices = product(range(layer - p + 1), range(layer - q + 1))
    for i, j in indices:
        if not (i <= r - a - p and j <= r - b - q
                and layer - p - i <= u - p and layer - q - j <= v - q
                and max(r - a - i, r - b - j) <= k):
            continue
        numerator = (factorial(u - p) * factorial(v - q)
                     * fall(r - a - p, i) * fall(r - b - q, j)
                     * fall(u - layer + 2 * i, i) * fall(v - layer + 2 * j, j))
        denominator = prod(map(factorial, (
            i, layer - p - i, j, layer - q - j, c + a + b - layer + i + j,
            size - layer - 2 * k, a + k - r + i, b + k - r + j,
        )))
        coefficient, remainder = divmod(numerator, denominator)
        assert remainder == 0
        total += coefficient
    return total


def signed_formula(lam, alpha, beta):
    tops = lam.count(3)
    r = tops + lam.count(2)
    c = sum(lam) - 2 * r
    p, q = alpha.count(3), beta.count(3)
    a, b = r - p - alpha.count(2), r - q - beta.count(2)
    compare_layers = layers(alpha, beta)
    value = 0
    for layer in range(max(p, q), tops + 1):
        for s in range(tops - layer + 1):
            n = tops - layer - s
            e2 = r + s - tops
            e1 = c - layer - s
            multiplier = comb(e2, s) * comb(e1, n)
            if s:
                multiplier += comb(e2 - 1, s - 1) * comb(e1, n)
                if n:
                    multiplier += comb(e2 - 1, s - 1) * comb(e1 - 1, n - 1)
            raw = layer_formula(tops, r, c, a, b, p, q, layer, r + s)
            assert raw == compare_layers.get(layer, {}).get(r + s, 0)
            value += (-1) ** (tops - layer) * multiplier * raw
    return value


def reverse_shape(shape, height):
    return tuple(sorted((3,) * (height - len(shape))
                        + tuple(3 - part for part in shape if part < 3), reverse=True))


def check_triple(lam, alpha, beta, old_coefficient, counts):
    direct = marker_coefficients(3, alpha, beta).get(lam, 0)
    assert direct == old_coefficient(lam, alpha, beta), (lam, alpha, beta)
    allowed = dominates(lam, alpha) and dominates(lam, beta)
    assert direct > 0 if allowed else direct == 0
    counts["total"] += 1
    if not allowed:
        counts["outside dominance"] += 1
        return
    assert direct == signed_formula(lam, alpha, beta) == signed_formula(lam, beta, alpha)

    if not lam.count(3):
        counts["T=0"] += 1
    if not lam.count(2):
        counts["A=0"] += 1
    if not lam.count(1):
        counts["B=0"] += 1
    if max(alpha.count(3), beta.count(3)) == lam.count(3):
        counts["maximal-part boundary"] += 1
    if min(len(alpha), len(beta)) == len(lam):
        counts["length boundary"] += 1

    h = min(alpha.count(3), beta.count(3))
    if h:
        shifted = marker_coefficients(3, alpha[h:], beta[h:]).get(lam[h:], 0)
        assert direct == shifted
        counts["common triples removed"] += 1
    height = max(len(alpha), len(beta))
    # Test reversal in both directions. The coefficient identity also follows
    # directly from reversing the exponent array in the finite marker box.
    lr, ar, br = (reverse_shape(shape, height) for shape in (lam, alpha, beta))
    assert marker_coefficients(3, ar, br).get(lr, 0) == direct
    counts["reversals"] += 1


def main():
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from verify_three import coefficient

    oracle = load_oracle()
    rays, limit = explore(3)
    generators = [decode(ray, 3) for ray in rays] + list(irreducibles(3, rays, limit, oracle))
    direct_values = Counter()
    for lam, alpha, beta in generators:
        value = marker_coefficients(3, alpha, beta).get(lam, 0)
        assert value > 0
        direct_values[value] += 1
    print(f"Independent generator values (value: multiplicity): {dict(sorted(direct_values.items()))}")
    print(f"Two-column formula entries: {check_two_columns()}")

    counts = Counter()
    for degree in range(13):
        shapes = list(oracle["partitions"](degree, 3))
        for lam, alpha, beta in product(shapes, repeat=3):
            check_triple(lam, alpha, beta, coefficient, counts)
    large = [
        ((3,) * 11, (1,) * 33, (1,) * 33),
        ((3,) * 9 + (2,) * 3, (3,) * 9 + (1,) * 6, (2,) * 16 + (1,)),
        ((3,) * 9 + (1,) * 6, (3,) * 9 + (2,) + (1,) * 4, (2,) * 14 + (1,) * 5),
        ((3,) * 8 + (2,) * 5 + (1,), (3,) * 5 + (2,) * 10, (3,) + (2,) * 9 + (1,) * 14),
        ((3,) * 9 + (1,) * 5, (2,) * 16, (3,) * 3 + (2,) * 4 + (1,) * 15),
        ((2,) * 11, (2,) * 3 + (1,) * 16, (2,) * 10 + (1,) * 2),
    ]
    for triple in large:
        assert len({sum(shape) for shape in triple}) == 1
        check_triple(*triple, coefficient, counts)
    print(dict(counts))


if __name__ == "__main__":
    main()
