#!/usr/bin/env python3
"""Exact symbolic sign certificates for the three-marker coefficient formula."""

import argparse
from collections import Counter
from functools import cache
from itertools import product
from math import factorial, prod


class Polynomial:
    """Sparse integer polynomial in four variables."""

    constant = (0, 0, 0, 0)

    def __init__(self, terms):
        self.terms = {exponents: value for exponents, value in terms.items() if value}

    @classmethod
    def lift(cls, value):
        return value if isinstance(value, cls) else cls({cls.constant: value})

    def __add__(self, other):
        result = Counter(self.terms)
        for exponents, value in self.lift(other).terms.items():
            result[exponents] += value
        return Polynomial(result)

    __radd__ = __add__

    def __neg__(self):
        return Polynomial({exponents: -value for exponents, value in self.terms.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = self.lift(other)
        if not self.terms or not other.terms:
            return Polynomial({})
        if self.constant in other.terms and len(other.terms) == 1:
            scalar = other.terms[self.constant]
            return Polynomial({key: value * scalar for key, value in self.terms.items()})
        if self.constant in self.terms and len(self.terms) == 1:
            return other * self
        result = Counter()
        for (a, b, c, d), left in self.terms.items():
            for (e, f, g, h), right in other.terms.items():
                result[a + e, b + f, c + g, d + h] += left * right
        return Polynomial(result)

    __rmul__ = __mul__

    def __floordiv__(self, divisor):
        assert all(value % divisor == 0 for value in self.terms.values())
        return Polynomial({exponents: value // divisor for exponents, value in self.terms.items()})

    def evaluate(self, point):
        return sum(
            value * prod(x**n for x, n in zip(point, exponents))
            for exponents, value in self.terms.items()
        )

    def newton(self):
        """Coefficients in products of binomial polynomials."""
        terms = self.terms
        for index in range(4):
            result = Counter()
            for exponents, coefficient in terms.items():
                for power, weight in enumerate(binomial_weights(exponents[index])):
                    if weight:
                        key = exponents[:index] + (power,) + exponents[index + 1:]
                        result[key] += coefficient * weight
            terms = {exponents: value for exponents, value in result.items() if value}
        return terms


@cache
def binomial_weights(n):
    """Expand x**n in the binomial basis using x*binom(x,k)."""
    if n == 0:
        return (1,)
    previous = binomial_weights(n - 1)
    return tuple(
        (k * previous[k] if k < n else 0) + (k * previous[k - 1] if k else 0)
        for k in range(n + 1)
    )


def fall(value, length):
    return prod((value - offset for offset in range(length)), start=Polynomial.lift(1))


def inverse_scale(tops, layer, shift, r, c):
    """Magnitude of the contribution from H_layer(r+shift), times (tops-layer)!."""
    select = tops - layer - shift
    first = r + shift - tops
    second = c - layer - shift
    scale = factorial(tops - layer)
    result = fall(first, shift) * fall(second, select) * (scale // (
        factorial(shift) * factorial(select)
    ))
    if shift:
        result += fall(first - 1, shift - 1) * (
            fall(second, select) * (scale // (factorial(shift - 1) * factorial(select)))
        )
        if select:
            result += fall(first - 1, shift - 1) * fall(second - 1, select - 1) * (
                scale // (factorial(shift - 1) * factorial(select - 1))
            )
    return result


def normalized_polynomial(tops, p, q, a, b, r, c):
    """Coefficient scaled by a positive factorial ratio and (tops!)**3."""
    u, v = c + 2 * a, c + 2 * b
    middle = c + a + b
    scale = factorial(tops)**3
    result = Polynomial.lift(0)
    for layer in range(max(p, q), tops + 1):
        for shift in range(tops - layer + 1):
            correction = (
                (-1)**(tops - layer)
                * inverse_scale(tops, layer, shift, r, c)
                * fall(c, layer + 2 * shift)
            )
            if not correction.terms:
                continue
            def factors(delta, count, size):
                return [
                    fall(delta + tops, tops - shift - i)
                    * fall(r - delta - size, i)
                    * fall(count - layer + 2 * i, i)
                    for i in range(layer - size + 1)
                ]

            left, right = factors(a, u, p), factors(b, v, q)
            subtotal = Polynomial.lift(0)
            for i, j in product(range(len(left)), range(len(right))):
                if not left[i].terms or not right[j].terms:
                    continue
                denominator = (
                    factorial(i) * factorial(layer - p - i)
                    * factorial(j) * factorial(layer - q - j)
                    * factorial(tops - layer)
                )
                assert scale % denominator == 0
                subtotal += (
                    (scale // denominator) * left[i] * right[j]
                    * fall(middle + tops, tops + layer - i - j)
                )
            result += correction * subtotal
    return result


def orthants(tops, p, q):
    """Cover all dominance-allowed integer parameters with affine orthants."""
    u, v, z, w = tuple(
        Polynomial({tuple(int(i == j) for i in range(4)): 1}) for j in range(4)
    )
    for a_fixed, b_fixed in product(
        (*range(p - tops, tops - p), None), (*range(q - tops, tops - q), None)
    ):
        if a_fixed is None and b_fixed is None:
            yield (None, None, "A"), tops - p + u + v, tops - q + u, tops + u + v + z, tops + w
            yield (None, None, "B"), tops - p + u, tops - q + u + v, tops + u + v + z, tops + w
        else:
            c_base = max(tops, p - 2 * (a_fixed or 0), q - 2 * (b_fixed or 0))
            a = tops - p + u if a_fixed is None else Polynomial.lift(a_fixed)
            b = tops - q + u if b_fixed is None else Polynomial.lift(b_fixed)
            r = tops + z
            if a_fixed is None or b_fixed is None:
                r += u
            yield (a_fixed, b_fixed, ""), a, b, r, c_base + w


def certify(tops, reduced=False, newton=False):
    counts = Counter()
    minimum_constant = None
    for p in range(1 if reduced else tops + 1):
        for q in range(p, tops + 1):
            for case, a, b, r, c in orthants(tops, p, q):
                sign = normalized_polynomial(tops, p, q, a, b, r, c)
                counts["orthants"] += 1
                if newton or any(value < 0 for value in sign.terms.values()):
                    converted = sign.newton()
                    counts["newton"] += 1
                else:
                    converted = sign.terms
                negative = [(exponents, value) for exponents, value in converted.items() if value < 0]
                constant = converted.get(Polynomial.constant, 0)
                counts["terms"] += len(converted)
                if minimum_constant is None or constant < minimum_constant:
                    minimum_constant = constant
                if negative or constant <= 0:
                    counts["failed"] += 1
                    print(f"T={tops} p={p} q={q} case={case} constant={constant} "
                          f"negative_terms={len(negative)} first={negative[:1]}", flush=True)
    print(f"T={tops} orthants={counts['orthants']} Newton={counts['newton']} "
          f"nonzero_terms={counts['terms']} minimum_constant={minimum_constant} "
          f"failed={counts['failed']}", flush=True)
    return not counts["failed"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tops", type=int, nargs="+")
    parser.add_argument("--reduced", action="store_true",
                        help="check only p=0, sufficient when run for every T from 0 to the bound")
    parser.add_argument("--newton", action="store_true",
                        help="explicitly convert every orthant polynomial to the Newton basis")
    args = parser.parse_args()
    if any(tops < 0 for tops in args.tops):
        parser.error("each number of threes must be nonnegative")
    results = [certify(tops, args.reduced, args.newton) for tops in args.tops]
    if not all(results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
