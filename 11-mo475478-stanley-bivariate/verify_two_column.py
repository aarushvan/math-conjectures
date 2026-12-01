"""Exact checks for the width-two formula using the Track 11 transition matrix."""
from functools import lru_cache
from math import comb, factorial as fac
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stanley_verify import basis_change, dominates, partitions


def choose(a, b):
    return comb(a, b) if 0 <= b <= a else 0


@lru_cache(None)
def coefficient(d, i, j, r):
    i, j = sorted((i, j))
    n, h, s = d - 2*j, j-i, r-j
    if s < 0:
        return 0
    value, remainder = divmod(fac(n)*fac(n+2*h), fac(n+h)*fac(s)*fac(n-2*s)*fac(h+s))
    assert remainder == 0
    return value


def width_shape(d, i):
    return (2,)*i + (1,)*(d-2*i)


def check_oracle(d):
    shapes = list(partitions(d))
    _, cols, inverse = basis_change(shapes)
    count = 0
    for r in range(d//2 + 1):
        lam = shapes.index(width_shape(d, r))
        for a, alpha in enumerate(shapes):
            for b, beta in enumerate(shapes):
                value = sum(f * cols[k].get(a, 0) * cols[k].get(b, 0)
                            for k, f in inverse[lam].items())
                expected = (coefficient(d, alpha.count(2), beta.count(2), r)
                            if max(alpha+beta) <= 2 else 0)
                assert value == expected, (d, r, alpha, beta, value, expected)
                assert (value > 0) == (dominates(shapes[lam], alpha) and dominates(shapes[lam], beta))
                count += 1
        for k in range(d+1):
            # Coefficient of a fixed width-two monomial in e_k e_(d-k).
            column = shapes.index(width_shape(d, min(k, d-k)))
            assert cols[column].get(lam, 0) == choose(d-2*r, k-r)
    return count


def check_polynomials(d):
    for j in range(d//2+1):
        for i in range(j+1):
            n, h = d-2*j, j-i
            for k in range(d+1):
                left = choose(d-2*i, k-i)*choose(d-2*j, k-j)
                assert left == sum(coefficient(d, i, j, r)*choose(d-2*r, k-r)
                                   for r in range(d//2+1))
                l = k-j
                assert left*fac(n+h)**2 == (fac(n)*fac(n+2*h)*
                       choose(n+h, l)*choose(n+h, n-l))


if __name__ == "__main__":
    assert __debug__
    assert coefficient(6, 0, 0, 2) == 90
    for d in range(41):
        check_polynomials(d)
    total = 1 + sum(check_oracle(d) for d in range(1, 15))
    print(f"Matched {total:,} width-two ordered coefficients through degree 14,"
          " including the unit. Polynomial checks passed through degree 40.")

