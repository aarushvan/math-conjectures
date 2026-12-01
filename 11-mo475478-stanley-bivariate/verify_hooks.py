"""Symbolic graph checks and comparisons with the independent Track 11 oracle."""
from collections import Counter
from functools import lru_cache
from itertools import combinations

from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stanley_verify import basis_change, partitions


class GraphCheck:
    """Sparse polynomials truncated only in total degree of the vertex weights."""

    def __init__(self, edges, size=4, limit=5):
        self.edges = edges
        self.size = size
        self.limit = limit
        self.zero_key = (0,) * (2 + size)
        self.one = {self.zero_key: 1}
        self.t, self.u = (self.variable(i) for i in (0, 1))
        self.w = [self.variable(i + 2) for i in range(size)]

    def variable(self, i):
        key = list(self.zero_key)
        key[i] = 1
        return {tuple(key): 1}

    def add(self, *args):
        result = Counter()
        for p in args:
            result.update(p)
        return {k: v for k, v in result.items() if v}

    def mul(self, a, b):
        result = Counter()
        for i, c in a.items():
            for j, d in b.items():
                if sum(i[2:]) + sum(j[2:]) <= self.limit:
                    result[tuple(x + y for x, y in zip(i, j))] += c * d
        return {k: v for k, v in result.items() if v}

    def independent(self, sub):
        return all(u not in sub or v not in sub for u, v in self.edges)

    @lru_cache(None)
    def polynomial(self, sub, negative):
        result = {}
        for r in range(len(sub) + 1):
            for chosen in combinations(sub, r):
                if self.independent(chosen):
                    powers = tuple(int(v in chosen) for v in range(self.size))
                    key = (r, 0) + powers if negative else (0, r) + powers
                    result[key] = (-1)**r if negative else 1
        return result

    @lru_cache(None)
    def rec(self, g, h):
        if g == h:
            return self.one, {}
        v = min(g - h)
        k = g - {v}
        j = frozenset(i for i in k if tuple(sorted((i, v))) not in self.edges)
        rkj, dkj = self.rec(k, j)
        rkh, dkh = self.rec(k, h)
        add, mul = self.add, self.mul
        step = mul(self.t, mul(self.w[v], rkj))
        rgk = self.one
        term = self.one
        while term:
            term = mul(term, step)
            rgk = add(rgk, term)
        dgk = mul(mul(self.w[v], rgk), add(self.polynomial(j, False), mul(self.t, dkj)))
        return mul(rgk, rkh), add(mul(dgk, rkh), dkh)

    def run(self):
        vertices = frozenset(range(self.size))
        add, mul = self.add, self.mul
        for mask in range(1 << self.size):
            h = frozenset(i for i in vertices if mask >> i & 1)
            r, d = self.rec(vertices, h)
            assert all(x >= 0 for p in (r, d) for x in p.values())
            im = self.polynomial(vertices, True)
            assert mul(im, r) == self.polynomial(h, True)
            assert add(mul(add(self.t, self.u), d), self.polynomial(h, False)) == mul(
                self.polynomial(vertices, False), r)
        # Independently verify marking an independent-set member.
        marked = {}
        for v in vertices:
            j = frozenset(i for i in vertices if i != v and
                          tuple(sorted((i, v))) not in self.edges)
            marked = add(marked, mul(self.w[v], self.polynomial(j, False)))
        derivative = {}
        for key, coefficient in self.polynomial(vertices, False).items():
            t, u, *powers = key
            if u:
                derivative[(t, u-1, *powers)] = u * coefficient
        assert derivative == marked
        self.rec.cache_clear()
        self.polynomial.cache_clear()


def hook_oracle(d):
    shapes = list(partitions(d))
    _, cols, inverse = basis_change(shapes)
    checked = 0
    for a in range(1, d+1):
        lam = shapes.index((a,) + (1,)*(d-a))
        for i in range(len(shapes)):
            for j in range(len(shapes)):
                value = sum(c * cols[b].get(i, 0) * cols[b].get(j, 0)
                            for b, c in inverse[lam].items())
                assert value >= 0, (d, a, shapes[i], shapes[j], value)
                checked += 1
    return checked


def check_hook_series():
    # Direct finite-alphabet generating identity after clearing t+u and all
    # (1-t*z_i) factors, using exact rational evaluations.
    from fractions import Fraction
    from math import prod
    for z in [(2,), (1, 3), (2, 5, 7), (1, 2, 3, 5)]:
        for t, u in [(Fraction(1, 11), 2), (Fraction(-1, 13), 3)]:
            direct = sum(x*x * prod(1+u*y for j, y in enumerate(z) if j != i) /
                         (1-t*x) for i, x in enumerate(z))
            power = lambda s: sum(Fraction(x, 1)/(1-s*x) for x in z)
            assert direct == prod(1+u*x for x in z)*(power(t)-power(-u))/(t+u)
    # Check the weight-preserving grid bijection by the actual cell subsets.
    for p in range(1, 5):
        for q in range(1, 5):
            cells = [(i,j) for i in range(p) for j in range(q)]
            for r in range(min(p,q)+1):
                actual = {s for s in combinations(cells,r) if all(
                    i < k and j < l for (i,j),(k,l) in zip(s,s[1:]))}
                expected = {tuple(zip(rows,cols)) for rows in combinations(range(p),r)
                            for cols in combinations(range(q),r)}
                assert actual == expected


def grid_hook_oracle(p, q, degree):
    # Compute the hook series from graph deletion. Match each ordinary
    # x,y monomial against the elementary-to-monomial matrix oracle.
    cells = [(i, j) for i in range(p) for j in range(q)]
    vertices = frozenset(range(len(cells)))
    edges = set()
    for v, w in combinations(range(len(cells)), 2):
        i, j = cells[v]
        k, l = cells[w]
        if not (i < k and j < l):
            edges.add((v, w))
    check = GraphCheck(edges, size=len(cells), limit=degree)
    hook = {}
    for v in vertices:
        j = frozenset(w for w in vertices if w != v and tuple(sorted((w, v))) not in edges)
        _, quotient = check.rec(vertices, j)
        hook = check.add(hook, check.mul(check.w[v], quotient))
    ordinary = Counter()
    for key, value in hook.items():
        t, u, *powers = key
        rows, cols = [0]*p, [0]*q
        for (i, j), exponent in zip(cells, powers):
            rows[i] += exponent
            cols[j] += exponent
        assert sum(powers) == t+2+u
        ordinary[t+2, u, tuple(rows), tuple(cols)] += value

    from itertools import permutations
    for d in range(2, degree+1):
        shapes = list(partitions(d))
        _, columns, inverse = basis_change(shapes)
        for a in range(2, d+1):
            k = d-a
            expansion = inverse[shapes.index((a,)+(1,)*k)]
            for i, alpha in enumerate(shapes):
                if len(alpha) > p:
                    continue
                for j, beta in enumerate(shapes):
                    if len(beta) > q:
                        continue
                    expected = sum(c*columns[m].get(i,0)*columns[m].get(j,0)
                                   for m,c in expansion.items())
                    for rows in set(permutations(alpha+(0,)*(p-len(alpha)))):
                        for cols in set(permutations(beta+(0,)*(q-len(beta)))):
                            assert ordinary[a, k, rows, cols] == expected
    check.rec.cache_clear()
    check.polynomial.cache_clear()


if __name__ == "__main__":
    assert __debug__
    check_hook_series()
    grid_hook_oracle(2, 3, 6)
    pairs = list(combinations(range(4), 2))
    for mask in range(1 << len(pairs)):
        GraphCheck({e for i, e in enumerate(pairs) if mask >> i & 1}).run()
    total = sum(hook_oracle(d) for d in range(1, 15))
    print(f"Matched hook positivity on {total:,} ordered coefficients through degree 14.")
    print("The full 2 by 3 grid hook series matched the matrix oracle through degree 6.")
    print("Graph identities passed on all 64 labeled four-vertex graphs and 16"
          " induced choices of H, with independent weights through total degree 5.")

