#!/usr/bin/env python3
"""
Verifier for MathOverflow 325899 (power-sum -> monomial transition matrix R,
d(n) = dim ker(R - D)), compared with OEIS A129528.

Zero dependencies (Python 3 standard library only). All ranks below are EXACT
ranks over Q, computed by fraction-free integer elimination (rank over Z = rank
over Q). No floating point and no modular shortcuts are used for any claim.

Usage:
    python3 verify_mo325899.py            # default: direct R - D up to n = 25
    python3 verify_mo325899.py --nmax 22  # smaller / faster
    python3 verify_mo325899.py --quick    # n <= 16 everywhere (a few seconds)
    python3 verify_mo325899.py --deriv-upto 30   # exact normal-form d(n) to n = 30 (slow)
    python3 verify_mo325899.py --modp-upto 38    # rigorous upper bound d(n) <= A129528(n)

Exit code 0 iff every check passes.
"""

import sys
import time
from math import gcd, factorial
from fractions import Fraction as Fr
from collections import Counter, defaultdict

# ---------------------------------------------------------------------------
# Basic combinatorics
# ---------------------------------------------------------------------------

def partitions(n, maxpart=None):
    """Partitions of n as weakly decreasing tuples, (n) first."""
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def mult_factorial(mu):
    """prod_i m_i(mu)!  (the diagonal entry R_{mu,mu})."""
    r = 1
    for v in Counter(mu).values():
        r *= factorial(v)
    return r


def is_coarsening(lam, mu):
    """True iff the parts of lam can be grouped into blocks with sums = parts of mu."""
    lam = list(lam)
    target = list(mu)

    def rec(i, bins):
        if i == len(lam):
            return all(b == 0 for b in bins)
        seen = set()
        for j in range(len(bins)):
            if bins[j] >= lam[i] and (bins[j], target[j]) not in seen:
                seen.add((bins[j], target[j]))
                bins[j] -= lam[i]
                ok = rec(i + 1, bins)
                bins[j] += lam[i]
                if ok:
                    return True
        return False

    return rec(0, list(target))


# ---------------------------------------------------------------------------
# Exact rank over Z (= rank over Q), sparse fraction-free elimination
# ---------------------------------------------------------------------------

def rank_Z(rows):
    """rows: iterable of dict{col: int}. Returns exact rank over Q."""
    piv = {}
    r = 0
    for row in rows:
        row = {k: v for k, v in row.items() if v}
        while row:
            c = min(row)
            if c in piv:
                prow = piv[c]
                a, b = prow[c], row[c]
                g = gcd(a, b)
                a //= g
                b //= g
                new = {k: v * a for k, v in row.items()}
                for k, v in prow.items():
                    nv = new.get(k, 0) - b * v
                    if nv:
                        new[k] = nv
                    else:
                        new.pop(k, None)
                gg = 0
                for v in new.values():
                    gg = gcd(gg, v)
                    if gg == 1:
                        break
                if gg > 1:
                    new = {k: v // gg for k, v in new.items()}
                row = new
            else:
                piv[c] = row
                r += 1
                break
    return r


# ---------------------------------------------------------------------------
# Part 1. OEIS A129528 three ways, and the q-Catalan refinement
# ---------------------------------------------------------------------------

def dyck_peak_bigraded(N):
    """cnt[(s, m)] = #Dyck paths of semilength m with peak-abscissa sum s <= N."""
    cnt = defaultdict(int)
    cnt[(0, 0)] = 1  # empty path
    cur = {(0, 0, 0): 1}  # (height, sum, last step was U)
    x = 0
    while cur and x <= 2 * N + 2:
        nxt = defaultdict(int)
        for (h, s, lu), c in cur.items():
            nxt[(h + 1, s, 1)] += c
            if h > 0:
                ns = s + (x if lu else 0)
                if ns <= N:
                    nxt[(h - 1, ns, 0)] += c
        x += 1
        cur = {k: v for k, v in nxt.items() if k[0] <= 2 * N + 1 - x}
        for (h, s, lu), c in cur.items():
            if h == 0 and s > 0:
                cnt[(s, x // 2)] += c
    return cnt


def poly_mul(a, b, N):
    r = [0] * (N + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if i + j > N:
                    break
                r[i + j] += x * y
    return r


def poly_div_exact(a, b, N):
    """a / b as power series truncated at degree N (b[0] = 1)."""
    assert b[0] == 1
    q = [0] * (N + 1)
    rem = list(a) + [0] * (N + 1 - len(a))
    for i in range(N + 1):
        q[i] = rem[i]
        if q[i]:
            for j in range(1, len(b)):
                if i + j > N:
                    break
                rem[i + j] -= q[i] * b[j]
    return q


def qcatalan(m):
    """MacMahon q-Catalan  prod_{k=2}^m (1 - q^{m+k}) / (1 - q^k), exact polynomial."""
    deg = m * (m - 1)
    num = [1] + [0] * deg
    for k in range(2, m + 1):
        f = [0] * (m + k + 1)
        f[0] = 1
        f[m + k] = -1
        num = poly_mul(num, f, deg + 2 * m + 2)
    den = [1]
    for k in range(2, m + 1):
        f = [0] * (k + 1)
        f[0] = 1
        f[k] = -1
        den = poly_mul(den, f, deg + 2 * m + 2)
    q = poly_div_exact(num, den, deg + 2 * m + 2)
    assert all(c == 0 for c in q[deg + 1:]), "q-Catalan is not a polynomial?"
    assert all(c >= 0 for c in q[:deg + 1])
    return q[:deg + 1]


def a129528_hanna(N):
    """Coefficients of sum_m x^m prod_{k=2}^m (1-x^{m+k})/(1-x^k)  (Hanna's g.f.)."""
    tot = [0] * (N + 1)
    for m in range(0, N + 1):
        D = N - m  # only coefficients of degree <= D are needed
        num = [1] + [0] * D
        den = [1] + [0] * D
        for k in range(2, m + 1):
            if m + k <= D:
                f = [0] * (m + k + 1)
                f[0], f[m + k] = 1, -1
                num = poly_mul(num, f, D)
            if k <= D:
                f = [0] * (k + 1)
                f[0], f[k] = 1, -1
                den = poly_mul(den, f, D)
        c = poly_div_exact(num, den, D)
        for i, v in enumerate(c):
            tot[m + i] += v
    return tot


# ---------------------------------------------------------------------------
# Part 2. The matrix R (p_lambda = sum_mu R_{lambda,mu} m_mu), built directly
# ---------------------------------------------------------------------------

def p_in_m_rows(n):
    """Return dict lam -> {mu: R_{lam,mu}} for all lam |- n, via p_k * m_mu rules."""
    memo = {(): {(): 1}}

    def pexp(lam):
        if lam in memo:
            return memo[lam]
        k = lam[-1]
        prev = pexp(lam[:-1])
        out = Counter()
        for mu, c in prev.items():
            for v in set(mu):
                l = list(mu)
                l.remove(v)
                l.append(v + k)
                nu = tuple(sorted(l, reverse=True))
                out[nu] += c * nu.count(v + k)
            nu = tuple(sorted(mu + (k,), reverse=True))
            out[nu] += c * nu.count(k)
        memo[lam] = dict(out)
        return memo[lam]

    return {lam: pexp(lam) for lam in partitions(n)}


def brute_R_entry(lam, mu):
    """Number of maps f: parts(lam) -> positions(mu) with block sums mu_j."""
    L = len(lam)
    cnt = 0

    def rec(i, bins):
        nonlocal cnt
        if i == L:
            if all(b == 0 for b in bins):
                cnt += 1
            return
        for j in range(len(bins)):
            if bins[j] >= lam[i]:
                bins[j] -= lam[i]
                rec(i + 1, bins)
                bins[j] += lam[i]

    rec(0, list(mu))
    return cnt


def direct_d(n, check_structure=False):
    """Exact dim ker(R - D) (right) and dim ker((R - D)^T) (left) for degree n."""
    R = p_in_m_rows(n)
    parts = list(partitions(n))
    idx = {l: i for i, l in enumerate(parts)}
    if check_structure:
        for lam in parts:
            for mu in parts:
                val = R[lam].get(mu, 0)
                assert val == brute_R_entry(lam, mu), (lam, mu)
                assert (val != 0) == is_coarsening(lam, mu), (lam, mu)
            assert R[lam][lam] == mult_factorial(lam)
    rows = []   # rows of R - D
    cols = defaultdict(dict)  # columns of R - D (rows of the transpose)
    for lam in parts:
        row = {}
        for mu, c in R[lam].items():
            if mu != lam:
                row[idx[mu]] = c
                cols[idx[mu]][idx[lam]] = c
        rows.append(row)
    rows.sort(key=lambda r: min(r) if r else 10 ** 9)
    r_right = rank_Z(rows)
    tcols = [cols[j] for j in range(len(parts))]
    tcols.sort(key=lambda r: min(r) if r else 10 ** 9)
    r_left = rank_Z(tcols)
    assert r_right == r_left
    return len(parts) - r_right, R


# ---------------------------------------------------------------------------
# Part 3. The derivation picture.  delta = log(sigma), sigma(b_k) = h_k,
#         b_k = p_k / k, and its normal form D(C) = C^2 + beta*C^3.
# ---------------------------------------------------------------------------

def series_compose(a, b, K):
    """a(b(x)) for power series lists (index = degree), b[0] = 0, truncated at K."""
    res = [Fr(0)] * (K + 1)
    powb = [Fr(1)] + [Fr(0)] * K
    for i in range(K + 1):
        if i > 0:
            powb = poly_mul(powb, b, K)
        if i < len(a) and a[i]:
            for j in range(K + 1):
                res[j] += a[i] * powb[j]
    return res


def iterative_log_expm1(K):
    """v(x) = d/ds f^{o s}(x) at s=0 for f(x)=e^x-1, exact to order K.
    Coefficients of f^{o s} are polynomials in s of degree < K, so we
    interpolate from s = 0..K and differentiate at s = 0."""
    f = [Fr(0)] + [Fr(1, factorial(k)) for k in range(1, K + 1)]
    its = []
    cur = [Fr(0), Fr(1)] + [Fr(0)] * (K - 1)
    for s in range(K + 1):
        its.append(cur)
        cur = series_compose(f, cur, K)
    v = [Fr(0)] * (K + 1)
    pts = list(range(K + 1))
    # derivative at 0 of the Lagrange interpolant through (s, y_s)
    for j in pts:
        # l_j'(0)
        num_terms = Fr(0)
        for m in pts:
            if m == j:
                continue
            prod = Fr(1)
            for r in pts:
                if r == j or r == m:
                    continue
                prod *= Fr(0 - r, j - r)
            prod *= Fr(1, j - m)
            num_terms += prod
        for k in range(K + 1):
            v[k] += num_terms * its[j][k]
    return v


def check_normal_form(K):
    """Find g = x + sum_{k>=3} g_k x^k with g'(x) v(x) = w(g(x)), w = y^2/2 - y^3/12.
    Returns (v, g) after verifying the identity to order K+1."""
    v = iterative_log_expm1(K + 1)
    assert v[0] == 0 and v[1] == 0 and v[2] == Fr(1, 2) and v[3] == Fr(-1, 12)
    # check Julia's equation v(f(x)) = f'(x) v(x)
    f = [Fr(0)] + [Fr(1, factorial(k)) for k in range(1, K + 2)]
    fp = [Fr(1, factorial(k)) for k in range(0, K + 2)]
    lhs = series_compose(v, f, K + 1)
    rhs = poly_mul(fp, v, K + 1)
    assert lhs == rhs, "Julia equation fails"
    w = [Fr(0), Fr(0), Fr(1, 2), Fr(-1, 12)]
    g = [Fr(0), Fr(1)] + [Fr(0)] * K
    for k in range(3, K + 1):
        # coefficient of x^{k+1} in g'v - w(g) is (k/2 - 1) g_k + (known)
        g[k] = Fr(0)
        gp = [Fr(i) * g[i] for i in range(1, K + 1)] + [Fr(0)]
        res = [a - b for a, b in zip(poly_mul(gp, v, K + 1), series_compose(w, g, K + 1))]
        g[k] = -res[k + 1] / (Fr(k, 2) - 1)
    gp = [Fr(i) * g[i] for i in range(1, K + 1)] + [Fr(0)]
    res = [a - b for a, b in zip(poly_mul(gp, v, K + 1), series_compose(w, g, K + 1))]
    assert all(r == 0 for r in res[:K + 2]), "normal form equation fails"
    return v, g


def compositions(k, parts):
    if parts == 1:
        yield (k,)
        return
    for a in range(1, k - parts + 2):
        for r in compositions(k - a, parts - 1):
            yield (a,) + r


def D_image(mu, beta):
    """D(c_mu) for the derivation D(C) = C^2 + beta*C^3, i.e.
    D(c_k) = sum_{i+j=k} c_i c_j + beta * sum_{i+j+l=k} c_i c_j c_l."""
    out = Counter()
    for i in range(len(mu)):
        if i > 0 and mu[i] == mu[i - 1]:
            continue
        mult = mu.count(mu[i])
        rest = list(mu[:i] + mu[i + 1:])
        k = mu[i]
        if k >= 2:
            for t in compositions(k, 2):
                out[tuple(sorted(rest + list(t), reverse=True))] += mult
        if beta and k >= 3:
            for t in compositions(k, 3):
                out[tuple(sorted(rest + list(t), reverse=True))] += mult * beta
    return out


def deriv_d(n, beta):
    parts = list(partitions(n))
    key = {l: (-len(l), i) for i, l in enumerate(parts)}
    rows = [{key[nu]: c for nu, c in D_image(mu, beta).items() if c} for mu in parts]
    rows.sort(key=lambda r: min(r) if r else (0, 0))
    return len(parts) - rank_Z(rows)


def deriv0_bigraded(n):
    """k(n, l) = dim ker(D_0 : A_{n,l} -> A_{n,l+1}) for l = 1..n (exact)."""
    allp = list(partitions(n))
    out = []
    for l in range(1, n + 1):
        src = [mu for mu in allp if len(mu) == l]
        tgt = {nu: i for i, nu in enumerate(p for p in allp if len(p) == l + 1)}
        rows = [{tgt[nu]: c for nu, c in D_image(mu, 0).items()} for mu in src]
        out.append(len(src) - rank_Z(rows))
    return out


def hankel_poly(r):
    """det(c_{i+j+1})_{0<=i,j<r} as dict partition -> integer coefficient."""
    from itertools import permutations
    out = Counter()
    for perm in permutations(range(r)):
        sign = 1
        for i in range(r):
            for j in range(i + 1, r):
                if perm[i] > perm[j]:
                    sign = -sign
        mu = tuple(sorted((i + perm[i] + 1 for i in range(r)), reverse=True))
        out[mu] += sign
    return {k: v for k, v in out.items() if v}


def check_hankel_constants(rmax):
    """Hankel determinants H_r = det(c_{i+j+1}) are constants of D_0 (weight r^2)."""
    for r in range(1, rmax + 1):
        H = hankel_poly(r)
        assert H, r
        img = Counter()
        for mu, c in H.items():
            for nu, cc in D_image(mu, 0).items():
                img[nu] += c * cc
        assert all(v == 0 for v in img.values()), ("Hankel", r)


def rank_mod_p(rows, p=(1 << 61) - 1):
    piv = {}
    r = 0
    for row in rows:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            c = min(row)
            if c in piv:
                prow = piv[c]
                f = row[c]
                for k, v in prow.items():
                    nv = (row.get(k, 0) - f * v) % p
                    if nv:
                        row[k] = nv
                    else:
                        row.pop(k, None)
            else:
                inv = pow(row[c], p - 2, p)
                piv[c] = {k: v * inv % p for k, v in row.items()}
                r += 1
                break
    return r


def deriv0_modp_total(n):
    """sum_l dim_{F_p} ker(D_0 on A_{n,l}); an UPPER bound for the exact d_0(n)."""
    allp = list(partitions(n))
    tot = 0
    for l in range(1, n + 1):
        src = [mu for mu in allp if len(mu) == l]
        tgt = {nu: i for i, nu in enumerate(q for q in allp if len(q) == l + 1)}
        rows = [{tgt[nu]: c for nu, c in D_image(mu, 0).items()} for mu in src]
        tot += len(src) - rank_mod_p(rows)
    return tot


def _nabla(g, l):
    """nabla g = sum_{i<j} (g(xhat_j) - g(xhat_i)) / (x_i - x_j), g symmetric in l
    variables (dict exponent-tuple -> int), result a polynomial in l+1 variables."""
    L = l + 1

    def subst(skip):
        out = defaultdict(int)
        vs = [v for v in range(L) if v != skip]
        for a, c in g.items():
            e = [0] * L
            for ai, v in zip(a, vs):
                e[v] += ai
            out[tuple(e)] += c
        return out

    total = defaultdict(int)
    for i in range(L):
        for j in range(i + 1, L):
            P = defaultdict(int)
            for k, v in subst(j).items():
                P[k] += v
            for k, v in subst(i).items():
                P[k] -= v
            R = {k: v for k, v in P.items() if v}
            while R:  # exact division by (x_i - x_j)
                a = max(k[i] for k in R)
                assert a > 0, "not divisible"
                for k, v in [(k, v) for k, v in R.items() if k[i] == a]:
                    q = list(k)
                    q[i] -= 1
                    total[tuple(q)] += v
                    R[k] -= v
                    q[j] += 1
                    R[tuple(q)] = R.get(tuple(q), 0) + v
                R = {k: v for k, v in R.items() if v}
    return {k: v for k, v in total.items() if v}


def check_nabla(lmax):
    """dim ker(nabla_l) in degree m equals [q^m] Cat_l(q) (l <= lmax, all m)."""
    from itertools import permutations
    for l in range(1, lmax + 1):
        cat = qcatalan(l)
        for m in range(0, l * (l - 1) + 3):
            basis = [lam for lam in partitions(m) if len(lam) <= l]
            keys = {}
            rows = []
            for lam in basis:
                lam0 = list(lam) + [0] * (l - len(lam))
                g = {pp: 1 for pp in set(permutations(lam0))}
                rows.append({keys.setdefault(k, len(keys)): v for k, v in _nabla(g, l).items()})
            k = len(basis) - rank_Z(rows)
            want = cat[m] if m < len(cat) else 0
            assert k == want, ("nabla", l, m, k, want)


# ---------------------------------------------------------------------------
# Part 4. Explicit left-kernel vectors (the floor(n/2) lower bound)
# ---------------------------------------------------------------------------

def check_two_part_left_kernel(n, R):
    """y = e_(n) and y = e_(a,b) - e_(n-1,1) lie in the left kernel of R - D."""
    parts = list(partitions(n))
    vecs = [{(n,): 1}]
    two = [l for l in parts if len(l) == 2]
    for l in two:
        if l != (n - 1, 1):
            vecs.append({l: 1, (n - 1, 1): -1})
    for y in vecs:
        for mu in parts:
            s = sum(c * R[lam].get(mu, 0) for lam, c in y.items())
            s -= y.get(mu, 0) * mult_factorial(mu)
            assert s == 0, (n, y, mu)
    return len(vecs)


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main():
    args = sys.argv[1:]
    nmax = 25
    if "--quick" in args:
        nmax = 16
    if "--nmax" in args:
        nmax = int(args[args.index("--nmax") + 1])
    n_deriv = max(nmax, 28) if "--quick" not in args else nmax
    if "--deriv-upto" in args:
        n_deriv = max(nmax, int(args[args.index("--deriv-upto") + 1]))
    n_big = max(nmax, 26) if "--quick" not in args else nmax
    NA = max(60, n_deriv)
    t0 = time.time()
    ok = True

    print("== Part 1: OEIS A129528 ==")
    cnt = dyck_peak_bigraded(NA)
    A_dyck = [sum(v for (s, m), v in cnt.items() if s == n) for n in range(NA + 1)]
    A_hanna = a129528_hanna(NA)
    oeis_data = [1, 1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11, 15, 19, 24, 30, 39, 48, 60, 75,
                 93, 115, 142, 173, 213, 260, 316, 383, 465, 560, 676, 812, 974, 1165,
                 1393, 1658, 1975, 2345, 2779, 3288, 3887, 4582, 5398, 6346, 7452, 8735,
                 10230, 11956, 13964, 16283, 18964, 22057]
    assert A_dyck == A_hanna, "Dyck count != Hanna g.f."
    assert A_dyck[:len(oeis_data)] == oeis_data, "mismatch with OEIS DATA"
    # semilength refinement: #Dyck(semilength m, peak sum s) = [q^{s-m}] Cat_m(q)
    for m in range(0, 12):
        c = qcatalan(m)
        for s in range(0, NA + 1):
            want = c[s - m] if 0 <= s - m < len(c) else 0
            assert cnt.get((s, m), 0) == want, ("refinement", m, s)
    print("  A129528(0..%d) via Dyck DP == Hanna g.f. == OEIS data (52 terms): OK" % NA)
    print("  semilength-m refinement == q^m Cat_m(q) for m <= 11: OK")
    print("  A129528(1..%d) =" % nmax, A_dyck[1:nmax + 1])

    print("== Part 2: direct exact d(n) = dim ker(R - D), right and left ==")
    d_direct = {}
    for n in range(1, nmax + 1):
        t = time.time()
        d, R = direct_d(n, check_structure=(n <= 9))
        d_direct[n] = d
        nb = check_two_part_left_kernel(n, R)
        assert nb == max(1, n // 2) and d >= nb
        flag = "OK" if d == A_dyck[n] else "MISMATCH"
        if d != A_dyck[n]:
            ok = False
        print("  n=%2d  p(n)=%5d  d(n)=%4d  A129528(n)=%4d  %s  (%.1fs)"
              % (n, len(list(partitions(n))), d, A_dyck[n], flag, time.time() - t))
    given = [1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 11, 15, 19, 24]
    assert [d_direct[n] for n in range(1, min(14, nmax) + 1)] == given[:min(14, nmax)]
    print("  matches the sequence 1,1,1,2,2,3,4,5,7,9,11,15,19,24 from the question: OK")
    print("  R_{lam,mu} != 0 iff mu coarsens lam, diag = prod m_i!, brute-force entries (n<=9): OK")
    print("  explicit max(1,floor(n/2)) left-kernel vectors verified for every n: OK")

    print("== Part 3: derivation / normal form ==")
    v, g = check_normal_form(10)
    print("  iterative log of e^x-1: v =", ", ".join(str(c) for c in v[2:8]), "...")
    print("  Julia equation v(e^x-1) = e^x v(x) holds to order 11: OK")
    print("  normal form g'(x)v(x) = w(g(x)), w = y^2/2 - y^3/12 solved to order 11: OK")
    for n in range(1, n_deriv + 1):
        d1 = deriv_d(n, 1)
        if n <= nmax:
            assert d1 == d_direct[n], ("normal form disagrees with R - D", n)
        if d1 != A_dyck[n]:
            ok = False
            print("  MISMATCH n=%d: D_beta kernel %d vs A129528 %d" % (n, d1, A_dyck[n]))
    print("  dim ker(D: C -> C^2 + C^3) == d(n) (direct) for n <= %d and == A129528(n) for n <= %d: %s"
          % (nmax, n_deriv, "OK" if ok else "FAIL"))

    print("== Part 4: degenerate derivation D_0 (C -> C^2), bigraded by length ==")
    for n in range(1, n_big + 1):
        ks = deriv0_bigraded(n)
        for l in range(1, n + 1):
            c = qcatalan(l)
            want = c[n - l] if 0 <= n - l < len(c) else 0
            if ks[l - 1] != want:
                ok = False
                print("  MISMATCH k(%d,%d)=%d vs [q^%d]Cat_%d=%d" % (n, l, ks[l - 1], n - l, l, want))
        assert sum(ks) == A_dyck[n] or not ok
    print("  k(n,l) = [q^{n-l}] Cat_l(q) for all n <= %d, all l: %s" % (n_big, "OK" if ok else "FAIL"))

    check_nabla(4)
    print("  divided-difference model: dim ker(nabla_l)_m = [q^m] Cat_l(q) for l <= 4: OK")
    check_hankel_constants(5)
    print("  Hankel determinants det(c_{i+j+1})_{r x r}, r <= 5, are D_0-constants: OK")

    if "--modp-upto" in args:
        M = int(args[args.index("--modp-upto") + 1])
        print("== Part 5 (optional): rigorous upper bound d(n) <= d_0(n) <= rank-mod-p count ==")
        A_big = A_dyck if M <= NA else [sum(v for (s, m), v in dyck_peak_bigraded(M).items() if s == n) for n in range(M + 1)]
        for n in range(n_big + 1, M + 1):
            t = time.time()
            u = deriv0_modp_total(n)
            flag = "OK" if u == A_big[n] else "MISMATCH"
            if u != A_big[n]:
                ok = False
            print("  n=%2d  d_0 mod p = %5d  A129528(n) = %5d  %s  (%.1fs)" % (n, u, A_big[n], flag, time.time() - t))
            sys.stdout.flush()

    print("total time %.1fs" % (time.time() - t0))
    if not ok:
        print("SOME CHECK FAILED")
        sys.exit(1)
    print("ALL CHECKS PASSED")
    sys.exit(0)


if __name__ == "__main__":
    main()
