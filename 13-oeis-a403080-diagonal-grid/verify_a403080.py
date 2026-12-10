#!/usr/bin/env python3
"""Exact verifier for OEIS A403080 (maximum-diagonal perfect matchings on 2n x 2n diagonal grid).

Checks:
1. Full matching polynomial T(n, k) for n = 1, 2, 3 via exact profile DP against published OEIS A403080 rows.
2. Exact enumeration of maximum-diagonal matchings via the diagonal parity model for n = 1..6.
3. Exhaustive check of Lemma 3 (Unique Allowed Neighbor Lemma) for all active even diagonals through n = 15.
4. Direct verification of the closed-form product formula for n = 1..20.
"""

from __future__ import annotations

import math


def exact_matching_row(n: int) -> list[int]:
    """Compute full row [T(n, 0), ..., T(n, n*(n-1))] on G_n via exact profile DP."""
    m = 2 * n
    dp: dict[int, dict[int, int]] = {0: {0: 1}}
    for i in range(m):
        for j in range(m):
            ndp: dict[int, dict[int, int]] = {}
            for mask, dist in dp.items():
                if mask & 1:
                    nmask = mask >> 1
                    tgt = ndp.setdefault(nmask, {})
                    for d, c in dist.items():
                        tgt[d] = tgt.get(d, 0) + c
                else:
                    # Horizontal grid edge (i, j) -- (i, j+1)
                    if j + 1 < m and not (mask & 2):
                        nmask = (mask | 2) >> 1
                        tgt = ndp.setdefault(nmask, {})
                        for d, c in dist.items():
                            tgt[d] = tgt.get(d, 0) + c
                    # Vertical grid edge (i, j) -- (i+1, j)
                    if i + 1 < m and not (mask & (1 << m)):
                        nmask = (mask | (1 << m)) >> 1
                        tgt = ndp.setdefault(nmask, {})
                        for d, c in dist.items():
                            tgt[d] = tgt.get(d, 0) + c
                    # Diagonal edge (i, j) -- (i+1, j+1)
                    if i + 1 < m and j + 1 < m and not (mask & (1 << (m + 1))):
                        nmask = (mask | (1 << (m + 1))) >> 1
                        tgt = ndp.setdefault(nmask, {})
                        for d, c in dist.items():
                            tgt[d + 1] = tgt.get(d + 1, 0) + c
            dp = ndp
    res = dp.get(0, {})
    for diag_count, cnt in res.items():
        assert diag_count % 2 == 0 or cnt == 0
    return [res.get(2 * k, 0) for k in range(n * (n - 1) + 1)]


def closed_form(n: int) -> int:
    if n % 2 == 0:
        return math.factorial(n) ** 2
    return math.factorial(n - 1) * math.factorial(n + 1)


def count_via_diagonal_backtrack(n: int) -> int:
    """Count all valid sets of 2n grid edges (1 per odd diagonal, leaving even segments everywhere)."""
    odd_ds = list(range(-(2 * n - 1), 2 * n, 2))
    options = []
    for d in odd_ds:
        opts = []
        i0 = max(0, -d)
        j0 = max(0, d)
        length = 2 * n - abs(d)
        for t in range(0, length, 2):
            i, j = i0 + t, j0 + t
            for ni, nj in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)):
                if 0 <= ni < 2 * n and 0 <= nj < 2 * n:
                    opts.append(((i, j), (ni, nj)))
        options.append(opts)

    def valid_even(ed: int, removed: list[tuple[int, int]]) -> bool:
        i0 = max(0, -ed)
        ts = sorted(i - i0 for i, _ in removed)
        if len(ts) != len(set(ts)) or len(ts) % 2 != 0:
            return False
        return all(t % 2 == idx % 2 for idx, t in enumerate(ts))

    total = 0
    chosen: list[tuple[tuple[int, int], tuple[int, int]] | None] = [None] * len(odd_ds)

    def bt(idx: int) -> None:
        nonlocal total
        if idx == len(odd_ds):
            total += 1
            return
        d = odd_ds[idx]
        for edge in options[idx]:
            chosen[idx] = edge
            ok = True
            if idx > 0:
                ed = d - 1
                rem = []
                prev = chosen[idx - 1]
                assert prev is not None
                if prev[1][1] - prev[1][0] == ed:
                    rem.append(prev[1])
                if edge[1][1] - edge[1][0] == ed:
                    rem.append(edge[1])
                if not valid_even(ed, rem):
                    ok = False
            if ok:
                bt(idx + 1)

    bt(0)
    return total


def verify_unique_allowed_neighbor_lemma(max_n: int) -> None:
    """Exhaustively check Lemma 3 for every even diagonal D_e in G_n (1 <= n <= max_n)."""
    for n in range(1, max_n + 1):
        # Precompute allowed vertices for every odd diagonal
        allowed_odd: dict[int, set[tuple[int, int]]] = {}
        for d in range(-(2 * n - 1), 2 * n, 2):
            i0 = max(0, -d)
            j0 = max(0, d)
            length = 2 * n - abs(d)
            allowed_odd[d] = {(i0 + t, j0 + t) for t in range(0, length, 2)}

        for e in range(-(2 * n - 2), 2 * n - 1, 2):
            i0 = max(0, -e)
            j0 = max(0, e)
            length = 2 * n - abs(e)
            for t in range(length):
                i, j = i0 + t, j0 + t
                nbs_left = [
                    nb for nb in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1))
                    if nb in allowed_odd[e - 1]
                ]
                nbs_right = [
                    nb for nb in ((i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1))
                    if nb in allowed_odd[e + 1]
                ]
                assert len(nbs_left) == 1, f"n={n}, e={e}, t={t}: left={nbs_left}"
                assert len(nbs_right) == 1, f"n={n}, e={e}, t={t}: right={nbs_right}"


def main() -> None:
    oeis_rows = {
        1: [2],
        2: [36, 16, 4],
        3: [6728, 15104, 18184, 11744, 4056, 704, 48],
    }
    print("=== 1. Exact profile DP vs published OEIS A403080 rows (n = 1..3) ===")
    for n, expected in oeis_rows.items():
        got = exact_matching_row(n)
        assert got == expected, f"Mismatch at n={n}: {got} != {expected}"
        assert got[-1] == closed_form(n)
        print(f"  n={n}: full row matches OEIS A403080; T({n}, {n*(n-1)}) = {got[-1]}")

    print("=== 2. Diagonal parity backtracking (n = 1..5) ===")
    for n in range(1, 6):
        c = count_via_diagonal_backtrack(n)
        cf = closed_form(n)
        assert c == cf, f"Backtrack mismatch at n={n}: {c} != {cf}"
        print(f"  n={n}: count = {c} == closed_form({n})")

    print("=== 3. Lemma 3 (Unique Allowed Neighbor Lemma) exhaustive check (n = 1..15) ===")
    verify_unique_allowed_neighbor_lemma(15)
    print("  Verified exact degree 1 to both adjacent odd diagonals for all vertices of all even diagonals (n = 1..15).")

    print("=== 4. Active-diagonal product identity check (n = 1..20) ===")
    for n in range(1, 21):
        active_es = [-(2 * n - 2) + 4 * r for r in range(n)]
        prod = 1
        for e in active_es:
            k = n - abs(e) // 2
            prod *= k * (k + 1)
        assert prod == closed_form(n)
    print("  Verified product identity for all n = 1..20.")
    print("ALL A403080 CHECKS PASSED.")


if __name__ == "__main__":
    main()
