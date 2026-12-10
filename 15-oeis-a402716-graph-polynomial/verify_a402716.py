#!/usr/bin/env python3
"""Check the finite steps of PROOF.md and two coefficient computations."""

from collections import Counter
from itertools import combinations, permutations, product
from math import prod

SMALL_P = 64
LARGE_Q = 1600
KNOWN_F = (0, 1, 3, 5, 9, 13, 21, 29, 40, 56, 72, 88, 120, 152, 184, 235)


def require(condition, context):
    if not condition:
        raise AssertionError(context)


def clique_value(n, k):
    """Return 1 + f for the balanced clique with k centers and n total vertices."""
    leaves, extra = divmod(n - k, k)
    weight_sum = ((k + extra) << leaves) - k
    return (1 << k) - k + ((1 << (k - 1)) * weight_sum)


def euler_values(adjacency):
    """Compute q(S) = I(G[S], -1) by vertex deletion."""
    values = [1] + [0] * ((1 << len(adjacency)) - 1)
    for subset in range(1, len(values)):
        vertex_bit = subset & -subset
        vertex = vertex_bit.bit_length() - 1
        rest = subset ^ vertex_bit
        values[subset] = values[rest] - values[rest & ~adjacency[vertex]]
    return values


def edge_list(adjacency):
    return [
        (u, v)
        for u, v in combinations(range(len(adjacency)), 2)
        if adjacency[u] & (1 << v)
    ]


def direct_coefficients(edges):
    """Multiply out 1 - product(1 - x_u*x_v) in the idempotent ring."""
    factors = {0: 1}
    for u, v in edges:
        union_mask = (1 << u) | (1 << v)
        updated = factors.copy()
        for mask, coefficient in factors.items():
            union = mask | union_mask
            updated[union] = updated.get(union, 0) - coefficient
        factors = {mask: value for mask, value in updated.items() if value}
    return {mask: -value for mask, value in factors.items() if mask}


def mobius_coefficients(adjacency):
    """Invert the truth table of the function that detects an induced edge."""
    n = len(adjacency)
    values = [0] * (1 << n)
    for subset in range(1, len(values)):
        bit = subset & -subset
        rest = subset ^ bit
        values[subset] = int(bool(values[rest] or (adjacency[bit.bit_length() - 1] & rest)))
    for vertex in range(n):
        bit = 1 << vertex
        for start in range(0, 1 << n, 2 * bit):
            for subset in range(start, start + bit):
                values[subset + bit] -= values[subset]
    return {subset: value for subset, value in enumerate(values) if value}


def balanced_graph(n, k):
    adjacency = [0] * n
    for center in range(k):
        adjacency[center] = ((1 << k) - 1) ^ (1 << center)
    for leaf in range(k, n):
        center = (leaf - k) % k
        adjacency[leaf] = 1 << center
        adjacency[center] |= 1 << leaf
    return adjacency


def check_witnesses(values):
    require(tuple(values[n] - 1 for n in range(1, 17)) == KNOWN_F, "published values")
    for n in range(1, 21):
        core_order = min(range(1, n + 1), key=lambda k: clique_value(n, k))
        adjacency = balanced_graph(n, core_order)
        direct = direct_coefficients(edge_list(adjacency))
        mobius = mobius_coefficients(adjacency)
        require(direct == mobius, ("coefficient disagreement", n, core_order))
        require(len(direct) == values[n] - 1, ("witness support", n, core_order))
    print("Direct expansion and Mobius inversion agree on every coefficient for n=1..20.")
    print("Witness f(G) for n=17..20:", *(values[n] - 1 for n in range(17, 21)))


def canonical(adjacency):
    """Encode the graph by its least upper triangle with vertices degree-sorted."""
    degrees = [bin(neighbors).count("1") for neighbors in adjacency]
    groups = [tuple(v for v, d in enumerate(degrees) if d == degree) for degree in sorted(set(degrees))]
    best = None
    pairs = [(u, v) for v in range(1, len(adjacency)) for u in range(v)]
    for blocks in product(*(permutations(group) for group in groups)):
        order = sum(blocks, ())
        code = sum(1 << i for i, (u, v) in enumerate(pairs) if adjacency[order[u]] & (1 << order[v]))
        if best is None or code < best:
            best = code
    return best


def connected_representatives(max_order):
    """Grow all connected graphs by adding one vertex with a nonempty neighborhood."""
    representatives = {1: [(0,)]}
    for n in range(2, max_order + 1):
        seen = {}
        bit = 1 << (n - 1)
        for adjacency in representatives[n - 1]:
            for neighbors in range(1, bit):
                extended = tuple(
                    mask | (bit if neighbors & (1 << v) else 0)
                    for v, mask in enumerate(adjacency)
                ) + (neighbors,)
                seen.setdefault(canonical(extended), extended)
        representatives[n] = list(seen.values())
    expected = (1, 1, 2, 6, 21, 112, 853)
    require(tuple(map(len, representatives.values())) == expected[:max_order], "core generation")
    return representatives


def weighted_core_terms(adjacency):
    """Return (f(core), [(independent centers, multiplier), ...])."""
    n = len(adjacency)
    full = (1 << n) - 1
    support = [int(value != 0) for value in euler_values(adjacency)]
    core_f = sum(support) - 1
    for vertex in range(n):
        bit = 1 << vertex
        for subset in range(1, full + 1):
            if subset & bit:
                support[subset] += support[subset ^ bit]
    terms = []
    for size in range(1, n + 1):
        for centers in combinations(range(n), size):
            center_mask = sum(1 << v for v in centers)
            neighbors = 0
            for v in centers:
                neighbors |= adjacency[v]
            if center_mask & neighbors == 0:
                multiplier = (1 << bin(neighbors).count("1")) * support[full ^ (center_mask | neighbors)]
                terms.append((centers, multiplier))
    return core_f, terms


def multiple_leaf_assignments(t, total):
    if t == 0:
        yield ()
    elif t == 1:
        yield (total,)
    else:
        for first in range(2, total - 1):
            yield first, total - first


def check_small_whiskered(values, representatives):
    exact_cases = []
    for n in range(2, 18):
        for t in range(3):
            for h in range(1, n // 2 + 1):
                k = t + h
                total = n - t - 2 * h
                if total < 2 * t or (t == 0 and total != 0):
                    continue
                weight_sum = 0
                if t:
                    quotient, remainder = divmod(total, t)
                    weight_sum = ((t + remainder) << quotient) - t
                lower = (1 << (k - 1)) * weight_sum + (1 << h) - 1 + values[k] - 1
                if lower >= values[n] - 1:
                    continue
                smallest = 1 << n
                for adjacency in representatives[k]:
                    core_f, terms = weighted_core_terms(adjacency)
                    for locations in combinations(range(k), t):
                        for leaf_counts in multiple_leaf_assignments(t, total):
                            weights = [1] * k
                            for v, leaves in zip(locations, leaf_counts):
                                weights[v] = (1 << leaves) - 1
                            score = core_f + sum(
                                multiplier * prod(weights[v] for v in centers)
                                for centers, multiplier in terms
                            )
                            smallest = min(smallest, score)
                require(smallest >= values[n] - 1, ("whiskered", n, t, h, smallest))
                exact_cases.append((n, t, h, smallest))
    print("Small whiskered cases requiring enumeration (n, centers with multiple leaves, centers with one leaf, minimum f):", exact_cases)


def partitions(total, least=2):
    if total == 0:
        yield ()
    for part in range(least, total + 1):
        for rest in partitions(total - part, part):
            yield (part,) + rest


def rooted_signatures(representatives):
    """Record (q(S), q(S minus the cut vertex's neighbors), multiplicity)."""
    signatures = set()
    for adjacency in representatives:
        values = euler_values(adjacency)
        full = len(values) - 1
        for neighbors in range(1, full + 1):
            counts = Counter((values[s], values[s & ~neighbors]) for s in range(full + 1))
            signatures.add(tuple(sorted((a, b, count) for (a, b), count in counts.items())))
    return signatures


def two_branch_support(first, second):
    return sum(
        count_x * count_y * (int(a * c != 0) + int(a * c != b * d))
        for a, b, count_x in first
        for c, d, count_y in second
    )


def check_small_cuts(values, representatives):
    signatures = {k: rooted_signatures(representatives[k]) for k in (3, 4)}
    exact_cases = []
    for n in range(2, 19):
        for parts in partitions(n - 1):
            if len(parts) < 2:
                continue
            branch_product = prod(values[s] for s in parts)
            lower = branch_product + len(parts)
            if parts[0] == 2:
                lower = max(lower, 2 * branch_product)
            if parts[-1] == 2:
                lower = max(lower, 3 * (1 << len(parts)) - 2)
            if lower >= values[n]:
                continue
            require(len(parts) == 2 and all(s in signatures for s in parts), ("cut partition", parts))
            smallest = min(two_branch_support(x, y) for x in signatures[parts[0]] for y in signatures[parts[1]])
            require(smallest >= values[n], ("cut support", n, parts, smallest))
            exact_cases.append((n, parts, smallest))
    print("Small cut cases requiring enumeration (n, branch orders, minimum F):", exact_cases)


def check_numerical_bounds(values):
    pairs = 0
    for q in range(15, LARGE_Q):
        for p in range(2, min(SMALL_P - 1, q) + 1):
            require(values[p] * values[q] >= values[p + q + 1], ("pair bound", p, q))
            pairs += 1
    for p in range(3, SMALL_P):
        r = (p + 12) // 12
        require(values[p] >= (1 << (r + 1)) - 1, ("growth bound", p))
    for s in range(2, 15):
        require(values[s] ** 2 >= 1 << s, ("small branch bound", s))
    for n in (18, 19, 20):
        require(clique_value(n, 4) <= 1 << (n // 2), ("whiskered doubling base", n))
    for n in (19, 20):
        require(clique_value(n, 4) <= 1 << ((n - 1) // 2), ("cut doubling base", n))
    require(values[2] == 2, "A(2)")
    print(f"Verified {pairs} finite pair inequalities and all numerical growth bases.")


def main():
    maximum = LARGE_Q + SMALL_P - 1
    values = [0] + [min(clique_value(n, k) for k in range(1, n + 1)) for n in range(1, maximum + 1)]
    representatives = connected_representatives(7)
    check_numerical_bounds(values)
    check_small_whiskered(values, representatives)
    check_small_cuts(values, representatives)
    check_witnesses(values)
    print("All A402716 verification checks passed.")


if __name__ == "__main__":
    main()
