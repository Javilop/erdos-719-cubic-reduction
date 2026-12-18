"""Direct tests of the cross between two classes and of full-row requests."""
from itertools import combinations, product
from basics import S, avoiding, require, subsets, touch


def exchange():
    left, right, shared = S((0, 1)), S((2, 3)), S((5, 6))
    first = S((7, 8))
    # Neither partner's fresh points can enter the core, tips or shared pair.
    # Partners can be equal, overlap or be disjoint.
    seen, witness = [0, 0, 0], 0
    for last in subsets(S((7, 8, 9, 10)), 2):
        rows = (left | shared, left | first, right | shared, right | last)
        require(avoiding(rows))
        for h, g, x, y, p, z, u in product(right, (0, 1, 4), shared, shared,
                                            first, last, left):
            t, s = left | {x, p}, right | {y, z}
            extra = shared | {u, h}
            a = left | {h} | (first - {p})
            b = right | {g} | (last - {z})
            ins = (t, s, extra, a, b)
            owners = [{i for i, v in enumerate(rows) if touch(v, r)} for r in ins]
            require(owners == [{0, 1}, {2, 3}, {0, 2}, {1}, {3}])
            if (first - {p}) == (last - {z}) and g in left:
                require(touch(a, b) and not avoiding(ins))
                witness += 1
            else:
                require(avoiding(ins))
                seen[len(first & last)] += 1
    return seen, witness


def prescribed():
    # Colour the four points of a third owner core or petal. Every
    # prescription uses one core point and two different petal points.
    row = S(range(4))
    checked = 0
    for k in range(5):
        for core in subsets(row, k):
            menu = [t for t in subsets(row, 3) if len(t & core) == 1]
            for m in range(len(menu) + 1):
                for demands in combinations(menu, m):
                    if m >= 3:
                        require(k == 1 and m == 3)
                        require({t - core for t in demands} == set(subsets(row - core, 2)))
                    checked += 1
    return checked


def guard_excess():
    # All partial functions with no fixed point through five vertices.
    # A vertex receiving two or more arrows can pay four faces.
    tested = 0
    for n in range(1, 6):
        subsets_bits = list(range(1 << n))
        for f in product(*[[j for j in range(-1, n) if j != i] for i in range(n)]):
            indeg = [f.count(j) for j in range(n)]
            excess = [max(0, d - 1) for d in indeg]
            best = 0
            edges = [1 << i | 1 << j for i, j in enumerate(f) if j >= 0]
            for a in subsets_bits:
                if any(a & e == e for e in edges):
                    continue
                best = max(best, sum(x for j, x in enumerate(excess) if a >> j & 1))
            require(3 * best >= sum(excess))
            tested += 1
    return tested
