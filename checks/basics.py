"""Small unlabelled rules tested on labelled sets. No graph library required."""
from itertools import combinations, product

S = frozenset


def subsets(a, k):
    return [S(b) for b in combinations(sorted(a), k)]


def touch(a, b):
    return len(a & b) >= 3


def avoiding(f):
    return all(not touch(a, b) for a, b in combinations(f, 2))


def cover(f, triples):
    return all(any(t <= a for t in triples) for a in f)


def require(ok):
    if not ok:
        raise ValueError("configuration check failed")


def top_and_pairs():
    j = S(range(5))
    full = subsets(j, 4)
    triples = subsets(j, 3)
    both = 0
    for gs in combinations(triples, 2):
        require(any(cover(full, gs + (t,)) for t in triples))
        both += 1
    patterns = 0
    cuts = subsets(j, 2)
    for n in range(4):
        for edges in combinations(cuts, n):
            states = [v for v in full if sum(e <= v for e in edges) <= 1]
            require(states)
            for v in states:
                needed = [g for g in triples if g <= v and any(e <= g for e in edges)]
                require(len(needed) <= 2)
                require(any(cover(full, needed + list(a))
                            for a in combinations(triples, 3 - len(needed))))
            patterns += 1
    require(not any(sum(e <= v for e in map(S, ((0, 1), (1, 2), (2, 3), (3, 0)))) <= 1
                    for v in full))
    return both, patterns


def partner_test():
    universe = S(range(8))
    d = 0
    base = S((1, 2, 3))
    row = base | {d}
    examined = 0
    dangerous = 0
    for b in base:
        for e, f in ((4, 5), (5, 4)):
            first, second = base | {e}, base | {f}
            t = row - {b} | {e}
            for z in subsets(universe, 4):
                if not touch(z, t) or any(touch(z, a) for a in (row, first, second)):
                    continue
                for p in subsets(universe, 4):
                    if p == z or not touch(z, p) or touch(p, row) or touch(p, t):
                        continue
                    examined += 1
                    if touch(p, second):
                        require(e in z and f in z and d in z)
                        require(len(z & base) == 1 and b not in z)
                        require(p == z - {d} | {b})
                        dangerous += 1
    require(dangerous > 0)
    return examined, dangerous


def star_book_cost():
    # The long receiver has three possible shared points. Several pairs
    # of its tips may be used. Here take up to 6 labelled tips.
    cases = 0
    base = S((0, 1, 2))
    receiver = base | {3}
    for size in range(2, 7):
        tips = S(range(4, 4 + size))
        slots = list(product(base, subsets(tips, 2)))
        for n in range(1, min(4, len(slots)) + 1):
            for entries in combinations(slots, n):
                others = [pair | {3, g} for g, pair in entries]
                if not avoiding(others):
                    continue
                require(size > 2 or n == 1)
                pay = {base} | {pair | {g} for g, pair in entries}
                if n == 1:
                    (g, _), = entries
                    pay |= {receiver - {q} for q in base - {g}}
                else:
                    pay.update(subsets(receiver, 3))
                required = others + [receiver] + [base | {z} for z in tips]
                for g, pair in entries:
                    for q in base - {g}:
                        required.append(pair | {g, q})
                        required.extend({g, 3, q, z} for z in pair)
                require(len(pay) <= 2 * (1 + n) and cover(required, pay))
                cases += 1
    return cases


def block_pivot():
    j = S(range(5))
    full = subsets(j, 4)
    triples = subsets(j, 3)
    counts = [0] * 6
    for k in range(6):
        for cores in subsets(j, k):
            contacts = [t for t in triples if len(t & cores) == 1]
            require(len(contacts) <= 6)
            states = [v for v in full if sum(t <= v for t in contacts) <= 2]
            require(states)
            for v in states:
                paid = [t for t in contacts if t <= v]
                require(any(cover(full, paid + list(rest))
                            for rest in combinations(triples, 3 - len(paid))))
            counts[k] += len(states)
    return counts
