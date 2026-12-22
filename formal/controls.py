"""Small actual families for the Exchange. No external packages or project imports."""
from itertools import combinations, product


def check(ok, message):
    if not ok:
        raise ValueError(message)


def pack(rows):
    return all(len(a & b) <= 2 for a, b in combinations(rows, 2))


def has_larger(family, packing):
    check(set(packing) <= family and pack(packing), "invalid reference packing")
    return any(pack(c) for c in combinations(family, len(packing) + 1))


def owners(t, packing):
    return {i for i, v in enumerate(packing) if len(v & t) >= 3}


def main():
    # Up to renaming choose u=0, h=2, x=4 and (p,p')=(6,7).
    # In a neighboring petal try every equality pattern for (z,z').
    K, L, A, P = map(frozenset, ((0,1), (2,3), (4,5), (6,7)))
    patterns = ((6,7), (7,6), (6,8), (8,6), (7,8), (8,7), (8,9))
    passes = blocked = equal_gain = collisions = 0
    special = 0
    for g, y, (z, mate) in product((0, 1, 10), (4, 5), patterns):
        Q = frozenset((z, mate))
        old = [K | A, L | A, K | P, L | Q]
        new = [K | {4,6}, L | {y,z}, A | {0,2}, K | {2,7}, L | {g,mate}]
        check(all(len(t) == 4 for t in old + new), "wrong row size")
        check([owners(t, old) for t in new] == [{0,2}, {1,3}, {0,1}, {2}, {3}],
              "incorrect owner support")
        family = set(old + new)
        if mate == 7:
            # Equality can block the exchange when g lies in K.
            if g in K:
                check(not pack(new) and not has_larger(family, old), "expected collision")
                collisions += 1
            else:
                check(pack(new) and has_larger(family, old), "unexpected collision")
                equal_gain += 1
            continue
        # A retained real packing row must survive the exchange.
        extra = frozenset((2,6,9,11)) if z != 9 and mate != 9 else frozenset((2,6,11,12))
        check(all(len(extra & t) <= 2 for t in old + new), "unintended extra contact")
        check(pack(new + [extra]) and has_larger(family | {extra}, old + [extra]),
              "no five-to-six exchange")
        passes += 1
        special += int((z, mate) == (7, 6) and g in K)
        # One additional owner of exactly one replacement violates support.
        # Prove by exhaustive search that even another augmentation is impossible.
        for i, t in enumerate(new):
            r = next(frozenset(face) | {11} for face in combinations(sorted(t), 3)
                     if not owners(frozenset(face), old))
            check(owners(r, new) == {i}, "not an isolated support change")
            check(not has_larger(family | {r}, old + [r]), "support defect missed")
            blocked += 1
    check((passes, special, collisions, equal_gain, blocked) == (30,4,8,4,150), "coverage")
    print("PASS 30 exchanges with a retained row, including 4 two-cycle instances")
    print("PASS equal mates: 8 collisions and 4 augmentations")
    print("PASS 150 single-support changes with no possible larger packing")


if __name__ == "__main__":
    main()
