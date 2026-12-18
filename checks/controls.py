"""Independent finite checks. The unbounded arguments are in paper.pdf."""
from itertools import product
from basics import (S, avoiding, block_pivot, cover, partner_test, require,
                    star_book_cost, subsets, top_and_pairs)
from construct import enumerate_graphs, validate
from transfer import exchange, guard_excess, prescribed


def inequalities(d):
    require(d >= 1)
    exc = 6 * d**2 + 5 * d
    require(4 * exc <= 8 * d * (6 * d))
    forbidden = 18 * d + 8 * d
    loss = 2 * (exc - d) + 6 * d * forbidden
    require(loss <= 176 * d**2)
    blocked = (30 * d + 3) * d + d * (d - 1)
    require(blocked <= 33 * d**2)
    require(loss + 2 * blocked + 4 * d <= 250 * d**2)
    p = d
    s = 1000 * p**2
    m = (p + 7 * s + 17 * p + 14 * p + 18 * p**2 + 48 * p * s
         + (16 * 22 + 48) * 2 * p * s)
    require(m <= 855050 * p**3 < 10**6 * p**3)


def negatives():
    # Each corrupted configuration must fail a stated invariant.
    v = S(range(5))
    full = subsets(v, 4)
    bad = [lambda: validate([{0, 1, 2}], [{1}]),
           lambda: validate([{0, 1, 2}], [{0, 5}]),
           lambda: validate([{0, 1, 2}, {0, 1}], [{0, 2}, {0, 1}]),
           lambda: validate([{0, 1, 2}], [{0, 1, 2}]),
           lambda: require(cover(full, [S((0, 1, i)) for i in [2, 3, 4]])),
           lambda: require(cover(full, [S((0, 1, 2)), S((1, 2, 3))])),
           lambda: require(avoiding([v - {0}, v - {1}])),
           lambda: require(avoiding([S((0, 1, 2, 7)), S((2, 3, 0, 7))])),
           lambda: require(any(all(col[i] != col[(i + 1) % 3] for i in range(3))
                               for col in product((0, 1), repeat=3))),
           lambda: require(any(sum(len(f & {0, 1}) > 0 for f in subsets(row, 3)) <= 2
                               for row in full))]
    for trial in bad:
        try:
            trial()
        except ValueError:
            continue
        raise RuntimeError("negative test accepted")
    return len(bad)


def main():
    print("Top prescriptions and pair cuts:", top_and_pairs())
    print("Book options checked, possible contacts:", partner_test())
    print("Groups at a book:", star_book_cost())
    print("Cross exchanges by overlap, forced clashes:", exchange())
    print("Third-owner demands:", prescribed())
    print("Partial functions:", guard_excess())
    print("Valid pivots by number of core points:", block_pivot())
    print("Tip graphs, changed, alternating set nonempty:", enumerate_graphs())
    for d in [*range(1, 10001), 10**20, 10**100]:
        inequalities(d)
    print("Arithmetic spot checks:", 10002)
    print("Negative tests rejected:", negatives())


if __name__ == "__main__":
    main()
