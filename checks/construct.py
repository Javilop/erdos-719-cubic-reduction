"""Matching reduction for points off the packing. Each row is a book."""
from itertools import product
from basics import require


def reduce_tips(books):
    # books[i] lists the unreserved exterior tips of book i.
    copies = [(i, u) for i, t in enumerate(books) for u in range(min(2, len(t)))]
    mate = {}

    def add(c, seen):
        for z in sorted(books[c[0]]):
            if z in seen:
                continue
            seen.add(z)
            if z not in mate or add(mate[z], seen):
                mate[z] = c
                return True
        return False

    for c in copies:
        add(c, set())
    left = set(copies) - set(mate.values())
    right = set()
    while True:
        neighbours = {z for i, _ in left for z in books[i]}
        require(neighbours <= set(mate))
        if neighbours == right:
            break
        right = neighbours
        left.update(mate[z] for z in right)
    keep = [set() for _ in books]
    for i, c in copies:
        if (i, c) in left:
            keep[i].update(books[i])
    for z, (i, _) in mate.items():
        keep[i].add(z)
    return keep, len(mate), left, right


def validate(books, kept):
    require(len(books) == len(kept))
    require(len(set().union(*kept)) <= 2 * len(books))
    for i, (row, selected) in enumerate(zip(books, kept)):
        require(selected <= row and len(selected) >= min(2, len(row)))
        if selected != row:
            require(all(not selected & other for j, other in enumerate(kept) if i != j))


def enumerate_graphs():
    checked = cuts = reached = 0
    for m, n in [(2, 5), (3, 4), (4, 3)]:
        choices = [{z for z in range(n) if a >> z & 1} for a in range(1 << n)]
        for books in product(choices, repeat=m):
            keep, value, left, right = reduce_tips(books)
            validate(books, keep)
            # Independent upper bound from the alternating-set vertex cover.
            cost = len(right) + sum(min(2, len(b)) for b in books) - len(left)
            require(value == cost)
            checked += 1
            cuts += int(list(books) != keep)
            reached += int(bool(left))
    return checked, cuts, reached
