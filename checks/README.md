# Checks of the cubic reduction

Use Python 3.10 or later with its standard library. Run `python3 -B checks/verify.py` from the root. The program runs [controls.py](controls.py) twice with different hash seeds and compares the output with [counts.txt](counts.txt). Failures raise exceptions.

- [basics.py](basics.py) checks all pairs of distinct prescribed faces in a five-point support, up to three pair cuts, the local two-tip implication on eight labels, groups with one central book with two through six tips and up to four sources, and the pivots for all 32 colorings of a five-point support.
- [transfer.py](transfer.py) enumerates the exchange in Section 11 after fixing disjoint pairs, with the second neighbor's petal ranging over the six pairs of four available labels. The test allows either side to use either point of the common petal. It also checks the case of equal unused points and a tip in the opposite class pair, where the proposed private members clash. It checks full-row demands, then tests the excess inequality on every partial function without a fixed point on one through five labelled vertices.
- [construct.py](construct.py) constructs matchings and tests page retention on every bipartite graph with part sizes (2,5), (3,4) and (4,3). It compares the size with a vertex cover, checks the page counts and checks that every book losing pages has retained free tips used nowhere else.
- [controls.py](controls.py) also checks the numerical estimates at explicit sample values and tests ten false configurations or claims. In particular it rejects an attempted retention that reuses a tip after deleting other pages from the same book.

All of these are deterministic finite checks. The size-independent proofs and the dependencies are given in [the article](../paper.pdf).
