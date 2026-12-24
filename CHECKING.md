# Checking the point bounds

The [supplement](Points.pdf) proves two results about face covers of finite families of $(r+1)$-sets. The face size is $r$, the size of a maximum packing is $m$, and a weak row has at most one private replacement. These results concern a reduction in a partial approach to [Erdős 719](https://erdosproblemaday.com/problem/719). The original decomposition question remains open.

| Minimality for a counterexample satisfying $\tau>r\nu$ | Points in the packing | Points in the whole family |
| --- | ---: | ---: |
| Minimum packing number among violations with at most $\ell$ weak rows in some maximum packing | $2m+r-3$ | $3m+r-3$ |
| Minimum packing number among all violations | $2m+r-3$ | $2m+r-3$ |

Both rows assume $r\ge3$. The entries are upper bounds. Minimality is among subfamilies of the starting family. In the first row the packing must witness the restriction. In the second row, a maximum packing maximizing the size of its union covers every point. Arbitrary packings in arbitrary families need not span the ground set.

## Check the conclusions before the proofs

[Interfaces.lean](formal/Interfaces.lean) defines `Pack` directly by intersection sizes and global maximality of the cardinality. `Budget` requires all purchased sets to have exactly $r$ points. The private counts filter all members outside the packing by checking each possible owner. `weak` literally counts rows with at most one such member. The file proves equivalence to the predicates used inside the proofs.

[PointAudit.lean](formal/PointAudit.lean) states the following results with these definitions.

| Declaration | What to check |
| --- | --- |
| `three`, `two` | In the four-set case a violation gives a subfamily still violating the inequality on at most $3m$ or $2m$ points respectively. Here $m$ belongs to the resulting subfamily. Only the first conclusion also preserves the upper bound on the number of weak rows. |
| `restricted`, `unrestricted` | The corresponding statements for $r\ge3$ in the table. The code adds 3 on the left to avoid truncated subtraction. |
| `pair` | Any two rows together contain at most two points absent from all the other rows in a restricted minimum violation. |
| `best` | The spanning statement under unrestricted minimality. |
| `six`, `truncate` | The separate unconditional compression of Theorem B. It keeps the original packing, the private counts truncated at a prescribed $t\ge2$ and equivalence at **every** cover budget. |
| `basic` | A bound of $3m+r-1$ with the weak-row restriction, valid already for $r\ge1$. |

## Follow the proofs

- [Allot](formal/Allot.lean), [SelectPages](formal/SelectPages.lean) and [Lift](formal/Lift.lean) select private pages at distinct exterior points and lift any cover. [Compression](formal/Compression.lean) passes from selected pages to the induced family on their union.
- [Surplus](formal/Surplus.lean) uses a largest minimizer to get strict Hall inequalities. [Books](formal/Books.lean) identifies the common base, [SafePlan](formal/SafePlan.lean) chooses a tip and its owner, and [DeleteTip](formal/DeleteTip.lean) proves that deleting this tip and base preserves every other rich row. [MinimumPoints](formal/MinimumPoints.lean) gives at most $m$ exterior points.
- [Minimum](formal/Minimum.lean) and [Connected](formal/Connected.lean) handle cuts of the row graph. [Leaf](formal/Leaf.lean), [Direction](formal/Direction.lean) and [Last](formal/Last.lean) handle a single row. [Guards](formal/Guards.lean) proves the exchange of three members for two rows. [Side](formal/Side.lean), [Group](formal/Group.lean) and [Twin](formal/Twin.lean) obtain two covering faces for the remaining contacts. [DeletePair](formal/DeletePair.lean), [PairLocal](formal/PairLocal.lean) and [LastPoints](formal/LastPoints.lean) give Claim 3 and the final ground-set bounds.
- [Critical](formal/Critical.lean), [Anchors](formal/Anchors.lean), [Movement](formal/Movement.lean) and [Reach](formal/Reach.lean) prove the spanning assertion. The invariant concerns the fixed part of each row. Degrees of the other points can change.

## Relation to the original cubic bound

The new point bounds and the unconditional compression do not use the census of exceptional rows or the four-owner choice lemma. [Census.lean](formal/Census.lean) separately checks the numerical implications of the inequalities in Sections 6–17 of the [original article](paper.pdf). In particular `conditional_cubic` requires the structural estimates as a hypothesis named `written`. The bound $855050\ell^3$ on packing size depends on that written proof. The [crossing proof](formal/Crossing.lean) still supplies the five-for-four exchange from Section 11.

For a mathematical reading of the written estimates, the following details make the dependencies explicit.

- Section 4 has at most four owners. Each uses a distinct triple of the contact. This is the size restriction in [the selection proof](https://github.com/Javilop/erdos-719-single-replacements/blob/b705824bd5c0db395b4b46728a6eb608235197f3/formal/OneSelection.lean#L28-L34).
- In Section 8 a row without an arrow has no **outgoing** arrow. Count two-mark rows with no outgoing arrow, one source per target and the remaining incoming arrows. The first count plus the number of targets other than two-mark rows is at most $D$. There are $N$ two-mark targets. Repetition costs at most $3D$ more.
- Each receiver is assigned to just one class in Section 9. The irregular-row bound works for any such assignment. In Section 11 the two new private members use the mark pairs of the neighbouring regular rows.
- In Section 13 a common triple of adjacent full supports contains their two tips, since no other row meets a full support in three points. Fixing an endpoint leaves six choices for a triple containing its tip. Each occurs in at most one support outside the endpoints of the maximal matching.
- In Section 15 the two source pairs have one common point. Their other elements must lie in the two set differences, since each source meets the support in at most two points. This gives $a(4-a)^2$.
- Theorem B provides an alternative proof of the point reduction in Sections 17–18. In the original matching description all free tips of a reached book are reached and matched.

## Reproduce

From the repository root run `python3 -B checks/verify.py` for the original finite examples. Then run the following in a fresh checkout with Lean 4.36.0, Lake, leanchecker and Python 3.11 or newer.

```sh
cd formal
python3 -B controls.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Prod Mathlib.Combinatorics.Enumerative.DoubleCounting
lake build
bash ci/check.sh
```

The [driver](formal/ci/check.sh) performs two fresh kernel replays, one of `Crossing` and one of `PointAudit`, including their imports. The crossing test covers six axiom reports and three changed statements. The [new checker](formal/points.py) compares the 158 named theorems with a frozen list and checks each axiom report. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. It also checks [12 positive declarations](formal/ci/Targets.lean.in) and requires [34 modified conclusions](formal/ci/mutations.json) to fail by type mismatch on their proof lines. That tests sensitivity to the statement. A rejected modification may itself be true.
