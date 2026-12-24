# The five-for-four exchange

[Article](../paper.pdf) · 22 December 2026. The [formal proof](Crossing.lean) checks the ten intersections in Section 11 and constructs a larger packing when the spare points differ. For a maximum packing this forces coincidence and gives the endpoint bound. The same proof covers the reversed two-cycle exchange in Section 13 of *Three weak rows*. Obtaining the crossings and the subsequent payments are written arguments.

## Scope

Crossing.lean uses arbitrary ambient types and actual finite sets of points. It imports only Mathlib.Data.Finset.Card. The proof applies to any packing satisfying the supplied ownership and membership conditions, including any number of rows outside the exchange. It requires neither an enumeration of equality patterns nor a bound on the ambient size.

The namespace is Crossing.Arrow. An arrow has disjoint pairs K,L,A with h in L, u in K and g outside L and A. An arm gives x in A and two different points p and mate outside K,L,A and distinct from g. On the right these variables stand for y,z,z′. No inequality between x and y is assumed. The two neighboring petals may overlap or coincide. Supported checks inclusion in the actual family and restricts every packed row meeting a given member in at least three points to its indicated owner list.

| Declaration | Inputs | Proved conclusion |
|---|---|---|
| geometry | An arrow, two arms, left mate different from right mate | All ten intersection bounds for the five replacement members |
| fiveForFour | Geometry inputs, a packing M in F of four-sets, Base, Left and Right | An actual packing in F of size exactly the size of M plus one |
| forcedMate | A maximum packing with both crossings and their private pages | The unused points must agree |
| uniqueRight | As above, fixing any left crossing | Any two eligible right crossings have the same neighboring packed row |
| lowEndpoint | A maximum packing and the retained arrow with its extra member | At least one endpoint has at most one distinct eligible neighboring row |
| twoCycles | Packing and exchange data with the right mate equal to the chosen left point | A larger packing, since the two unused points differ |

The construction first adds the five rows to all unaffected rows. Removing at most four old rows gives at least the required size. A subset of that size gives the exact cardinality. The maximality implication uses maximum **size**, not just maximality by inclusion.

## Interface to the two papers

* [kkztr3, §11](https://github.com/Javilop/erdos-719-cubic-reduction/blob/ac93484e10f0b2ea8abd59028290e7602ffeb744/paper.tex). Section 10 gives the two endpoints V=K∪A and Z=L∪A and the tip conditions. The arrow gives E=A∪{h,u} supported on them. Section 11 provides the clean crossings T=K∪{x,p}, S=L∪{y,z}. Each corresponding clean neighboring row has its private member K∪{h,p′} or L∪{g,z′} by the two marked deletions. Thus every crossing used to define degree satisfies Left or Right. The lowEndpoint conclusion supplies exactly the low-endpoint claim. Subsequent simultaneous payments are separate.
* [5deb3r, §13](https://github.com/Javilop/erdos-719-three-weak-rows/blob/213b424413b0feffcd26a0f8e3a5d5d7f15fc898/paper.tex). Take A=A₁, both neighboring petals A₂, the left arm with (p,p′)=(p₀,p₁) and the right arm with (z,z′)=(p₁,p₀). Here g belongs to K. The supplied exclusive crossings T,S and the extra E, together with the private members of V₂ and Z₂, meet the hypotheses of twoCycles. The derivation of the crossings from escaped members remains written.

This verification covers the common exchange and its stated consequences. It does not derive the preceding existence and payment arguments or verify either article in full.

## Reproduction

Run in this directory with Lean 4.36.0 and Python 3.10 or later.

```sh
python3 -B controls.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Combinatorics.Hall.Finite Mathlib.Data.Finset.Max Mathlib.Data.Fintype.Prod Mathlib.Combinatorics.Enumerative.DoubleCounting
lake build
bash ci/check.sh
```

The Python script checks named small families by direct subset search. Up to renaming there are seven identifications of z,z′ with p,p′, two choices of y relative to x, and three choices of g relative to K and u. All thirty unequal-mate profiles extend a packing with a retained row. With equal mates the eight profiles having g in K block augmentation, while four with g outside K still allow it. For each positive unequal-mate profile the script changes the support of each replacement in turn by adding one packed owner. All 150 such small families have no larger packing. The negative tests concern the exchange hypotheses, not the global conjecture.

The formal check inspects the axioms of 6 declarations in `Crossing.Arrow`, reruns the original source, requires rejection of 3 changed conclusions and performs a fresh kernel replay. A rejected edit shows the original proof no longer establishes the modified statement.

## Point reductions

See [the supplementary proof guide](../CHECKING.md) for all 29 additional modules. The commands above also run the [point audit](PointAudit.lean), check the 158 axiom reports, test the 12 interfaces, reject 34 modified signatures and run the second fresh replay.
