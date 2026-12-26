# Which point bounds the Lean statements prove

For [Theorem 1 of the original paper](paper.tex#L60-L80) start with a finite family $F$ of four-sets and choose a maximum packing $M$ witnessing the weak-row restriction. A smaller witness is denoted by $H,N$. Its packing number $m$ is $|N|$, so the bound on $|\bigcup H|$ must use $|N|$ even if $|N|$ is smaller than $|M|$.

## Reading the statements

Every symbol in the following table is defined in [Interfaces.lean, lines 13–26](formal/Interfaces.lean#L13-L26).

| Paper | Lean at rank three | Check |
| --- | --- | --- |
| A family of four-sets | `∀ T ∈ F, T.card = 4` | `F` and its members are finite sets. Duplicate rows and repeated points disappear. |
| Maximum packing | `Pack 3 F M` | Two distinct rows avoid each other exactly when their intersection has fewer than three points. The last quantifier compares every packing with $M$ by size. |
| Private to $R$ | The filter inside `count 3 F M R` | A member outside $M$ shares a triple with $R$ and shares none with any other row of $M$. |
| At most $ℓ$ weak rows | `weak 3 F M ≤ ℓ` | The outer filter counts rows with zero or one private member. It is evaluated again in the new family. |
| $τ(F)>3ν(F)$ | `¬ Budget 3 F (3 * M.card)` | A budget witness is a set of at most $3\lvert M\rvert$ triples meeting every member by inclusion. Negating this says every triple cover has size strictly larger than $3\lvert M\rvert$. |
| Points of the witness | `(H.biUnion id).card` | This counts all points in $H$, including those outside the packing $N$. |

## Three distinct conclusions

1. **With the restriction.** [`PointAudit.three`](formal/PointAudit.lean#L69-L74) takes the four-set condition, maximum cardinality, the weak-row bound and the failure of the budget. It returns $H⊆F$, a maximum packing $N$ of $H$, the same weak-row bound, failure of the new budget, $|N|≤|M|$ and at most $3|N|$ points. It gives the point clause with the original $6m$ improved to $3m$. It gives no bound on $m$ in terms of $ℓ$.
2. **Without the restriction.** [`PointAudit.two`](formal/PointAudit.lean#L102-L107) drops the weak-row hypothesis and conclusion and gives at most $2|N|$ points. This cannot replace the first step if the witness must still have at most $ℓ$ weak rows.
3. **Keeping the original packing.** [`PointAudit.six`](formal/PointAudit.lean#L31-L40) selects at most $6|M|$ points and takes the induced family. The same $M$ remains maximum, each row keeps its weak or rich status and every covering budget is equivalent. This is the $r=3,t=2$ instance of [Theorem B](Points.tex#L96-L100).

For [Theorem A](Points.tex#L65-L85) as stated for a minimum violation, the two notions of minimum are [`Minimal`](formal/Minimum.lean#L12-L19) and [`Critical`](formal/Critical.lean#L12-L16) with a maximum packing of size $m$. See [`packed_points`, `restricted_points` and `all_points`](formal/LastPoints.lean#L33-L94). At rank three the two added threes cancel. The restricted estimate for the packing alone is $2m$ and the estimate for the whole family is $3m$. In the unrestricted case the whole family has at most $2m$ points.

## Scope of verification

To get **both** bounds on one witness, first take the smaller family supplied by the written packing argument. Then apply `three` inside it. The packing number cannot increase, so the cubic bound is retained. [`conditional_cubic`](formal/Census.lean#L56-L80) spells out the written input as an explicit hypothesis. The point checks do not prove this hypothesis or Theorem 2.

The existing [signature checks](formal/ci/Targets.lean.in#L49-L77) use the names from the table. [PaperPoints.lean](formal/PaperPoints.lean) adds a separate translation using literal common triples and a universal statement about every cover. Its two final proofs invoke `three` and `two` directly after proving the translations. From `formal/` after the ordinary build, run

```sh
lake env lean -DwarningAsError=true PaperPoints.lean
```

The two axiom reports should use only `propext`, `Classical.choice` and `Quot.sound`.
