# A cubic reduction for triple covers

[Article](paper.pdf) · [LaTeX](paper.tex) · [Local checks](checks/README.md) · [GitHub Actions](https://github.com/Javilop/erdos-719-cubic-reduction/actions/workflows/verify.yml)

For a family of four-element sets let $\tau$ count the minimum triples needed to hit each set by inclusion. Let $M$ be a maximum packing with no repeated triple, of size $m=\nu$. A member outside $M$ is private to a row when it shares a triple with just that row of the packing. A row is weak if it has at most one private member.

**Theorem 1.** If the inequality $\tau\le 3\nu$ fails in a family admitting such a packing with at most $\ell$ weak rows, for a positive integer $\ell$, it already fails in a subfamily with that property, packing size at most $10^6\ell^3$ and at most six times its packing size in points.

**Theorem 2.** When every row is rich, put $d=3m-\tau$. Then $d\ge 0$, and all but at most $1000d^2+15d$ rows are full with isolated supports. A full row and its private members are the five four-sets on a five-point support. Isolation means that this support shares no triple with another full support.

For arbitrary $M$ remove the members touching its $p$ weak rows. If the remaining packing has at least $1015p^2$ rows that are nonfull or have a nonisolated full support, the original family satisfies the inequality. See Section 19 for the connection to [Erdős Problem 719](https://www.erdosproblems.com/719). This is a partial result. The finite reduction concerns the four-set case of [Aharoni and Zerbib, Conjecture 1.10](https://arxiv.org/abs/1611.07497). It controls the size of a witness for each fixed parameter. Arbitrary subfamilies need not be the family of all tetrahedra of a triple system.

## Point bounds · 24 December 2026

[Supplement](Points.pdf) · [LaTeX source](Points.tex) · [Lean endpoints](formal/PointAudit.lean) · [Proof guide and verification](CHECKING.md)

A minimum violation among subfamilies with at most $\ell$ weak rows in some maximum packing has at most **$3m$ points** in the four-set case. This halves the previous $6m$ upper bound. Without the weak-row restriction, a minimum violation has at most **$2m$ points**. The second assertion concerns a different minimum. It does not give $2m$ in Theorem 1.

[Compare the point statements with Theorem 1 and Theorem A](POINT-CLAUSES.md). The [literal triple check](formal/PaperPoints.lean) translates sharing a face, private membership, weak rows and the failure of every cover of the given size. The restricted conclusion keeps the weak-row constraint. The unrestricted conclusion drops it.

The proof bounds the points exclusive to any two rows together and controls private replacements at points outside the packing. The latter uses strict Hall inequalities in the restricted case and a sequence of one-row exchanges in the unrestricted case. [Theorem B](Points.pdf#page=2) gives an additional unconditional reduction to an induced subfamily, preserving the original packing and all cover budgets.

The supplement proves these point reductions in Lean. The census in Sections 3–17 giving the bound on $m$ in terms of $\ell$ still requires the written arguments. [Census.lean](formal/Census.lean) lists its inputs and derives their numerical consequences.

## Guide to the proof

- Sections 3–8 set up the local costs and count rows receiving requests.
- Sections 9–13 partition receivers by a tip and a pair. A five-for-four exchange and a simultaneous selection give the quadratic estimate.
- Sections 14–16 use the five possible choices of a row on an isolated full support. The remaining contact triples can be counted in cubic order.
- Sections 17–18 use a bipartite matching to discard exterior points while preserving the covering number, packing and number of weak rows.

## The five-for-four exchange

The [formal proof](formal/Crossing.lean) checks the ten intersections in Section 11 and constructs a larger packing when the spare points differ. For a maximum packing this forces coincidence and gives the endpoint bound. The same proof covers the reversed two-cycle exchange in Section 13 of *Three weak rows*. Obtaining the crossings and the subsequent payments are written arguments. See the [proof guide and reproduction commands](formal/README.md).

## Verification

The proofs of the original counting results are written. One input, the [selection lemma](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3), has a Lean proof. This repository provides direct checks of local arguments. The jobs test the paper examples and file hashes, then check the formal exchange and the point reductions in the supplement.

```sh
python3 -B checks/verify.py
```

A [separate verification guide](VERIFICATION-GUIDE-kkztr3.md) checks Theorem 2 and the census of Sections 14–17 step by step and matches the Lean statements to the paper.

All files other than the manifest are recorded in [SHA256SUMS](SHA256SUMS).

## Credits and licensing

Javi Lopez directed the investigation with extensive assistance from OpenAI Codex for mathematics, searches, programming, tests and preparation and revision of the text. See [sources](THIRD-PARTY-NOTICES.md), [citation](CITATION.cff), [MIT for code](LICENSE) and [CC BY 4.0 for text and data](LICENSE-DATA).

The [formal directory](formal/) is licensed under [Apache 2.0](formal/LICENSE-APACHE). The original article is unchanged. Claude assisted with critical readings and finite tests of the supplement.
