# Sources

The finite examples use the Python standard library. The formal directory is licensed under Apache 2.0. Its build downloads [Lean](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4) separately at the pinned versions. Its installation and check scripts adapt the author’s [formal verification package](https://github.com/Javilop/erdos-719-double-insertions/tree/4990f0eb15e77079e43042ef1163618c5156a6a3/formal).

The [article](paper.pdf) credits the question of Erdős and Sauer, the covering conjecture of Aharoni and Zerbib, the private replacements of C. Davis and contributors, and the author's prior work.

- [Rigidity and two weak rows](https://github.com/Javilop/erdos-719-rigidity/tree/a08b8176c17f60a4978d1a7f1ff8f3de2bec83d9) gives the previous threshold and the two-face transfer rule.
- [Single private replacements for four-sets](https://github.com/Javilop/erdos-719-single-replacements/tree/b705824bd5c0db395b4b46728a6eb608235197f3) gives the selection lemma, including its formalization.
- [Three weak rows in triple covers](https://github.com/Javilop/erdos-719-three-weak-rows/tree/f9892ff5bc38e85b158cf82de259b47490badfab) gives the earlier fixed-parameter case and several local arguments used here. The checks of top prescriptions, small pair cuts and the two-tip partner rule are adapted from that repository under its MIT license. The other test families address this article.

The [notice for the text and data](LICENSE-DATA) applies to the article and documentation. The [MIT license](LICENSE) applies to the code.

[Points in a minimum violation](Points.pdf) uses Hall's marriage theorem via Mathlib, the component argument of [Parker](https://arxiv.org/abs/2406.06501) and the author's earlier [row tests](https://github.com/Javilop/erdos-719-small-packings/tree/07bee487fa47143ce78e1e67630e7748acc6b923) and [argument for triples](https://github.com/Javilop/erdos-719-link-covers/tree/6929656f4423321bcf5b69bb7e81b2a28060f6a1). The text, including the supplement, is covered by LICENSE-DATA.
