# Counting the rows in a smallest violation

This note proves the **packing clause** of [Theorem 1](paper.tex#L59-L80) from the structural inputs stated below. It follows the original census in §§14–17, including the receiver classes and the original numerical allowances. See [POINT-CLAUSES.md](POINT-CLAUSES.md) for the separate bound on the number of points.

A face is a triple. Four-sets touch when they share a face, including when equal. A packing consists of pairwise avoiding four-sets, called rows. Write $\nu$ for maximum packing size and $\tau$ for minimum face-cover size. The owners of a member are the rows it touches. A member outside the packing with just one owner is private to that row. A weak row has at most one private member. All other rows are rich.

**Claim.** Fix $\ell\ge1$. Among the subfamilies of a fixed finite family, consider those violating $\tau\le3\nu$ and admitting a maximum packing with at most $\ell$ weak rows. If any exist, choose one with minimum packing number $m$. Subject to the inputs below, $m\le855050\ell^3$.

## 1. Inputs on a packing of rich rows

In a family $H$ with maximum packing $R$ consisting of rich rows, put $d=3|R|-\tau(H)$. Use $+$ and $-$ to add and remove points. A mark at $V$ is a point deleted from $V$ in a private member. Write $b,s,t$ for the numbers of rows with one, two and three marks. Set $D=d+b$.

Private members at one row touch pairwise since two avoiding ones could replace it. A one-mark row is a **book**, with private pages $B+z$ for a fixed face $B$ and distinct tips $z$. With at least two marks, private members have a common tip $h$, since different deletions force equal additions. The five four-subsets of $V+h$ form its top. A four-mark row is **full**. Its support $V+h$ carries the whole top, consisting of the row and its four private members. A full support is isolated if it shares no triple with another full support.

These are the earlier written inputs. The stability estimates remain a separate proof obligation.

* [§4](paper.tex#L154-L192). A member of $H$ outside all tops with no book owner has two distinct two-mark owners. We use only their existence. The appendix proves this part directly.
* [§6](paper.tex#L229-L266) and [§13](paper.tex#L517-L532). We have $b+t\le d$ and at most $14d$ nonisolated full rows.
* Among the $s$ two-mark rows there is a designated subfamily of $N$ receivers. By [§8](paper.tex#L306-L337) and [§13](paper.tex#L517-L522),
$$
 s-N\le4D,\qquad N\le242D^2 .
$$
By [§9](paper.tex#L346-L361) a maximal collection of receivers in which no two of the same tip share a pair has size at most $D$.

Hence $D\le2d$ and $s\le968d^2+8d\le1000d^2$ for positive integer $d$, while $d=0$ gives $s=0$ directly.

As in [§9](paper.tex#L346-L361), assign each receiver $V$ to a class keyed by its tip and a pair $C_V$ in $V$ shared with a selected receiver of that tip. This is possible by maximality, allowing a selected receiver to use itself. There are at most $6D$ classes. In any one class the remainders outside its common pair are disjoint, since two packed rows cannot share a triple.

## 2. Why each remaining support needs many triples

In the chosen violation $F$ fix the witnessing packing $M$. Write $W$ for its $p\le\ell$ weak rows and $R=M\setminus W$. Take $H$ to consist of members avoiding every row in $W$. Every packing in $H$ extends by $W$, hence $R$ is maximum there. Its private lists are unchanged in both directions since no member of $H$ has an owner in $W$. The rich-row inputs apply. Buying all four faces of each weak row gives
$$
 3m<\tau(F)\le4p+\tau(H)=3m+p-d,\qquad 0\le d<p .
$$

Every packed row other than the row of a full support $J$ meets $J$ in at most two points. Every triple on $J$ belongs to a member of its top, hence to its row or a private member. Consequently any $V'=J-v$ can substitute for the packed row of $J$. Throughout the census **isolated** full supports are pairwise triple-disjoint, so a specified triple determines at most one of them.

A **contact triple** on $J$ is $T\cap J$ for $T\in F$ with $|T\cap J|=3$. Suppose $V'$ contains at most two such triples. Prescribe them and pad to two distinct triples on $J$. Each covers two members of the top and the two pairs overlap in at most one member. One further face covers any remaining one or two members. These three faces thus cover everything touching $V'$.

[Delete exactly the members touching $V'$](paper.tex#L550-L567). Keep every other member, even one already covered by a purchased face. The other $m-1$ packed rows remain maximum since any packing left extends by $V'$. If every other rich row retains at least two original private members, the new weak count is at most $p$. Minimality would give a cover of cost $3(m-1)$ and hence a contradiction.

[Set aside](paper.tex#L570-L584) at most $6(s+t)$ isolated supports sharing a triple with a two- or three-mark support. Such a triple must use its tip and two row points. Set aside at most $16b$ more containing a triple of a private page of a book with at most four tips. Only books with at least five tips can now lose private members. Their bases meet $V'$ in at most two points, so a lost page requires two base points and its tip in the other two positions. At most two pages are lost. Other full supports cannot lose a private member by isolation.

Thus each of the five choices of $V'$ on a remaining $J$ contains at least three contact triples. Each triple occurs in exactly two choices. We need at least fifteen incidences, hence **at least eight distinct contact triples**.

## 3. Contacts involving weak rows and books

Call the $p+b$ weak and book rows sources. If a member producing a contact on $J$ touches a source, its contact triple contains the pair where that source meets $J$. Indeed the contact and the source face meet in at least two points, and the source meets $J$ in at most two.

Every other producing member belongs to $H$ and avoids books. It is outside all tops by isolation and the supports set aside in §2. By the input from §4 of the paper it has two two-mark owners. The two faces shared with these owners are distinct, so their union is the whole member. Call this a contact of the second kind.

First count supports containing two distinct source pairs which meet. They must come from distinct sources. For two sources intersecting in $a$ points, the common point lies in their intersection and the other points in their respective differences, since neither source meets $J$ in three points. The resulting triple determines $J$. This costs at most $a(4-a)^2\le9$ choices per unordered pair of sources.

All distinct source pairs on a remaining $J$ are now disjoint. At most two occur. Each pair is in just three triples of $J$, so at most six contact triples contain a source pair. Since at least eight contacts are required, one contains no source pair and therefore comes from two two-mark owners. If $J$ has a source pair, choose one and choose a point of that contact outside the pair. That point is in a two-mark row. The three points determine $J$ by triple-disjointness. This counts at most $6(p+b)\cdot4s=24(p+b)s$ further supports, as in [§15](paper.tex#L586-L604).

## 4. Contacts from two-mark owners

The remaining supports contain no source pair. Every contact therefore comes from two-mark owners. For any one of them let $U,V$ be two witnessing owners. Their common pair is the intersection of the two faces they supply. Name it $\{r,z\}$. The producing member and its contact on $J$ have the form
$$
 T=\{r,z,x,y\},\qquad T\cap J=\{r,x,y\},\qquad
 x\in U\setminus V,\quad y\in V\setminus U .
$$
Indeed the faces contained in $U$ or $V$ cannot lie on $J$, leaving just two choices of contact. The names $r,z$ specify which occurs.

We now follow [§16](paper.tex#L607-L637). Each pair of owners allows at most four producing members, since $x,y$ each have two choices. Each such member has only four triples and each triple lies in at most one isolated support. Thus a pair accounts for at most sixteen supports. We can set aside every support with even one contact of a type already counted.

* At most $4Ds$ pairs involve a nonreceiver, by $s-N\le4D$.
* For two receivers, first count pairs for which $C_V$ is not contained in $U$, allowing either order. Fix $U$ and the class of $V$. If its class pair meets $U$ in one point, the disjoint remainders must use at least one of the other three points of $U$ each. If it misses $U$, each remainder must use two of its four points. In either case at most three choices are possible. This accounts for at most $s\cdot6D\cdot3=18Ds$ pairs.

These cases cost at most $16(4D+18D)s$ supports. For each remaining contact the intersection of its two owners equals both class pairs. Call the union of all class pairs the core. It has at most $12D$ points, including $r$. If $x$ or $y$ is in the core, order the owners so that $y$ is in it. The data $U,r,x,y$ determine the triple. After giving $U$ there are two choices of $r$ in its fixed class pair, two choices of $x$ in its remainder and at most $12D$ choices of $y$. This costs at most $48Ds$ further supports.

Every contact on a support still uncounted must have exactly one core point. A five-set with $i$ core points has at most $i\binom{5-i}{2}\le6$ such triples. This contradicts the required eight. The total allowance in this section is $16(4D+18D)s+48Ds=400Ds$.

## 5. Arithmetic and scope

Count the weak rows, the nonfull rich rows, the nonisolated full rows and the isolated supports set aside in §§2–4. This gives
$$
\begin{aligned}
m&\le p+s+t+b+14d+6(s+t)+16b\\
 &\quad +24(p+b)s+9\binom{p+b}{2}+400Ds .
\end{aligned}
$$
In [this census](paper.tex#L640-L648) use $7t+17b\le17d$, $p+b\le2p$, $D\le2p$ and $s\le1000p^2$. Then
$$
 m\le32p+7s+18p^2+848ps\le855050p^3\le855050\ell^3 .
$$

[`Census.lean`](formal/Census.lean#L56-L80) uses the original allowance, with $c=\binom{p+b}{2}$. Its hypothesis `written` includes the combinatorial inequalities. The [point clause](POINT-CLAUSES.md) applied within this witness gives a violating subfamily with the same weak-row restriction, packing number at most $m$ and at most three times its own packing number of points. Both bounds therefore hold for one witness.

## Appendix. The local input from §4

Let $T\in H$ be outside all tops with no book owner. Write its owners as $V_i=T-i+x_i$, with distinct indices $i$ and distinct outside points $x_i$ by packing. Each owner has a tip $h_i$ outside $T$, since otherwise $T$ lies in its top. Its private options avoiding $T$ are precisely
$$
 (T\setminus\{i,a\})\cup\{x_i,h_i\},\qquad a\text{ a marked point in }T .
$$
Each owner has at least one option, and a singleton list requires two marks. If $h_i=x_j$, neither $x_i$ nor $j$ can be marked, since the private member would touch $V_j$. Both remaining points of $T$ must therefore be available.

Group owners by tip. Within a group a conflict requires equal omitted pairs $\{i,a\}$. Across groups a conflict requires reciprocal tips $h_i=x_j,h_j=x_i$ and identical second deletions. Indeed if the two outside pairs share just one point, contact forces equal omitted pairs. One option would then delete the other owner's index while using its outside point, forbidden above. If the outside pairs coincide, reciprocity follows and the two second deletions must agree to retain a common point of $T$.

Prescribe different second deletions for each reciprocal pair. Each affected group has just one prescribed row since the common tip names the other owner uniquely and reciprocity determines its partner. Every row of such a group originally has two options. Unless two singleton lists already occurred in the same group, each group now has at most one singleton. Any $j$ lists in it have at least $2j-1$ incidences with omitted pairs, each pair appearing at most twice. Hall's theorem gives distinct omitted pairs. The choices across groups avoid one another by the prescriptions. Inserting them and $T$ in place of its owners increases the packing, impossible. Hence two singleton lists occurred, as needed.

This note follows Javi Lopez's argument with assistance from OpenAI Codex.
