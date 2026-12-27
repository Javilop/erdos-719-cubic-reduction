# The five stability estimates for rich rows

Javi Lopez · Erdős 719 · kkztr3 · 28 December 2026

This is a proof of the five numerical inputs in [§1 of the packing census](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/PACKING-CENSUS.md#L9-L27) for [Javi Lopez, *A cubic reduction for triple covers*, Theorem 2](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L83-L99). All line references use revision `6ce0783`. The [submitted article](https://github.com/Javilop/erdos-719-cubic-reduction/blob/ac93484e10f0b2ea8abd59028290e7602ffeb744/paper.pdf) is dated 18 December 2026.

Let $H$ be a finite family of distinct four-sets. A face is a triple. Two sets **touch** if they share a face, including when equal. Otherwise they **avoid** each other. Fix a **maximum** packing $R$ of pairwise avoiding members, called rows. The owners of a member are the rows it touches. Every member has an owner by maximality. A member outside $R$ with just one owner is private to that row. Assume each row has at least two private members. Write $q=|R|$ and $d=3q-\tau(H)$, where $\tau$ is the minimum number of faces covering $H$ by inclusion.

Write $V-a+h$ for replacing $a\in V$ by $h\notin V$. Buying a face covers all members containing it. We upper-bound cost by counting purchases, even if some coincide. Mark $a$ in $V$ if such a replacement is private. Write $b,s,t$ for the numbers of rows with one, two, three marks respectively and $D=d+b$. A four-mark row is **full**. We will define receivers among the two-mark rows, count them by $N$, and prove

1. $b+t\le d$.
2. At most $14d$ full rows have a support sharing a face with another full support.
3. $s-N\le4D$.
4. Any collection of receivers in which no two with the same tip share a pair has size at most $D$.
5. $N\le242D^2$.

**Route to the two receiver bounds.** Parts 3–5 use the top cover and the escape rule below. For the count of exceptional rows they also use part 1. Part 2 is independent of the receiver arguments.

## Local choices behind the savings

[§§3–4, lines 119–192](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L119-L192). Private members of a row touch pairwise, since two avoiding ones could replace it. A one-mark row is a **book** $B+u$ with a base triple $B$ and private pages $B+e$ for distinct tips $e$. With two or more marks the private replacements all add the same tip $h$. Two with different deletions must do so to touch, and any other can be compared with one of these. In this case the **top** consists of the five four-subsets of the support $V+h$, whether present in $H$ or not. A marked face is $V-a$ for a mark $a$.

Any two distinct prescribed triples on the support cover at least three top members. Each covers two, with at most one in common. One more triple covers the remaining one or two. For three marks the fifth member is absent. Each of its faces occurs in the row or a private member, so it could have no other owner and would give a fourth mark. Thus two faces suffice by pairing the four present members.

Consider $T\in H$ outside all tops and containing no book base. Its owners have the form $V_i=T-i+x_i$ with distinct $i\in T$ and distinct $x_i\notin T$ by packing. An **option** at $i$ is a private member avoiding $T$. If one could pick an option at every owner with all picked options pairwise avoiding, one could replace the owners by those options and $T$, gaining one row. Privacy ensures avoidance of all surviving rows.

Here is a direct proof of the selection fact needed below. Each option has the form

$$
 O_i=(T\setminus\{i,a\})\cup\{x_i,h\},\qquad h\notin T.
$$

Indeed it must retain $x_i$ and delete a second point $a$ of $T$. Encode it by the ordered list $(i,a,\lambda(h))$, where $\lambda(x_j)=j$ and all other $h$ get distinct labels outside $T$. Its unordered set of labels is its **key**. The three entries are distinct. If $h=x_j$ and $a=j$, the option touches $V_j$, contrary to privacy. At one owner different options have different keys, since the deletion is fixed for a book and the tip is fixed otherwise.

Two options at different owners can touch only if their lists differ by swapping the first entry with one other entry. Indeed, if they share just one outside point then they must omit the same pair of $T$. Neither can use the other's $x_j$ by privacy, so their tips agree. If they share both outside points, their tips are reciprocal, $h_i=x_j$ and $h_j=x_i$. Neither second deletion can be the other owner's index, so retaining a common point of $T$ requires equal second deletions. This proves the swap rule. In particular conflicts require equal keys, and three lists of one key cannot all conflict, by parity of permutations.

We use the finite Hall criterion. Lists admit distinct choices if every subfamily has union at least as large as its size. To see sufficiency, induct on the number of lists. If a nonempty proper subfamily attains equality, solve it first and remove its union from the remaining lists, which still meet the criterion by adjoining the tight subfamily in the count. Otherwise any first choice can be removed from all remaining lists, using the strict slack.

**Two options each suffice on any subset of owners.** Keep two per owner and try to choose distinct keys by Hall's theorem. For one or two owners the bound is immediate. Three owners cannot use just two keys between them, as both keys would have to be the same triple of owner indices. There are at most four owners. The only possible failure is four owners using three keys. Of the eight incidences some key has three, and none has more than three since the key contains its owner index. Choose two nonconflicting options at this key by the swap rule. Of the remaining two owners each has another key and at least one has two other keys. Choose distinct other keys for them.

At an owner with a top, its tip $h\notin T$ since $T$ is outside the top. Only the replacement deleting $x_i$ can fail to be an option. A singleton list thus requires two marks, one of them $x_i$. Its tip must be **fresh**, different from every $x_j$, since otherwise the failed replacement $T-i+h$ would touch $V_j$ for $h=x_j$. The corresponding marked face $V_i-x_i$ lies in $T$.

**Escape rule.** If there are no book owners, at least two owners with the same tip have singleton lists. Indeed, for each fresh tip separately, if at most one list is a singleton, any $j$ lists have at least $2j-1$ incidences with keys. A key here contains just two labels from $T$, so occurs at most twice. Hall gives distinct keys in the group. These keys cannot occur in another group or at a nonfresh tip. All remaining owners have at least two options each, so the preceding selection gives an impossible augmentation. Thus an uncovered $T$ requires two two-mark owners of one tip whose indicated marked faces have both been omitted.

## 1. Paying for books and three-mark rows

[§§5–6, lines 194–266](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L194-L266). Buy every book base. At $V=B+u$, a contact missing the base has form $T=V-b_0+e$ with $b_0\in B$, $e\notin V$. It can lose only the private page $B+e$ as an option. Call the contact dangerous at this book if just one option remains and it touches some option of another owner. Call $b_0$ a dangerous direction if this happens for some such $T$. Danger requires a book with exactly two tips, one of them the added point $e$. Call the other $f$.

Write $B=\{b_0,c,r\}$, interchanging $c,r$ if needed. An owner providing a conflicting option at this dangerous contact must omit $c$ or $r$ from $T$, since omitting $u$ or $e$ would give contact with $B+e$ or $V$. If it omits $c$, it contains $u,r,e$ and must share at least two points with $B+f$ for its option to touch that page. It cannot add $b_0$ since it avoids $V$. Hence the owner is $Y=\{u,r,e,f\}$. Its conflicting option must keep $r,f$ and add $b_0$ or $c$. Adding $c$ touches $V$ or $T$ according as it keeps $u$ or $e$. Adding $b_0$ requires dropping $u$ to avoid $V$. Thus the option is $\{r,e,f,b_0\}$.

The partner $Y$ is unique since it contains $u,e,f$, even if the lost page changes. Only $b_0,c$ can be dangerous directions. If both are, $Y$ has private members $\{r,e,f,b_0\}$ and $\{r,e,f,c\}$, so has to be a book (the tips differ) with base $\{r,e,f\}$ and tips including $b_0,c$. All dangerous contacts at $V$ lie among

$$
 \{u,r,i,j\},\qquad i\in\{b_0,c\},\quad j\in\{e,f\}.
$$

Call each book with two dangerous directions a source of its partner. Group the books as follows, counting a mutual pair once.

* If the partner has just those two tips, use the two books as a pair. Any source of $Y$ would contain $u,b_0,c$ and hence equal $V$. Likewise any source of $V$ equals $Y$. Any danger at $Y$ also has partner $V$ by the same uniqueness, so lies in the displayed list with the roles reversed. Buy $\{u,r,b_0\}$ and $\{u,r,c\}$ besides the two bases.
* A partner with at least three tips has no danger of its own. Group it with its $j$ sources. With one source use the same four faces. With $j\ge2$ buy its four row faces and the source bases for $4+j\le2(j+1)$ faces. Every danger at a source touches the partner. No book in this group can belong to a second one. A source pointing to $V$ would have to contain $u,e,f$ and so would be $Y$, which has at least three tips.
* Each ungrouped book needs at most one face besides its base, the row face missing its sole dangerous direction if present.

This costs at most $2b$ faces. Use two per three-mark row and three per other top, retaining both marked faces at each two-mark row. Any uncovered member outside the tops has at least two options at every top owner, since a singleton would force a purchased marked face. At each book owner it has at least two options or one that avoids all other owners' options, since every dangerous contact is covered. Take those isolated options first, then use the two-option selection. The resulting augmentation is impossible. The cost is at most $3q-b-t$, proving **$b+t\le d$**.

## 2. Nonisolated full supports

[§13, lines 524–532](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L524-L532). Join full rows whose supports share a face. Take a matching and in the preceding cover prescribe one common face at both ends of each matched edge. This saves one per edge by counting the union of purchases. Therefore the matching has at most $d$ edges. Outside a maximal matching the full supports are pairwise face-disjoint.

No other packed row contains a face of a full support, as every such face occurs in its row or a private member. Thus a common face must include the tip of each support, since otherwise it lies in that packed row. At a fixed endpoint there are at most $\binom{4}{2}=6$ such faces, each in at most one outside support. The endpoints and their outside neighbors account for at most **$2d+12d=14d$** nonisolated full rows.

## 3. Counting two-mark rows that are not receivers

[§§7–8, lines 269–344](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L269-L344). From now on allow all four row faces at each book and three faces per top. Relative to $3q+b$, every net saving in a valid cover is at most **$D=d+b$**.

Write a two-mark row as $V=K\cup A$ with mark pair $A$, complementary pair $K$ and tip $h$. Beyond $V$ and its private members the only possible extras in its top are $A\cup\{h,u\}$ with $u\in K$. If any occurs it must have another owner. The face $A+h$ is the only one through which this is possible, since every other face lies in $V$ or a private member. There is a unique such row $Z$ by packing. Draw **one** arrow $V\to Z$ requesting $A+h$, which covers either extra. Otherwise there is no outgoing arrow. A top target has a different tip since $h\in Z$. A **receiver** is a two-mark row of positive indegree.

We may select any two-mark row as a sender, even one without an outgoing arrow. In each selection below a sender receives at most one demand. It pays two faces provided its outgoing request, if any, is paid at its target. With no incoming demand it buys both marked faces. With one incoming demand it may buy that face of $V$ and $K+h$, covering $V$ and both private members. A nonsending top can include any two prescribed faces for three, or take all four row faces for four. Once all tops are covered, any escape requires two omitted marked faces as in the escape rule. Only requests from chosen senders need be paid at their targets.

Let $z$ count two-mark rows with no **outgoing** arrow, $w$ the distinct positive-indegree targets other than two-mark rows, and $i(Z)$ the indegree. Counting sources gives

$$
 s=z+w+N+e,\qquad e=\sum_Z\max(0,i(Z)-1).
$$

* Choose the $z$ rows and one source per target counted by $w$. The targets are books already paid for or tops able to include one demand for three, even at a three-mark target. No two-mark row needs to omit a marked face. Thus $z+w\le D$.
* The simple undirected graph of all arrows is 3-colorable. Each induced subgraph has at most as many edges as vertices by outdegree at most one. Repeatedly remove a vertex of degree at most two and color in reverse. Choose a color carrying at least $e/3$ of the displayed weight. For its vertices of indegree at least two take every incoming source as a sender. No such target is a sender, since the color is independent. Sources are distinct and retain both marked faces. Buy all four row faces at each target, costing at most one extra per target, and retain both marks elsewhere when applicable. The saving is at least $\sum (i(Z)-1)$ over these targets, giving $e/3\le D$.

The two savings are measured in separate covers. Adding the two inequalities gives **$s-N\le4D$**.

## 4. Bounding a collection of receivers and forming classes

[§§8–9, lines 339–377](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L339-L377). Fix one incoming arrow per receiver. These $N$ arrows have distinct sources and distinct targets. A row can have both roles. Activating any subset saves one per arrow if the omitted marks cause no escape. Indeed a sender receiving a demand uses the second two-face purchase above. A target that does not send can pay the demand within three, and other two-mark rows retain both marked faces.

Activate the arrows into any collection where no two receivers of one tip share a pair. Only these receivers may omit marked faces. Any two owners of a common member must share a pair, since their two faces in it intersect in two points. The escape rule therefore proves that **the collection has size at most $D$**.

Take one such collection maximal by inclusion. Assign each receiver to just one class $(h,C)$, using its tip $h$ and a pair $C$ it has in common with a selected receiver of tip $h$, allowing itself. Maximality supplies the assignment. There are at most $6D$ classes. In one class the remainders outside $C$ are pairwise disjoint by packing. A receiver is **regular** if $K=C$, in which case its remainder is its mark pair, called its **petal**.

Within one class activate the arrows into all its irregular receivers. Their sources have different tips from their targets, so none is a target here. At each target choose a mark belonging to $C$, possible since $C$ differs from its unmarked pair. Pay its demand and retain the face deleting the other mark within three. The only possible omitted marked face lacks a point of $C$. But a member with two owners in this class must contain $C$, their exact intersection, and the face from either owner must contain $C$ as well. Hence no escape occurs. There are at most $D$ irregular receivers per class.

## 5. The quadratic receiver count

If $D=0$, part 4 applied to a singleton rules out any receiver, and part 3 gives $s=0$. Assume $D\ge1$.

### Discarding at most $176D^2$ arrows

[§10, lines 380–414](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L380-L414). At most $6D^2+4D$ two-mark rows are not regular, counting irregular receivers and nonreceivers. Call a row exceptional if neither regular nor full. Adding $b+t\le d\le D$ gives at most $11D^2$ exceptional rows. Put in $\Gamma$ every class tip and every point of a class pair, and every point occurring in more than $6D$ exceptional rows. Counting incidences gives

$$
 |\Gamma|\le18D+44D^2/(6D)\le26D.
$$

A regular row is clean if its petal is disjoint from $\Gamma$. From the $N$ fixed arrows discard all with a nonregular endpoint, at most $2(6D^2+4D)\le20D^2$ by the two roles. Discard those remaining with an unclean source, at most $6D\cdot26D$ by disjoint petals in each class.

On every retained arrow the two rows have the form

$$
 V=K\cup A\longrightarrow Z=L\cup A,\qquad h=h_V\in L,\qquad g=h_Z\notin L.
$$

Indeed $Z$ contains the request $A+h$, and the clean $A$ misses the class pair $L$, so must be the target's entire petal. Both endpoints are clean, and $K,L$ are disjoint by packing. We allow $g\in K$.

### Each retained arrow has a low endpoint

[§11, lines 417–455](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L417-L455). In each class join clean rows $K\cup A,K\cup P$ when a member $K\cup\{x,p\}$ with $x\in A,p\in P$ has exactly these two owners. Low means having at most one distinct neighbor.

Suppose both ends of a retained arrow have neighbors, witnessed by

$$
 T=K\cup\{x,p\},\quad S=L\cup\{y,z\},\quad
 x,y\in A,\quad P=\{p,p'\},\quad Q=\{z,z'\}.
$$

The neighboring rows are $K\cup P,L\cup Q$. Their petals miss $A$ and $\Gamma$ but may intersect each other. Choose an actual extra $E=A\cup\{h,u\}$ with $u\in K$, which exists by the arrow. The four rows are distinct since $K,L$ are disjoint in $\Gamma$ and the petals lie outside it. If $p'\ne z'$, replace them by

$$
 T,\quad S,\quad E,\quad U=K\cup\{h,p'\},\quad W=L\cup\{g,z'\}.
$$

The last two are private to the neighboring rows by their mark pairs and class tips. The first three have exactly the stated owners, so all five avoid the remaining packing.

For the ten pairwise checks, $T,S$ meet only in petal points. Each meets its own new private member just in its class pair and the opposite one in at most one class point and one petal point. The private members share only $h$ and possibly $g$, since the spare points differ. The extra meets $T,S$ in $\{u,x\},\{h,y\}$ respectively and meets $U,W$ in subsets of $\{h,u\}$. This contradicts maximum size. Hence $p'=z'$ for every such choice. Fixing one crossing forces all opposite neighbors to contain the same spare point in their petals, so there is at most one opposite neighbor.

### At most $33D^2$ low rows

[§§12–13, lines 458–522](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/paper.tex#L458-L522). Fix a point $x_i$ of the clean petal at each low row $i$ with class pair $K_i$. Select low rows under these rules.

* All selected $x_i$ are distinct. Do not select both ends of a fixed arrow or two neighbors.
* Within one class, no two selected points occur together in an exceptional or regular row.
* Within one class $(h,K)$, no three selected points form a full row together with a point of $K$.

After $a\le D$ selections, the number unavailable, including those selected, is at most

$$
 (6D+2+1+18D+6D)a+2\binom{a}{2}
 \le 31D^2+2D\le33D^2.
$$

Indeed each $x_i$ occurs as chosen point in at most one row per class. Each selected row has at most two incident fixed arrows and at most one neighbor. Since $x_i\notin\Gamma$, it lies in at most $6D$ exceptional rows with at most three other points each, and in at most $6D$ regular rows with at most one other eligible point each, as class pairs lie in $\Gamma$. Each of these other points forbids at most one further index in the class of $i$. Finally a selected pair in one class and $r\in K$ specify a face $\{r,x_i,x_j\}$, hence at most one full row and one third index for each of the two choices of $r$.

If there were more than $33D^2$ low rows, choose $D+1$ and activate their fixed incoming arrows. No selected row sends, by the first restriction. At each selected row prescribe the demand and the marked face other than $K_i+x_i$, so only this last face may be omitted. All other two-mark rows retain both marks.

Before choosing faces at full rows, consider every member outside all tops that could escape. The escape rule requires two of those omitted faces with the same tip. The points $x_i,x_j$ are distinct and outside all class pairs. For the faces to share two points we need $K_i=K_j=K$. Thus both rows have the same class and the member is $K\cup\{x_i,x_j\}$.

Since the two rows are clean and were chosen nonadjacent, the definition of adjacency gives a third owner. It contains $\{r,x_i,x_j\}$ for some $r\in K$, as the other two faces already have owners. It is full by the second restriction. Assign one such face at one such owner for each possible escape. Each assigned face has one point in $\Gamma$ and two selected points outside. Three distinct assigned faces in a four-set would require exactly one point in $\Gamma$ and three selected points, with all three pairs assigned. Since each selected point identifies its index uniquely, these indices lie in one class and the common point belongs to its class pair. This violates the third restriction.

Thus each full row can include all its assigned faces within the budget of three. No other demand was placed on full rows by the fixed arrows. This gives a valid saving of $D+1$, impossible. Every retained arrow has a low endpoint and each low row is incident to at most two fixed arrows. Consequently

$$
 \boxed{N\le176D^2+2\cdot33D^2=242D^2.}
$$

## Consequence and scope

Since $D\le2d$, we have $s\le242D^2+4D\le968d^2+8d\le1000d^2$ for integral $d\ge0$. At most $s+t+b\le1000d^2+d$ rows are nonfull and at most $14d$ full rows are nonisolated. This is Theorem 2 and supplies the estimates for the [packing census](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/PACKING-CENSUS.md#L9-L27). The argument concerns a fixed maximum packing with all rows rich. The general decomposition problem lies outside the scope of these estimates.

This written proof follows Javi Lopez's argument with assistance from OpenAI Codex. The local argument proves the needed selection cases directly in place of the [earlier selection lemma](https://github.com/Javilop/erdos-719-single-replacements/blob/b705824bd5c0db395b4b46728a6eb608235197f3/formal/OneSelection.lean#L28-L34). [Crossing.lean](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/formal/Crossing.lean#L276-L300) checks the exchange implication under its geometric hypotheses. [Census.lean](https://github.com/Javilop/erdos-719-cubic-reduction/blob/6ce0783fe3c72fb2463dbaafa1133999aadbcd8a/formal/Census.lean#L14-L27) takes the structural inequalities as inputs.
