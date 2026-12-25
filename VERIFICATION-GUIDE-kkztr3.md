# Cubic reduction: checking Theorem 2 (stability of the rich rows) and the census behind Theorem 1

Repository `Javilop/erdos-719-cubic-reduction`. Reviewed commit `ac93484e10f0b2ea8abd59028290e7602ffeb744` (18 Dec, run 50368533782). Current head `99770081d22acba1dbfa6d3921baa69337f55591` (24 Dec, run 51672756595, green). Between the two:

- `a3ad80d` (22 Dec) adds `formal/Crossing.lean`: the five-for-four exchange of §11 and the low-endpoint claim, with `controls.py` and `verify.py`. CI run 51202041143 is green.
- `9977008` (24 Dec) adds `Points.tex` (Theorems A and B), `CHECKING.md`, `points.py` and a 30-module `formal/` tree. That tree holds the point reductions 6m → 3m (restricted) and 2m (unrestricted), plus `Census.lean`.

`paper.tex` and `checks/` are **unchanged** since `ac93484`. EPAD row [kkztr3](https://erdosproblemaday.com/submission/kkztr3). The page was fetched on 25 Dec at 12:10 UTC; it shows no update after the review.

**The 19 December review (UNVERIFIED).** It says "We reran the finite tests but did not check the proofs of the reduction". It lists as not checked:

> "The proofs of both theorems, which are written arguments only. There is no Lean."

The context paragraph notes that 10⁶ℓ³ is far beyond the ν ≤ 23 range (xc4676), so the result is a reduction only.

This guide checks both theorems at the head. Paper line numbers refer to `paper.tex` (identical at `ac93484` and `9977008`).

**Summary of what we found:**
- **Point bound of Theorem 1 (|⋃F| ≤ 6m, now 3m): proved in Lean, with no conditions.**
  - `PointAudit.three` and `PointAudit.two` state exactly the subfamily form of Theorem 1's point clause: 3m under the weak-row restriction, 2m without it.
  - We audited the statements clause by clause (§2) and rebuilt everything locally: 158 standard axiom reports, 12 interfaces, 34 altered conclusions rejected, and two fresh kernel replays.
  - The written §§17–18 are now superseded.
- **Theorem 2 (§§3–13): no false step.**
  - We read it line by line. The table in §3 has 27 steps.
  - Five places are terse (I1–I3, I4b, I5). CHECKING.md (24 Dec) already supplies a fill for each.
  - The §11 claim is the Lean theorem `lowEndpoint`.
  - The §4 choice lemma is the Lean theorem `simultaneous4` of single-replacements `b705824`. We matched its statement and rebuilt it locally.
- **Packing bound of Theorem 1 (§§14–17, m ≤ 855050ℓ³ ≤ 10⁶ℓ³): no false step.**
  - Every inequality the census feeds into the final sum is a hypothesis of the Lean predicate `Census`. All the arithmetic (`stability`, `cubic_count`, `conditional_cubic`) is machine-checked.
  - What stays written is the census itself: §§3–16 produce those inequalities.
- **Executable transcriptions, 0 failures:**
  - Theorem 2: 240,000 random trials (27,472 families with R maximum), every cover of §§6, 8, 9 and 13 built and checked.
  - Census of §§14–16: 100,000 trials, 42,492 isolated full supports, 143,388 deletions of §14, 2,864 obstructed supports.
  - Several rules have teeth (§6). Some mutations have none; we say which.
- **No real error found.**

**What is still outside Lean:** the structural census of §§3–16. It is exactly the hypothesis `written` of `conditional_cubic`, together with the inputs of Theorem 2.

## 1. The claims

**Setting (L59–70).**
- F is a finite family of four-sets, and τ is the least number of triples covering every member.
- M is a maximum packing of size m.
- A member outside M with a unique owner is private to that row. A row is weak if it has at most one private member, rich otherwise.

**Theorem 1 (L72–80).** Fix ℓ. Suppose τ > 3ν occurs in a family with a maximum packing having at most ℓ weak rows. Then it occurs, in the same class, as a subfamily with m ≤ 10⁶ℓ³ and |⋃F| ≤ 6m.

**Theorem 2 (L84–99).** Take H with a maximum packing R of q rich rows and no weak row, and put d = 3q − τ(H). Then:
- d ≥ 0;
- at most 1000d² + d rows are not full;
- at most 14d full rows have a support adjacent to another full support.

Here a row is full when the row and its private members are the five four-subsets of a five-point support.

**Supplement `Points.tex` (24 Dec).**
- Theorem A: the point clause improves to 3m under the restriction and to 2m without it.
- Theorem B: any family keeps the same packing and every covering budget on at most (r+1+t)m points.

## 2. What Lean covers (9977008), and our rebuild

| Lean theorem | File | Paper | Statement check |
|---|---|---|---|
| `three` | PointAudit.lean L69 | Thm 1, point clause (3m) | Hypotheses: four-sets, `Pack 3 F M` (maximum packing, pairwise sharing < 3 points), `weak 3 F M ≤ ℓ`, ¬`Budget 3 F (3m)`. Conclusion: H ⊆ F and N with `Pack 3 H N`, at most ℓ weak rows, ¬`Budget 3 H (3|N|)`, \|N\| ≤ \|M\| and \|⋃H\| ≤ 3\|N\|. **Exactly the subfamily form, with 3m in place of 6m.** |
| `two`, `unrestricted` | PointAudit.lean L102, L89 | Thm A, unrestricted | Same, without the weak-row clause; \|⋃H\| ≤ 2\|N\| (the general-r version has +3 to avoid truncated subtraction). |
| `six`, `truncate` | PointAudit.lean L31, L12 | Thm B, §§17–18 | The same M stays a maximum packing on ≤ (r+1+t)m points. min(t, private count) is preserved at every row, and `Budget k` is equivalent for every k. |
| `restricted`, `pair`, `best`, `basic` | PointAudit.lean | Points.tex §§3–8 | Intermediate forms (general r ≥ 3; `basic` is 3m+r−1 for r ≥ 1). |
| `lowEndpoint` (`fiveForFour`, `uniqueRight`) | Crossing.lean L293 | §11 Claim | The structure `Arrow` is the shape of §10: V = K∪A → Z = L∪A, h ∈ L, u ∈ K, g ∉ L∪A, clean petal points avoiding K, L, A and g. `Base` says that V and Z are packed and the extra E = A∪{h,u} has owners exactly {V, Z}. Conclusion: all left crossings use one neighbour, or all right crossings do. **Matches the claim.** |
| `stability` | Census.lean L14 | §§6, 8, 13, Thm 2 numbers | From D = d+b, b+t ≤ d, s ≤ N+4D, D = 0 → s = 0, N ≤ 242D² it derives s ≤ 1000d², s+t+b ≤ 1000d²+d and u ≤ 1015d². |
| `cubic_count` | Census.lean L31 | §17 sum | The written sum ⇒ m ≤ 855050ℓ³. |
| `Census`, `conditional_cubic` | Census.lean L57, L65 | Thm 1 | `Census m ℓ` bundles the written inputs: p ≤ ℓ, d < p, D = d+b, b+t ≤ d, s ≤ N+4D, D = 0 → s = 0, N ≤ 242D², 2c ≤ (p+b)², and the §17 sum. `conditional_cubic` assumes `written : ∀ H ⊆ F, ∀ N, Minimal 3 H N ℓ → Census N.card ℓ` and gives one subfamily with both \|N\| ≤ 855050ℓ³ and \|⋃H\| ≤ 3\|N\|. `Minimal` (minimum \|N\| among failing subfamilies with ≤ ℓ weak rows) is exactly the minimality used in §14. |

**Statement audit of the interfaces.**
- `Pack` = M ⊆ F, pairwise |∩| < r, maximum cardinality (`pack_iff`).
- `Budget k` = at most k triples covering by inclusion (`budget_iff`).
- `count` = number of private members (`count_eq`).
- `weak` = number of rows with count ≤ 1 (`weak_iff`).

These are the paper's definitions.

**Local rebuild (25 Dec).**
- Toolchain: Lean 4.36.0 (611c117) with Mathlib fc4f59e from a local cache. `SHA256SUMS` all OK. No downloads.
- Build: all 30 modules, with `-DwarningAsError=true`.
- `controls.py`: PASS. It found 30 exchanges (4 two-cycle), 8 collisions plus 4 augmentations, and 150 single-support changes.
- `verify.py`: 6 standard axiom reports on Crossing. The unmodified proof passed and 3 altered conclusions were rejected.
- `points.py`: 158 axiom reports, all `[propext, Classical.choice, Quot.sound]` (`cubic_count` only `[propext, Quot.sound]`). 12 interfaces passed and 34 altered conclusions were rejected.
- Kernel replay: `leanchecker --fresh` on Crossing and on PointAudit, both passed.
- Trust grep: no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`.

## 3. Theorem 2, Sections 3–13, step by step

| # | Lines | Step | Verdict |
|---|---|---|---|
| 1 | 119–125 | Private members of a row touch pairwise | Right (two avoiding ones replace the row) |
| 2 | 126–138 | One mark: book B+d₀ with ≥ 2 tips. Otherwise one common tip h_V, a top on J_V, and 2, 3 or 4 marks | Right. Checked by the transcription: the "different tips" gap occurred 133,704 times, **only** in non-maximum families. |
| 3 | 139–145 | Two triples of a support cover ≥ 3 of the five members; a third face finishes; any two prescribed triples cost three | Right (exhaustive, `j5.py` (a)) |
| 4 | 146–152 | Three marks: the fifth member is absent; two faces suffice, retaining any one marked face | Right |
| 5 | 154–168 | Owners V_i = T − a_i + x_i. Pairwise avoiding options would increase the packing. Choice lemma on any subset of owners; set aside isolated options; restrict lists | Right, given the choice lemma (§4 below). At most four owners, automatically (CHECKING.md). |
| 6 | 169–176 | T outside all tops: at a top row at most one private member fails, namely T − a_i + h with fresh h; one option ⇒ two marks, fresh tip | Right |
| 7 | 177–192 | Separation: options of different fresh tips never touch; same tip conflicts only by the same omitted pair. So an escape with no book owner has two two-mark owners of one tip with a loss | Right. The transcription tested it on 211,936 blocking contacts (`s4_block`). |
| 8 | 194–202 | Book contacts escaping the base lose ≤ 1 page; ≥ 3 tips leave two options | Right |
| 9 | 203–227 | Partner rule: Y = d₀gef, conflicting option gefb; at most two dangerous directions; with two, Y is a book and every dangerous contact lies in {d₀gij} | Right (each step re-derived; the transcription raises a gap if a partner has another shape: none in 27,472 maximum families) |
| 10 | 229–237 | (books) b+t ≤ d, by buying bases and ≤ 2b faces for dangerous contacts | Right |
| 11 | 238–246 | Short partner: the pair costs four with d₀gb, d₀gc | Right. **The purchase is needed**: without it, 462 failures (§6). |
| 12 | 247–256 | Long partner: 4+j ≤ 2(j+1); ungrouped books pay one row face | Right |
| 13 | 257–266 | Completion: two per three-mark row, three per other top; an uncovered member contradicts §4. Savings measured from three are ≤ D = d+b ≤ 2d | Right |
| 14 | 269–284 | Two-mark row V = K∪A: the extras are A∪{h,u}; their second owner Z is unique; the request is A+h; Z's tip ≠ h | Right. Checked as gaps in the transcription: 227,132 arrows, none flagged. |
| 15 | 285–293 | Prices: a sender pays 2 if its request is paid at the target; with one incoming request, request face + K+h; a nonsender pays 3 or 4 | Right |
| 16 | 294–305 | Exposure: only exposed two-mark rows lose to an escape; with books at four, an escape needs two exposed two-mark rows of one tip | Right (from step 7) |
| 17 | 306–316 | (receivers) s − N ≤ 4D: the first selection saves one per sender | Right. *Terse (I1):* "without an arrow" means no **outgoing** arrow (no extra), as §7 defines it. CHECKING.md now says so. A three-mark target whose request is unmarked costs three (saving 0 there), but its sender still saves one, so the count holds. |
| 18 | 317–338 | e ≤ 3D by a proper 3-colouring (each vertex sends ≤ 1 arrow ⇒ degenerate); senders ∩ targets = ∅ | Right. *Terse (I2):* s = #(no arrow) + #(non-two-mark targets) + N + e ≤ N + 4D. CHECKING.md spells this out. |
| 19 | 339–345 | Fixed selection: N arrows with distinct sources and targets | Right |
| 20 | 346–362 | Maximal same-tip pair-free collection ≤ D; ≤ 6D classes (h, C); rows of a class are C ∪ A′_i | Right. *Terse (I3):* each receiver gets one key; the irregular bound holds for any assignment (CHECKING.md). |
| 21 | 363–377 | Regular: C = K_V. ≤ D irregular per class, hence ≤ 6D² + 4D non-regular two-mark rows; D = 0 ⇒ s = 0 | Right |
| 22 | 380–402 | Exceptional ≤ 11D²; \|Γ\| ≤ 18D + 44D²/(6D) ≤ 26D; retained ≥ N − 176D² | Right (20D² + 156D²) |
| 23 | 403–414 | The two ends V = K∪A → Z = L∪A, h ∈ L, g ∉ L, both endpoints clean | Right. This is the structure `Arrow` in Lean. |
| 24 | 417–455 | Claim: every retained arrow has a low endpoint (five-for-four exchange) | Right; = Lean `lowEndpoint`. *Fill (I4b):* the new pages are private to the neighbours because these are regular in (h,K) and (g,L) (CHECKING.md). |
| 25 | 458–491 | Restrictions 1–3; ≤ (30D+3)a + 2·C(a,2) ≤ 33D² unavailable | Right. The per-index count 6D + 3 + 18D + 6D = 30D + 3 matches. |
| 26 | 494–523 | Simultaneous saving: an escape is K ∪ {x_i, x_j}; its third owner is full (restriction 2); at most two faces per full row (restriction 3); N ≤ 242D², s ≤ 250D² ≤ 1000d² | Right. The transcription met 6,224 demands at full third owners, never three distinct faces on one row. |
| 27 | 524–532 | Matching of adjacent full supports ≤ d; ≤ 14d nonisolated | Right. *Terse (I5):* a common triple contains both tips (§14 fact), so six candidate triples per endpoint (CHECKING.md). `j5.py` (f) checks this on all 540 cases. |

**Two notes, neither of them an error.**
- In §15 the bound 16b could be 12b: a book's base triple cannot lie in J.
- In §11 the case p′ = z′ is a genuine obstruction only when g ∈ K. The proof uses only the weaker statement, and `formal/README.md` says the same.

## 4. The dependency: the choice lemma of [one]

§4 cites "[one, Lemma 3]": on any subset of the owners, select pairwise avoiding options if each has ≥ 2, with at most one exception having 1.

**This is the Lean theorem `simultaneous4`** (`formal/OneSelection.lean`, `Javilop/erdos-719-single-replacements` at `b705824`, the commit CHECKING.md links). Its statement has these parts:
- *Hypotheses:* `MaximalSize F M` and `Uniform 4 F`; T ∈ F ∖ M; S ⊆ contacts M T with \|S\| ≤ 4.
- *Options:* every U ∈ S has `Single`, meaning an option (a private member avoiding T); at most one U lacks `Two`.
- *Conclusion:* pairwise non-touching options at all of S.

`Touch` is \|A∖B\| ≤ 1 ∧ \|B∖A\| ≤ 1, which for four-sets means sharing a triple. `Private` is: in F, not in M, touching U and no other row. The \|S\| ≤ 4 bound is automatic, because the owners use distinct triples of T.

`OneMixed.mixed4` is Lemma 3 of m5gbkn (PARTIAL on EPAD; its Lean statement was audited by EPAD from CI). kkztr3 uses the `simultaneous4` form.

**Local rebuild:** the 49-module import closure of OneSelection and OneMixed built with Lean 4.33.1 and Mathlib 0df444a from a local cache in about 61 s. Both theorems have standard axioms, and `leanchecker --fresh OneMixed` returned 0.

## 5. Theorem 1, Sections 14–17 (the census), step by step

| # | Lines | Step | Verdict |
|---|---|---|---|
| 1 | 535–549 | Minimum violating subfamily under the restriction; H = members avoiding W; R maximum in H with unchanged private lists; 0 ≤ d ≤ p − 1 | Right. `census.py` L0 checked this on 26,925 families. |
| 2 | 550–557 | No other packed row meets a full support J in three points | Right (each triple of J lies in a top member, which is the row or private) |
| 3 | 558–568 | Isolated J, V′ = J − v. With ≤ 2 contact triples in V′, three faces cover everything touching V′. Delete; the packing M − V stays maximum (size m − 1); if every other rich row keeps two original private members, minimality gives a contradiction | Right. `census.py` L1: on 143,388 unobstructed deletions the three faces covered, ν = m − 1 and no new weak row appeared. |
| 4 | 570–575 | Supports sharing a triple with a two- or three-mark support use its tip: ≤ 6(s+t) | Right (`j5.py` (e)) |
| 5 | 575–576 | Triple of a private member of a book with ≤ 4 tips: ≤ 16b | Right (12b would do) |
| 6 | 577–584 | On the rest, only books with ≥ 5 tips lose pages, ≤ 2 each; so every V′ holds ≥ 3 contact triples | Right. `census.py` L2: 26,411 supports. |
| 7 | 586–590 | First kind: a contact from a member touching a source contains the source pair | Right |
| 8 | 590–594 | Second kind: T ∈ H outside the tops, avoiding books, has two two-mark same-tip owners with losses (§4), and T ⊂ their union | Right. It uses only maximality and §4 (`census.py` L3). |
| 9 | 594–597 | A source pair plus a second-kind contact: ≤ 24(p+b)s (pair, plus a point of a two-mark row) | Right |
| 10 | 597–604 | Only first kind ⇒ two source pairs meeting in one point (else delete an endpoint); ≤ a(4−a)² ≤ 9 per pair of sources | Right. Exhaustive check `j5.py` (b): of 1,024 pair-sets, 693 are obstructed, all with two pairs meeting in one point; (d) gives a(4−a)² = {0, 9, 8}. *Terse (I7):* the outer points lie in the two differences (CHECKING.md). |
| 11 | 607–613 | Two owners U, V: T = (U∩V) + one point from each difference; ≤ 4 members, ≤ 4 supports each | Right (`census.py` L4) |
| 12 | 614–622 | Nonreceiver pairs ≤ 4Ds; class pair C ⊄ U: ≤ 3 per (U, class); total ≤ 16(4D+18D)s | Right (`j5.py` (e): ≤ 3 class rows per U) |
| 13 | 623–630 | Both class pairs equal C; contact triple {r,x,y}; y in the core ⇒ ≤ 4s·12D | Right (`census.py` L4 checks the shape {r,x,y}) |
| 14 | 631–637 | One core point: ≤ i·C(5−i,2) ≤ 6 triples, 12 incidences < 15 | Right (`j5.py` (c)) |
| 15 | 640–649 | Sum ≤ 855050p³ ≤ 10⁶ℓ³ | Right; = Lean `cubic_count` |
| 16 | 650–702 | Exterior points, ≤ 6m | Right. *Fill (I8):* the free tips of a reached book are all matched (CHECKING.md). **Superseded** by Lean `three` (3m). |

**Classification test** (`census.py`, the CNT check). For every obstructed isolated support, the program verifies that it lies in one of the counted categories:
- (i) shares a triple with a two- or three-mark support;
- (ii) contains a triple of a private member of a ≤ 4-tip book;
- (iii) has a source pair plus a second-kind contact;
- (iv) has two source pairs meeting in one point;
- (v) has a second-kind contact from a pair with a nonreceiver or with a class pair not inside the other owner;
- (vi) has a contact {r,x,y} with x or y in the core.

All 2,864 obstructed supports were classified (100,000 trials).

## 6. Independent checks run on 25 December 2026

Our own scripts (`j5.py`, `stab.py`, `lib.py`, `census.py`) are not part of this repository. Python runs with `-I`.

**6.1 The repository's own checks (9977008).** `checks/verify.py` (read before running): PASS, and it matched `counts.txt` twice. Among the figures:
- 45,176;
- 39,051 groups;
- exchanges [192, 640, 128] with 192 clashes;
- pivots [5, 5, 30, 50, 25, 5];
- 9,216 tip graphs, of which 1,530 changed;
- 10,002 spot checks and 10 negatives.

**6.2 Finite facts (`j5.py`), exhaustive.** All six parts (a)–(f) pass:
- (a) two triples cover ≥ 3 of the five members of a top;
- (b) obstructed ⇒ two source pairs meeting in one point;
- (c) ≤ 6 one-core triples;
- (d) a(4−a)² ≤ 9;
- (e) ≤ 3 class rows per U;
- (f) a common triple of two full supports contains both tips.

**6.3 Theorem 2 by transcription (`stab.py`, with `lib.py`).**
- *Generator:* random families with planted class blocks (petals, both-way arrows, crossings, full and other third owners, rows for restriction 3), book–partner plants and random rows.
- *Exactness:* ν is computed exactly by MILP, and τ likewise.
- *Covers built:* §6 (with the matching variant of §13), §8 (first selection and colour class), §9 (collection and irregular rows) and §13 (Γ, clean rows, §11 graph, greedy selection under restrictions 1–3, demands at full rows).
- *Checks:* each cover must cover H and meet its saving. Every structural claim used (§§3, 4, 5, 7, 10, 11, 13) is checked when R is maximum.

Seeds 101–104, 60,000 trials each:
- 218,869 instances, 27,472 with R maximum;
- every cover was built on each maximum family: C6, C8a and C9a on all 27,472; C8b on 19,246; C9b on 3,391; C13 on 16,545;
- 45,158 selections of size ≥ 2 and 6,224 full-row demands;
- **0 failures with R maximum.**

**6.4 Census by transcription (`census.py`).** Seed 301, 100,000 trials: 26,925 instances, 42,492 isolated full supports, 143,388 deletions (L1), 2,864 obstructed supports. **0 failures.**

**6.5 Teeth: mutations that should fail.**

| Mutation | Run | Failures with R maximum |
|---|---|---|
| §6: drop d₀gb, d₀gc for short partners | seed 7, 6,000 | **462** |
| §12: drop restriction 2 | seed 8, 6,000 / seed 202, 20,000 | **9 / 13** (third owner not full) |
| §11–12: allow neighbours | seed 8, 6,000 | **10** (escape with two owners) |
| §12: drop restriction 3 | seed 8 / seed 201, 60,000 | 0. Three demands at one full row occur 72 times, but only in non-maximum families. **No teeth.** |
| §9: expose the other marked face | seed 7, 6,000 | 0. **No teeth.** |
| census: drop category (iii) / (iv) | seed 401, 20,000 | **18 / 53** |
| census: drop (i), (ii) or (v) | seed 401, 20,000 | 0. These are never the only category in our families. **No teeth.** |

Category (vi) never occurred.

## 7. Conclusion for the reviewer

**The two items left open on 19 December:**
- **Reducing the size of a counterexample (Theorem 1).**
  - The point clause is now a Lean theorem with no conditions (`three`: 3m; `two`: 2m unrestricted), and its statement matches.
  - The packing clause is a written census whose numerical consequences are in Lean (`conditional_cubic`). We found no false step in §§14–17. The census also passes an executable classification test.
- **Stability of the rich rows (Theorem 2).** No false step in §§3–13. The §11 claim and the §4 choice lemma are Lean theorems, and the arithmetic is `stability`. The transcription found 0 failures in 27,472 maximum families.

**What needs attention:**
- **No real error found.**
- Seven terse places (I1–I3, I4b, I5 in Theorem 2; I7, I8 in the census). CHECKING.md (24 Dec) already supplies a one-sentence fill for each.
- Two harmless overcounts (16b → 12b; the 6m point bound, now 3m).

**Honest limits:**
- The census (§§3–16) remains a written argument.
- The result is a reduction: 10⁶ℓ³ is far beyond ν ≤ 23. The natural next step to VERIFIED is to formalise `written` one section at a time, starting with §§14–16. They use only maximality, §4 and the classes. Estimated effort: 25–40 h.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
