# Digraphs of DAG-width 3 have Kelly-width 3; at DAG-width 4 equality fails

Cyrus White (whiteshade15) · 31 December 2026

**Question.** Lee and Park ([arXiv:2612.21226](https://arxiv.org/abs/2612.21226), December 2026) construct digraphs of
DAG-width 5 and arbitrarily large Kelly-width. For k ∈ {1,2}, a nonempty digraph has DAG-width k if and only if it has
Kelly-width k. They ask: *for which k ∈ {3,4} is Kelly-width unbounded on the class of digraphs of DAG-width exactly k?*

**What is settled here, and what is not.**

* **k = 3: not unbounded.** Theorem 1: every digraph of DAG-width at most 3 has Kelly-width at most 3. So DAG-width
  exactly 3 forces Kelly-width exactly 3. [P]
* **k = 4: still open.** Theorem 2: equality fails there. An explicit strongly connected digraph on 12 vertices has DAG-width 4 and Kelly-width 5. [P]
  We do not know whether Kelly-width is bounded on the class of digraphs of DAG-width 4.

The converse of Theorem 1 is false: some digraphs on 5 vertices have Kelly-width 3 and DAG-width 4 (see `check.sh`). [P, computation] This direction is not new: Hunter and Kreutzer
(*Digraph Measures: Kelly Decompositions, Games, and Orderings*, full version, Corollary 6.9) already give digraphs of DAG-width 4k and Kelly-width 3k for every k ≥ 1. [S: statement read through an automated extraction of the PDF]

Tags: [P] proved here (proof or exact computation); [C] cited from a source we read; [S] cited through another paper.

## 1. Conventions

All digraphs are finite, without loops. For a digraph G and X ⊆ V(G), N(X) is the set of out-neighbours of X outside X.
For w ∈ X, X[w] is the set of vertices reachable from w inside G[X]; so N(X[w]) ⊆ N(X). A set Y ⊆ X is *closed in X* if
no edge goes from Y to X∖Y. A union of sets closed in X is closed in X, and Y[w] = X[w] for w ∈ Y closed in X.

**Winning sets.** By induction on |X|: X is *k-winning* if for every w ∈ X we have |N(X[w])| ≤ k−1 and there is a
c ∈ X[w] such that X[w]∖{c} is k-winning. Such a c is called *valid* for X[w]. The empty set is k-winning. Clearly a set
closed in a k-winning set is k-winning.

**Fact 1.** DAG-width(G) ≤ k if and only if V(G) is k-winning.

*Proof.* DAG-width(G) is the minimum number of cops that have a robber-monotone winning strategy on G [S: Berwanger, Dawar, Hunter, Kreutzer, Obdržálek, Lemma 15 and Theorem 16, as stated in arXiv:2612.21226,
Section 2, which we read].

*Converse direction.* Let V(G) be k-winning. Start with no cops. Suppose the cops are on X, the robber is at v, and his region R = Reach(v) in G−X has |N(R)| ≤ k−1 and a valid cop c; at the start X = ∅, R = V(G)[v] and N(R) = ∅. The cops move to Y = N(R) ∪ {c},
which has at most k vertices. As N(R) ⊆ X and c ∉ X, we have X∩Y = N(R), so the robber stays in R during the move. If he goes to w, his new region is (R∖c)[w], a proper subset of R. As R∖c is k-winning, this region again has at most k−1 out-neighbours and a valid cop.
So the regions shrink strictly at every move: the strategy is robber-monotone, and it wins.

*Forward direction.* Let DAG-width(G) ≤ k and take a robber-monotone winning strategy for k cops. Consider a position (X,v) of a play following it (every vertex of the robber's region is itself a possible position of the robber), with region R = Reach(v) in G−X, and the next cop set Y. We have N(R) ⊆ X. If some
u ∈ N(R) were not in Y, the robber could move to u, and u would be reachable from u in G−Y but not from v in G−X, against
monotonicity. So N(R) ⊆ Y. If Y ∩ R = ∅, the robber may stay at v and its region is again R; as the strategy wins, this cannot go on
for ever, so at some point Y ∩ R ≠ ∅, and |N(R) ∪ (Y∩R)| ≤ k. Place the vertices of Y∩R one at a time: each region R' met
on the way that still contains an unplaced vertex y of Y∩R has N(R') ⊆ N(R) ∪ (placed vertices), so |N(R')| ≤ k−1, and y is
used as the next c for R'. A region containing no unplaced vertex of Y is exactly the region of the robber at the position (Y,·). By
induction along the (finite) tree of plays, all regions are k-winning. For the first cop set Y, chosen before the robber appears,
the same argument applies with X = ∅, R = V(G)[v] and N(R) = ∅, for every v. ∎

**Kelly-width.** Kelly-width(G) is the strong (∞,→)-colouring number [S: Hunter–Kreutzer and Meister–Telle–Vatshelle, as stated in
arXiv:2612.21226, which we read]. In elimination form: eliminate the vertices one by one. A vertex is *dead* once eliminated, *live* before. For a dead set D
and a set Q of vertices, let **vis_D(Q)** be the set of live vertices reachable from Q by a path all of whose vertices except the last are dead
(a live q ∈ Q belongs to vis_D(Q), by the path of length 0). The *cost* of v, eliminated when D is dead, is 1 + |vis_{D∪v}(v)|. Kelly-width is
the minimum over all orders of the maximum cost.

**Rooted sets.** H ⊆ V(G) is *rooted* if N(H[w]) ≠ ∅ for every w ∈ H. Every subset X of a rooted set is rooted: if N(X[w]) = ∅ then
X[w] = H[w] and N(H[w]) = ∅.

When we order a set H, the vertices outside H are considered live. The *times* of an order of H are its prefixes D (the dead sets), from ∅ to H. If H is rooted, vis_D(Q) ≠ ∅ for
every nonempty Q ⊆ H ∪ N(H), because a dead q can reach N(H), which is live.

## 2. Theorem 1

> **Theorem 1.** If DAG-width(G) ≤ 3 then Kelly-width(G) ≤ 3.

From now on *winning* means 3-winning. Let H be a set of vertices. A *pair* of H is (Z,a) with a ∈ H, Z ⊆ H nonempty and winning, N(Z) = {a}.
A *good time* for (Z,a) in an order of H is a time D with |vis_D(Z ∪ {a})| ≤ 1.

> **Proposition.** Let H be rooted and winning. Then H has an order σ such that
> (A) |vis_{D∪v}(v)| ≤ 2 for every v ∈ H eliminated at time D, and (B) every pair of H has a good time in σ.

**The Proposition implies Theorem 1.** Kelly-width of G is the maximum over its strong components (eliminate the components one after the other, those
without outgoing edges first; dead lower components lead to no live vertex), and DAG-width does not increase when passing to an induced subdigraph
(intersect the bags of a DAG-decomposition with the subset). So let G be strongly connected with at least 2 vertices. V(G) is
winning by Fact 1; let c be valid for V(G) = V(G)[w], and H = V(G)∖{c}. H is winning, and rooted because every vertex reaches c. Take σ from the
Proposition and eliminate c last. Costs are at most 3 (and 1 for c). ∎

### Proof of the Proposition

Induction on |H|; H = ∅ is trivial. Let S be a strong component of G[H] that receives no edge from H∖S, and T = H∖S. T is closed in H, so it is
winning and rooted. Let σ_T be an order of T given by induction. No vertex of T has an edge to S, so inserting the vertices of S into σ_T, anywhere,
changes no vis_D(Q) with Q ⊆ T ∪ N(H).

**Pairs (Z,a) with a ∈ T and Z ∩ S ≠ ∅.** Then S ⊆ Z, since S is strongly connected and avoids a. Call these *covering pairs*. Z ∩ T is closed in Z,
winning, with N(Z∩T) ⊆ {a}. So Z∩T is empty or (Z∩T,a) is a pair of T. In both cases the set of times D of σ_T with
|vis_D((Z∩T) ∪ {a})| ≤ 1 is not empty (if Z∩T = ∅, take D = ∅). Let D(Z,a) be the last of these times.

*Case 1: there is a covering pair.* Choose (Z\*,a\*) with D(Z\*,a\*) earliest, and put D\* = D(Z\*,a\*). Fix w ∈ S and start with X₀ = Z\*[w].

*Case 2: there is none.* Put D\* = T (the end of σ_T), fix w ∈ S and start with X₀ = H[w].

**Descending to a cop in S.** X₀ is winning and contains S. If X_i ⊇ S with X_i = X_i[w] has a valid c ∈ S, stop. Otherwise take a valid c ∉ S and put
X_{i+1} = (X_i∖c)[w]; it contains S, is closed in X_i∖c, hence winning. The sets shrink, so we stop with a set X = X[w] ⊇ S, winning, and a valid
**e ∈ S**. |N(X)| ≤ 2 and N(X) ∩ S = ∅. In Case 1, N(X) ⊆ Z\* ∪ {a\*}, so N(X) ⊆ T.

For u ∈ S∖e put Y_u = (X∖e)[u]. X∖e is winning, so |N(Y_u)| ≤ 2. Since S is strongly connected, u reaches e inside S, so e ∈ N(Y_u). So N(Y_u) is {e} or {e,g}
with g ∈ N(X). Let

* M = union of the Y_u with N(Y_u) = {e};
* for g ∈ N(X): P_g = union of the Y_u with N(Y_u) = {e,g}, and E_g = (P_g ∩ S)∖M.

These sets are closed in X∖e, hence winning, and rooted. Facts:

1. M ⊆ S. A vertex x ∈ M∩T would have N(Y) ⊆ {e} for Y = (X∖e)[x]; x cannot reach e (no edge from T to S), so N(Y) = ∅, against rootedness.
   Every vertex x of M has N((X∖e)[x]) = {e}, by rootedness.
2. For u ∈ E_g, N(Y_u) = {e,g}: it is contained in {e,g}, contains e, and is not {e} because u ∉ M. Hence S∖e is the disjoint union of M and the (at most two) sets E_g.
   P_g contains no vertex of E_{g'} for g' ≠ g.
3. P_g∩T is closed in X∖e, winning, and N(P_g∩T) ⊆ {g} as T does not reach e. So it is empty or has N = {g}.

M and P_g do not contain e, so they are smaller than H. By induction let μ be an order of M and π_g an order of P_g satisfying (A) and (B).

**The order σ.** Insert S into σ_T as follows.

* In Case 1, insert at time D\*, consecutively: M in the order μ, then the sets E_g, each in the order induced by π_g, then e.
* In Case 2, insert M in the order μ at the very beginning. Insert E_g, in the order induced by π_g, at a time D_g of σ_T with |vis_{D_g}((P_g∩T) ∪ {g})| ≤ 1; if g ∈ T, there is one by
  (B) for σ_T (or D_g = ∅ if P_g∩T = ∅); if g ∈ N(H), take D_g = T, where everything in T is dead and vis = {g}. Finally insert e at the end, after everything else.

**Claim 0.** When E_g is being eliminated, e is live, M is dead, and vis((P_g∩T) ∪ {g}) = {ℓ} for a single live vertex ℓ. In Case 2 this is the choice of D_g. In Case 1, g ∈ Z\* ∪ {a\*} and g ∈ T, and P_g ⊆ Z\*;
so (P_g∩T) ∪ {g} ⊆ (Z\*∩T) ∪ {a\*}, whose vis at D\* has at most one element. It is nonempty by rootedness.

**Claim 1 (comparison).** Let Q ⊆ E_g. Let D' be the dead set at some moment of the elimination of E_g in σ, and let D be any prefix of π_g with D ∩ E_g = D' ∩ E_g.
Then |vis_{D'}(Q)| ≤ |vis_D(Q)|, where the second term is computed in P_g with e and g live.

*Proof.* A path starting in Q and staying in dead vertices uses only edges inside X∖e, or ends at e, or leaves P_g through g. By Facts 1 and 3, from M it can only continue in M or to e; from (P_g∩T)∪{g} it never comes back to S. So
vis_{D'}(Q) ⊆ (live vertices of E_g) ∪ {e} ∪ {ℓ}. We compare three disjoint classes.
(i) y ∈ E_g live: the path to y stays in dead vertices of E_g before y, so y ∈ vis_D(Q).
(ii) If e ∈ vis_{D'}(Q): follow the path to e in the order π_g. It runs through E_g∩D', then possibly through M, then to e. Either it does not meet a vertex of M that is live at D, and e ∈ vis_D(Q), or the first such vertex is in vis_D(Q). So vis_D(Q) meets
M ∪ {e}. (iii) If ℓ ∈ vis_{D'}(Q): the path enters (P_g∩T) ∪ {g} at a vertex x after running in E_g∩D'. If x is live at D, it is in vis_D(Q). If not, x ∈ P_g∩T is dead, and since N((P_g∩T)[x]) = {g}, following a path from x to g inside P_g∩T
gives a vertex of vis_D(Q) in (P_g∩T) ∪ {g}. The classes E_g, (M∩P_g) ∪ {e} and (P_g∩T) ∪ {g} are disjoint, so |vis_{D'}(Q)| ≤ |vis_D(Q)|. ∎

**(A) holds for σ.** For v ∈ T nothing changed. For v ∈ M: M is closed in X∖e with N(M) = {e} and e is live, so the vis sets are those of μ. For v ∈ E_g: Claim 1 with Q = {v}, just after v is eliminated, and with the prefix of π_g that ends at v.
For v = e: S is dead. In Case 1, S ⊆ Z\* and N(Z\*) = {a\*}, so every path from e leaves S into (Z\*∩T) ∪ {a\*}, whose vis at D\* has at most one element. In Case 2, all of H is dead and
vis(e) = N(H[e]) has at most 2 elements since H is winning.

**(B) holds for σ.** Let (Z,a) be a pair of H.

* *a ∈ T, Z ∩ S = ∅.* A good time of σ_T remains good.
* *a ∈ T, S ⊆ Z.* We are in Case 1, and D(Z,a) is not earlier than D\*. At the time of σ where D(Z,a) and all of S are dead, every path from S leaves S into (Z∩T) ∪ {a}, so vis(Z∪{a}) = vis((Z∩T)∪{a}) has at most one element.
* *a ∈ S.* Then Z ⊆ S: Z∩T would be closed in Z with N(Z∩T) ⊆ {a}, but T does not reach S, so N(Z∩T) = ∅ and Z∩T = ∅ by rootedness. Write v = a.
  * *v = e.* Just before e is eliminated, Z ⊆ S∖e is dead, and N(Z) = {e}, so vis(Z∪{e}) = {e}.
  * *v ≠ e and e ∉ Z.* For x ∈ Z, x reaches v inside Z (rootedness and N(Z) = {v}) and leaves Z only at v, so N(Y_x) = N(Y_v). If v ∈ M then Z ⊆ M, (Z,v) is a pair of M, and a good time of μ is good. If v ∈ E_g then Z ⊆ E_g, (Z,v) is
    a pair of P_g; it has a good time D in π_g, and Claim 1 with Q = Z∪{v} shows that the corresponding moment of σ is good.
  * *v ≠ e and e ∈ Z.* **Claim 2: |N(X)| = 1.** Suppose N(X) contains two vertices. |N(Y_v)| ≤ 2 and e ∈ N(Y_v), so some b ∈ N(X) is not in N(Y_v). As X = X[w] ⊇ S, there is a path R from v to b with all vertices but b in X. Consider
    the last vertex of R in {v,e}. If it is v, then R gives a path from v to b avoiding e, so b ∈ N(Y_v), a contradiction. If it is e ∈ Z, then R leads from e to b ∉ Z (b ∉ S ⊇ Z) avoiding v, but Z can only be left through v, a contradiction. And N(X) ≠ ∅ by rootedness.

    So N(X) = {g}. In Case 1, after S is eliminated at D\*, vis(Z∪{v}) ⊆ vis((Z\*∩T) ∪ {a\*}) has at most one element. In Case 2, g ∉ T, since otherwise (X,g) would be a covering pair. So g ∈ N(H); at the end all of H is
    dead, Z∪{v} ⊆ X, and vis(Z∪{v}) ⊆ N(X) = {g}. ∎

**Corollary.** A digraph of DAG-width exactly 3 has Kelly-width exactly 3: Kelly-width ≤ 2 would give DAG-width ≤ 2 by the equivalence for k ∈ {1,2} [S: Gruber–Holzer, Lemma 10, items 2 and 3, cited as GH2014 in arXiv:2612.21226].

**Where 3 is used.** With 4 cops the pieces are guarded by e and *two* more vertices, and two such demands can contradict each other. Theorem 2 comes from such a contradiction.

## 3. Theorem 2

Indices are modulo 3. Let W have the 12 vertices s_i, a_i, u_i, v_i (i = 0,1,2) and the edges

* s_i → every other vertex;
* a_i → s_{i+1}, a_{i+1};
* u_i → s_i, a_i, a_{i−1}, v_i and v_i → s_i, a_i, a_{i−1}, u_i.

> **Theorem 2.** W is strongly connected, DAG-width(W) = 4 and Kelly-width(W) = 5.

*Strong connectivity.* s_0 → every other vertex; u_i, v_i → a_i; a_0 → a_1 → a_2 → s_0; s_1, s_2 → s_0.

*DAG-width ≤ 4.* We show that V(W) is 4-winning (converse part of Fact 1). First take s_0, s_1, s_2 as cops, one after the other. The cycle a_0 → a_1 → a_2 → a_0 reaches every s_j, each u_i and v_i has an edge to it, and each s_j not yet taken reaches everything. So V(W), V(W)∖{s_0} and V(W)∖{s_0,s_1}
are each a single region, with N = ∅, {s_0} and {s_0,s_1}, and the next s_j lies in it. After that, every region is a set X[w] with X = V(W)∖{s_0,s_1,s_2} and N(X[w]) ⊆ {s_0,s_1,s_2}.
Choose the next cop as follows.

* w = a_j: X[w] = {a_0,a_1,a_2}. Take a_0 (or any other a_i, by the automorphism that adds 1 to all indices). The region of a_1 is {a_1,a_2} with N = {s_2,s_0,a_0}; the region of a_2 is {a_2} with N = {s_0,a_0}. In the first, take a_1 next; what is left is {a_2}, again with N = {s_0,a_0}.
* w ∈ {u_i,v_i}: X[w] = {u_i,v_i,a_0,a_1,a_2}. Take a_i. The region of u_i or v_i is {u_i,v_i,a_{i−1}} with N = {s_i,a_i}, because a_{i−1} → s_i, a_i. The robber can also be at a_{i+1}, with region {a_{i+1},a_{i−1}} and N = {s_{i+2},s_i,a_i}, or at a_{i−1}, with region {a_{i−1}} and N = {s_i,a_i};
  these two are handled as above. In {u_i,v_i,a_{i−1}} take u_i, then v_i: the regions are {v_i,a_{i−1}} with N = {s_i,a_i,u_i} and {a_{i−1}} with N = {s_i,a_i}.

All regions have |N| ≤ 3, as required.

*Kelly-width ≥ 5.* Suppose an order has all costs ≤ 4, so each vertex sees at most 3 live vertices when eliminated. Let x be the first eliminated vertex of S_i = {u_i,v_i}. All three s_j are then live: otherwise look at the first s_j eliminated, before x; it sees
all live vertices, among them the two other s's, u_i and v_i, which is 4. So x sees s_i and the other vertex of S_i, hence at most one more. If a_i is dead, x sees through it s_{i+1}, and also a_{i+1} or (if a_{i+1} is dead) s_{i+2}: two more, impossible.
So a_i is live and is the one more, so a_{i−1} is dead. Writing t for elimination times, t(a_{i−1}) < t(x) < t(a_i) for i = 0,1,2, so t(a_2) < t(a_0) < t(a_1) < t(a_2), a contradiction.

*Kelly-width ≤ 5.* Eliminate the six vertices u_i, v_i, then the a_i, then the s_i. Each u_i, v_i sees at most s_i, a_i, a_{i−1} and its partner. Then a_0 sees s_1, a_1; a_1 sees s_2, a_2; a_2 sees s_0, s_1, s_2 (through a_0 and a_1); each s_i sees at most two others.

*DAG-width ≥ 4.* This follows from Theorem 1 and Kelly-width(W) ≥ 5. Here is also a direct proof, which uses only Fact 1. Suppose V(W) is 3-winning. If C has at most 2 vertices, some s_j is not in C, and its region in V(W)∖C is all of V(W)∖C. So, taking valid cops three times from V(W),
we get a set C of 3 vertices with V(W)∖C 3-winning. If some s_j ∉ C, its region is V(W)∖C and N = C has 3 elements. If C = {s_0,s_1,s_2}, the region of a_0 is {a_0,a_1,a_2} and N = {s_0,s_1,s_2}. Both contradict |N| ≤ 2. ∎

Both values (4 and 5) are also confirmed by exact computation (`check.sh`).

## 4. Checks

`sh check.sh` (about one minute, needs g++ and python3; expected output in `expected_output.txt`; the counts in its last four lines depend on the speed of the machine):

* `widths.cpp`: exact DAG-width and Kelly-width. The digraph W; and all labelled digraphs with 2 to 5 vertices, where DAG-width ≤ 3 always gives equal widths.
* `build_order.py`: runs the proof of the Proposition literally (random choice among valid cops) on random digraphs of DAG-width ≤ 3 with 5 to 8 vertices and asserts (A), (B) for all pairs, and the main intermediate facts (fixed seeds).
* `W.lean`: Lean 4 core (checked with v4.15.0, `lean -D maxRecDepth=100000 W.lean`), no `sorry`, no `native_decide`. It proves the lower bound Kelly-width(W) ≥ 5 in elimination form: every
  enumeration of the 12 vertices contains one that sees at least 4 other live vertices. It does not cover the DAG-width of W, the equivalence with Kelly-decompositions, or Theorem 1.

A computation is not a proof of Theorem 1; it tests the written argument.

## 5. Most fragile points, dependencies, and what is open

* Dependencies: the cop characterisation of DAG-width and the elimination characterisation of Kelly-width [S, above]. If either were misquoted, both theorems would need restating.
* Most fragile step: Claim 1 and the sub-case e ∈ Z of (B).
* Review: a separate AI agent checked every step and wrote its own programs. It found no error in the proof of Theorem 1; it found a gap in the first version of the strategy for DAG-width(W) ≤ 4 (a robber position was forgotten), repaired above. Its search over about 535,000 edge-maximal digraphs of DAG-width ≤ 3 with 6 to 12 vertices found none of Kelly-width 4.
  A second separate AI agent then checked Section 1 and the statements and proofs about W, line by line and with its own programs. It did not review Theorem 1 and did not compile `W.lean`. It found no false statement about W, but some small gaps in the writing, and, on re-reading, an error in a newly added proof of the converse of Fact 1; these are repaired above. No human specialist has reviewed this text.
* Theorem 1 is not formalised in Lean.
* Prior art: searched on 31 December 2026 and again on 1 January 2027: the web, arXiv, OpenAlex (no work citing arXiv:2612.21226 listed), Semantic Scholar (none listed), Zenodo, GitHub code, repositories, issues and pull requests, and several repositories of recent answers.
  No proof of Theorem 1 and no digraph of DAG-width 4 and Kelly-width 5 was found. This does not prove novelty. Section 7.4 of Hunter's 2007 thesis, which compares the two measures, could not be read.
* Closest earlier results: Hunter and Kreutzer, same paper, Theorem 6.10 (Kelly-width k implies DAG-width k for k = 1, 2) and Corollary 6.9 (above); Lee and Park, arXiv:2612.21226 (DAG-width 5, Kelly-width unbounded).
* Convention: here a nonempty acyclic digraph has DAG-width 1, as in arXiv:2612.21226. Ganian et al., *Are there any good digraph width measures?*, count DAG-width one lower, so their pairs "DAG-width k, Kelly-width k+1" are equal widths here and are not examples like W. [S: statement read through an automated extraction of the PDF]
* **Open:** is Kelly-width bounded on digraphs of DAG-width 4? We know no digraph of DAG-width 4 and Kelly-width 6.

This work was done with the assistance of an AI system.
