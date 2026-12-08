# An asymptotic time–space lower bound for black-white pebbling of random permutation graphs

A logarithmic factor remains, and the conjecture of Lengauer and Tarjan (1982) itself remains open.

Author: Yuki Obuchi. Research note, first published 2026-12-08 (not peer-reviewed). The results were developed with AI assistance and checked by AI models of two different families; no human has reviewed the proofs. There is no Lean formalization.

## 1. Introduction

Throughout, `log₂` is the binary and `ln` the natural logarithm, `[n] = {1, …, n}`, and `S_n` is the set of permutations of `[n]`. An interval of `[n]` is a set of consecutive integers. We write `f(s) = s · log₂(en/s)`; for fixed `n` the function `f` is increasing on `1 ≤ s ≤ n` (its derivative is `log₂(n/s) ≥ 0`).

### 1.1 Permutation graphs and the black and white pebble game

The following definition is [LT82, Definition 2.1.1].

> Let π be a permutation on N elements. The permutation graph G(π) on N elements is the graph G = (V, E) such that V = {σ_1, σ_2, …, σ_N, τ_1, τ_2, …, τ_N}, E = {(σ_i, σ_{i+1}), (τ_i, τ_{i+1}) | 1 ≤ i ≤ N − 1} ∪ {(σ_i, τ_{π(i)}) | 1 ≤ i ≤ N}. For 1 ≤ i ≤ N, σ_i is called the ith input vertex, τ_i is called the ith output vertex; σ_1 is called the source, τ_N is called the sink.

The path `σ_1, …, σ_N` is the input path and the path `τ_1, …, τ_N` is the output path. The graph has `2N` vertices and maximum indegree 2. In this note we write `n` for `N`, `u_i` for `σ_i`, `w_j` for `τ_j`, and `Δ(n, π)` for the graph (the notation of [Nor15], with indices starting at 1). So the predecessors of `w_j` are `w_{j−1}` (if `j ≥ 2`) and `u_{π^{-1}(j)}`, and the only predecessor of `u_i` is `u_{i−1}` (if `i ≥ 2`).

The pebble game of [LT82, Section 1] is played with the following rules for black pebbles,

> (i) A pebble may be removed from a vertex at any time. (ii) If all immediate predecessors of an unpebbled vertex v are pebbled, a pebble may be placed on v. (iii) If all immediate predecessors of an unpebbled vertex v are pebbled, a pebble may be moved from a predecessor of v to v.

and, in the black and white pebble game, with three additional rules for white pebbles,

> (iv) A white pebble can be placed on an empty vertex at any time. (v) A white pebble can be removed from a vertex v if all its immediate predecessors are pebbled. (vi) If all but one of the immediate predecessors of a vertex v having a white pebble are pebbled, then the white pebble can be moved from v to its unpebbled immediate predecessor.

The objective and the two cost measures are stated in [LT82, p. 1090] as follows.

> The object of the game is to finish with no pebbles on the graph, starting with no pebbles on the graph and pebbling each vertex at least once. The space S required by the pebbling is the maximum number of pebbles ever on the graph simultaneously, and the time T required is the number of applications of rules (ii)-(iv) and (vi), that is, the number of pebble placements.

### 1.2 Conventions of this note

A pebbling is a sequence of moves, one vertex per move, and every vertex carries at most one pebble at any time (a pebble can be placed only on an empty vertex). We use two versions of the game.

- Version A (no sliding). The moves are those of [Nor15, Definition 1.1] and [ARNV17, Definition 1]: place a black pebble on an empty vertex all of whose predecessors carry pebbles; remove a black pebble; place a white pebble on an empty vertex; remove a white pebble from a vertex all of whose predecessors carry pebbles. The space `space(P)` of a pebbling `P` is the maximum number of pebbles (black and white together) on the graph at any time. The time `time(P)` is the number of placements (black and white). A pebbling is complete if it starts with no pebbles on the graph, ends with no pebbles on the graph, and places a pebble on the sink `w_n` at least once. Note that [Nor15] and [ARNV17] count all moves, placements and removals, as time; for a complete pebbling in our sense this number is exactly `2 · time(P)` (see the observation on removals below).
- Version B (with sliding; the version of [LT82]). In addition to the four moves of Version A, a black pebble may slide forward as in rule (iii) and a white pebble may slide backward as in rule (vi). We read rule (iii) as applying to black pebbles only, as in [Nor15, Definition 2.4]. The space `space_LT(P)` is the maximum number of pebbles on the graph, and the time `time_LT(P)` is the number of applications of rules (ii), (iii), (iv) and (vi), that is, placements and slides. Complete pebblings are defined as in Version A.

Three observations relate these conventions to the literature.

- Completeness. The objective of [LT82] also requires that every vertex is pebbled at least once. Our notion of a complete pebbling asks less, so a lower bound for all complete pebblings in our sense applies to the pebblings of [LT82]. By Fact 2.1 below, every complete pebbling of `Δ(n, π)` in our sense pebbles every vertex anyway. A pebbling that is allowed to end with white pebbles on the graph is not complete; for such pebblings the lower bounds of this note are false (place a white pebble on the sink and stop).
- Sliding. A Version B pebbling `P` can be turned into a Version A pebbling `P'` with `space(P') ≤ space_LT(P) + 1` and `time(P') = time_LT(P)`: replace a slide of a black pebble from a predecessor `u` to `v` by the two moves "place a black pebble on `v`, remove the black pebble from `u`", and a slide of a white pebble from `v` to its empty predecessor `u` by "place a white pebble on `u`, remove the white pebble from `v`" (after the placement all predecessors of `v` carry pebbles). Each slide becomes one placement and one removal, and only the intermediate configuration has one more pebble. This is the standard relation between the two versions (see [Nor15, Proposition 2.5]).
- Counting removals. In Version A a complete pebbling has as many removals as placements, so the total number of moves is `2 · time(P)`; a lower bound on placements gives a lower bound on moves, and bounds stated for the number of moves translate into our convention with a factor 2. (In [Nor15] a complete pebbling ends with a black pebble on the sink instead of the empty configuration. Removing that pebble as a last move turns such a pebbling into a complete pebbling in our sense with the same space and the same number of placements; so a lower bound on `time(P)` for complete pebblings in our sense also bounds the number of placements of the pebblings of [Nor15], whose number of moves is twice the number of placements minus 1. The converse does not hold in general: for `n = 6`, space 4 and the permutation with `(π(1), …, π(6)) = (2, 1, 6, 3, 5, 4)`, an exhaustive search gives a minimum of 12 placements for complete pebblings in our sense and of 13 placements for pebblings that end with a black pebble on the sink.)

In Version A every placement on a vertex of indegree 2, and every removal of a white pebble from such a vertex, requires three pebbles on the graph, so a complete pebbling of `Δ(n, π)` needs space at least 3. In Version B space 2 suffices [LT82, Fact 2.2.1]. In both versions every complete pebbling of `Δ(n, π)` has time at least `2n`: in Version A each of the `2n` vertices receives a pebble at least once (Fact 2.1) and each placement puts a pebble on one vertex; a Version B pebbling has the same time as the Version A pebbling obtained from it by splitting the slides.

### 1.3 Known bounds and the conjecture

All permutations, black pebbles. [LT82, Lemma 2.2.2]: "For each permutation graph on N elements an upper bound on the time-space trade-off in the black pebble game is given by `T ≤ N²/(S − 1) + N`." Since black pebblings are black-white pebblings, this is also an upper bound for the black and white pebble game on every permutation graph.

Bit reversal. For the bit-reversal permutation, [LT82, Theorem 2.3.2] gives `T > N²/(16S)` for black pebbles and `S ≥ 2`. With black and white pebbles, [LT82, Corollary 2.4.2] gives `T ≤ 36N²/S² + 5N` for `2 ≤ S ≤ N + 1`, and [LT82, Theorem 2.4.3] gives `T > N²/(36S²) + N` for `S ≥ 2`. So for this permutation white pebbles reduce the time by a factor of order `S`.

The conjecture. Section 2.4 of [LT82] ends with the following sentences (p. 1096).

> Bit-reversal graphs are among the few known examples that show a difference between the black pebble game and the black and white pebble game. The improvement due to using black and white pebbles relies on a regularity of the bit-reversal permutation that allows us to pebble certain chunks on the output path with only a little repebbling on the input path. It is our conjecture that there are permutations that do not exhibit any regularity of this kind and for which the time-space trade-off for black and white pebbles has the same form as for black pebbles, namely, ST = Θ(N²).

In the survey draft [Nor15, Section 8.2] the question is recorded as follows.

> Open Problem 4 ([LT82]). Are there families of permutations π_n over n elements such that for any black-white pebbling strategies P_n for the permutation graphs ∆(n, π_n), it must hold that time(P_n) = Ω(n²/space(P_n))?

The text after it adds:

> One could ask whether anything interesting can be said about what holds for a random permutation in this respect. If the conjecture turns out to be true for a random permutation (with high probability, say), then such a result, although non-constructive, would be interesting.

The conjecture concerns some permutations, not all: [LT82, Section 6] notes that ladder graphs (`π(k) = N + 1 − k`) "can be pebbled with two black and white pebbles in linear time". Hence no lower bound of larger order than `n` holds for black and white pebbles on every permutation graph.

Random permutation graphs. [ARNV17, Theorem 8] states:

> If G is a random permutation graph, then it holds asymptotically almost surely that in the sequential black-white pebble game G requires cumulative space Ω(n^{3/2}) and any pebbling P of G in maximal space s has cumulative space Ω(n²/s).

The cumulative space of a pebbling is the sum over all steps of the number of pebbles on the graph [ARNV17, Definition 1]. Since [ARNV17] count every move as a step, a complete pebbling in our sense with time `t` and maximal space `s` has cumulative space at most `2t · s`. Hence the second part of the theorem gives `t = Ω(n²/s²)` also in our convention, the same form as for bit reversal. (In [ARNV17], `n` may denote the number of vertices of the graph, which changes only constants.) The concluding section of [ARNV17] says about random permutations:

> So far we were only able to obtain trade-offs with the same parameters as for bit-reversal DAGs, but it is an interesting question whether our tools could be sharpened to prove even stronger trade-offs results for random permutation graphs.

In the literature that we have seen, we found no lower bound on the time of black-white pebblings of permutation graphs that is of a larger form than `n²/s²`, for random permutations or for any other family, and no black-white strategy for random permutations, or applying to all permutations, that is faster than the black strategy of [LT82, Lemma 2.2.2] (for particular permutations such as the ladder and bit reversal, faster black-white strategies are known, as recalled above). We make no claim of priority; see also Section 5.

### 1.4 Result

Theorem 1. There is an absolute constant `c > 0` such that the following holds for all integers `n ≥ 2`. Let `π` be chosen uniformly at random from `S_n`. With probability `1 − O(1/n)`, for all integers `s` with `2 ≤ s ≤ n` and for all complete sequential black-white pebblings `P` of `Δ(n, π)`:

- (Version A) if `space(P) ≤ s`, then `time(P) ≥ max(c · n²/(s · log₂(en/s)), 2n)`;
- (Version B) if `space_LT(P) ≤ s`, then `time_LT(P) ≥ max(c' · n²/(s · log₂(en/s)), 2n)`, where `c' = (2/3) · c`.

In Version A there is no complete pebbling with space 2, so the statement for Version A has content for `3 ≤ s ≤ n`. The event of probability `1 − O(1/n)` is one event for all `s` and all pebblings: it is a property of the permutation `π` (Property Q of Section 2 for all relevant `s`).

Remark 1.2 (the range of `s`). The restriction `s ≤ n` is part of the statement and cannot be dropped. Every permutation graph has a complete black pebbling with time `2n` in space `n` with sliding and in space `n + 1` without sliding (pebble the whole input path, then sweep the output path, removing the pebbles on `w_{j−1}` and `u_{π^{-1}(j)}` after `w_j` is placed; with sliding, slide the pebble on `u_{π^{-1}(j)}` to `w_j`). Since `⌊en⌋ ≥ n + 1` for `n ≥ 1`, such pebblings exist in space `⌊en⌋`. The factor `log₂(en/s)` tends to 0 as `s` approaches `en`: at `s = ⌊en⌋` one has `0 < ln(en/s) < 1/s`, so `c · n²/(s · ln(en/s)) > c · n²` (with `log₂` in place of `ln` the left side changes by the factor `ln 2`), which exceeds `2n` for large `n`; a bound of the displayed form at this `s` would be false for every permutation. For `s > en` the logarithm is negative. For `s ≤ n` no such problem occurs, since `log₂(en/s) ≥ log₂ e > 1`.

Remark 1.3 (the statement is asymptotic). No attempt has been made to obtain a good constant. The proof bounds the time from below by the explicit expression `⌊n/2⌋ · (⌈n/(e_0 − 1)⌉ − 1)`, where `e_0 = e_0(n, s)` is defined in Lemma 3.2 and satisfies `e_0 = O(s · log₂(en/s))`. Evaluated numerically for `n = 2^14` and `s ∈ {2, 3, 8, 32}`, and for `n = 2^17` and `s ∈ {2, 3, 8, 32, 128}`, the ratio `e_0/(s · log₂(en/s))` lies between 18 and 26, and the explicit expression is between 0.019 and 0.025 times `n²/(s · log₂(en/s))`. For larger `s` the ratio `e_0/(s · log₂(en/s))` decreases slowly (it is 17.7 for `n = 2^14`, `s = 64`), and the second ratio fluctuates with the rounding in `⌈n/(e_0 − 1)⌉` (it is 0.018 for `n = 2^14`, `s = 64` and 0.027 for `n = 2^17`, `s = 123`). Consequently the explicit expression exceeds the elementary bound `2n` only when `s · log₂(en/s)` is below about `n/100`: evaluated for all `2 ≤ s ≤ (n − 1)/4`, it does not exceed `2n` for any `s` when `n = 2^10`, it does so exactly for `2 ≤ s ≤ 14` when `n = 2^14`, and exactly for `2 ≤ s ≤ 123` when `n = 2^17`. The content of Theorem 1 is the growth of the time for large `n`.

Remark 1.4 (comparison with the known bounds).

- With the bound of the form `n²/s²`. The ratio of `n²/(s · log₂(en/s))` to `n²/s²` is `s/log₂(en/s)`. So Theorem 1 gives a larger bound than the form `n²/s²` when `s` grows faster than `log n`, and gives nothing beyond that form when `s = O(log n)`; in particular nothing new is obtained for constant space.
- With the conjecture. The form of the conjecture is `n²/s`. Theorem 1 differs from it by the factor `log₂(en/s)` and the constant, it is a statement about a random permutation and gives no explicit family. Theorem 1 does not establish the conjecture, and the conjecture remains open.
- With the upper bound. Together with [LT82, Lemma 2.2.2], Theorem 1 shows that for a uniformly random permutation, with probability `1 − O(1/n)`, the minimum time of black and white pebblings in space `s` (Version B, `2 ≤ s ≤ n`) lies between `max(c' · n²/(s · log₂(en/s)), 2n)` and `n²/(s − 1) + n`. So white pebbles save at most a factor of order `log₂(en/s)` over the black strategy of [LT82] on such a graph. We do not know whether any saving of this kind is possible (Section 5).

Remark 1.5 (the distribution). In Theorem 1 the permutation is uniform on `S_n`. The full versions of [ARNV17] that we have seen (the theses [Vin17] and [dR19]) define random permutation graphs through a different construction (random edges between the two paths, followed by contractions and a reduction of the degree), and state that the resulting distribution is equivalent to choosing a permutation uniformly at random; in [dR19] the proof of the equivalence is omitted. We have not verified this equivalence. When Theorem 1 is compared with [ARNV17, Theorem 8], this difference in the definition of the distribution should be kept in mind.

Remark 1.6 (what is not claimed).

- The conjecture of [LT82] and Open Problem 4 of [Nor15] are not decided by this note.
- Nothing is claimed for explicit permutations (the proof is a union bound over a random permutation), beyond the re-derivation for bit reversal in Section 4.1.
- Theorem 1 is not a numerical bound for small `n` (Remark 1.3).
- Nothing is claimed for pebblings that may end with white pebbles on the graph (there the statement is false), for parallel pebbling (several pebbles placed in one step, where the time can be shorter; see [ARNV17]), or for reversible pebbling.
- Theorem 1 bounds time, not cumulative space. A pebbling need not use space `s` during most of its time, so Theorem 1 does not strengthen the cumulative space bound `Ω(n²/s)` of [ARNV17].
- Nothing is claimed about upper bounds: we do not have a strategy for random permutations with time of order `n²/(s · log₂(en/s))`.

## 2. The window lemma

In this section all pebblings are Version A pebblings of `Δ(n, π)` for a fixed `π ∈ S_n`. A pebbling is a sequence of configurations `C_0, C_1, …, C_M`, where move `t` turns `C_{t−1}` into `C_t`. A legal sequence need not be complete.

Definition (event). An event at the output vertex `w_j` is a move that places a black pebble on `w_j` or removes a white pebble from `w_j`.

By the rules, at an event at `w_j` the vertices `w_{j−1}` (if `j ≥ 2`) and `u_{π^{-1}(j)}` carry pebbles. Since a move changes one vertex only, they carry pebbles both immediately before and immediately after the move.

Fact 2.1. In a complete pebbling of `Δ(n, π)` every vertex receives a pebble at least once, and every output vertex has at least one event.

Proof. Let `v` be a vertex that receives a pebble at least once. If `v` ever receives a black pebble, then at that move all predecessors of `v` carry pebbles. Otherwise `v` receives a white pebble; since the pebbling ends with no pebbles, this white pebble is removed at some move, and at that move all predecessors of `v` carry pebbles. In both cases all predecessors of `v` receive a pebble at least once, and if `v` is an output vertex the move in question is an event at `v`. The sink `w_n` receives a pebble, and every vertex of `Δ(n, π)` has a directed path to `w_n` (from `u_i` go to `w_{π(i)}` and then along the output path). The claim follows by induction backwards from the sink. □

Definition (window). A window of a pebbling is a set of consecutive moves `t_1 + 1, …, t_2`; its initial configuration is `C_{t_1}` and its final configuration is `C_{t_2}`. For a window we define

- `A` = the set of `i ∈ [n]` such that `u_i` receives a placement (black or white) during the window,
- `E` = the set of `j ∈ [n]` such that there is an event at `w_j` during the window,
- `P` = the set of `i ∈ [n]` such that `u_i` carries a pebble in `C_{t_1}`.

Note that `E` is defined through all events in the window, not through one chosen event per output vertex.

Lemma 2.2 (window lemma). Consider a legal sequence of moves with space at most `s` and a window with at most `L` placements. Then

- (a) `|A| ≤ L`;
- (b) `A` is a union of at most `2s + 1` intervals of `[n]`;
- (c) `E` is a union of at most `2s + 1` intervals of `[n]`;
- (d) `π^{-1}(E) ⊆ A ∪ P`, and `|P| ≤ s`.

More precisely, the number of maximal intervals of `A` is at most 1 plus the number of pebbles on the input path in `C_{t_1}` plus the number of pebbles on the input path in `C_{t_2}`, and the same holds for `E` with the output path.

Proof. (a) Each placement puts a pebble on one vertex.

(b) Let `[c, d]` be a maximal interval of `A` with `c ≥ 2`. Then `c − 1 ∉ A`, so `u_{c−1}` receives no placement during the window; hence if `u_{c−1}` carries a pebble at some moment of the window, it carries a pebble in `C_{t_1}`. Consider the earliest placement on `u_c` in the window. If it is a black placement, then `u_{c−1}` carries a pebble at that move, hence in `C_{t_1}`. If it is a white placement and this white pebble is removed during the window, then `u_{c−1}` carries a pebble at the removal, hence in `C_{t_1}`. If it is a white placement and this white pebble is not removed during the window, then `u_c` carries a pebble in `C_{t_2}`. So to each maximal interval with `c ≥ 2` we can assign either the pair (`C_{t_1}`, `u_{c−1}`) or the pair (`C_{t_2}`, `u_c`), where the named vertex carries a pebble in the named configuration. Different maximal intervals have different left ends `c`, so the assignment is injective into the disjoint union of the set of pebbled input vertices of `C_{t_1}` and the set of pebbled input vertices of `C_{t_2}`. Each of the two configurations has at most `s` pebbles, and at most one maximal interval has `c = 1`.

(c) Let `[c, d]` be a maximal interval of `E` with `c ≥ 2`. Then `c − 1 ∉ E`: during the window no black pebble is placed on `w_{c−1}` and no white pebble is removed from it. There is an event at `w_c` in the window, and at that move `w_{c−1}` carries a pebble. If `w_{c−1}` carries a pebble in `C_{t_1}`, assign the pair (`C_{t_1}`, `w_{c−1}`). Otherwise the pebble on `w_{c−1}` was placed during the window; it is not black, so it is a white pebble placed during the window, and it is not removed during the window, so `w_{c−1}` carries a pebble in `C_{t_2}`; assign the pair (`C_{t_2}`, `w_{c−1}`). Again the assignment is injective, and the count follows as in (b).

(d) Let `j ∈ E`. At an event at `w_j` in the window, `u_{π^{-1}(j)}` carries a pebble. Either it carries a pebble in `C_{t_1}`, so `π^{-1}(j) ∈ P`, or it was empty in `C_{t_1}` and received a placement during the window, so `π^{-1}(j) ∈ A`. Finally `|P| ≤ s` because `C_{t_1}` has at most `s` pebbles. □

Definition (Property Q). For integers `s ≥ 1`, `L ≥ 1`, `e_0 ≥ 1` we say that `π ∈ S_n` has Property `Q(π, s, L, e_0)` if there are no sets `U, A, P ⊆ [n]` such that `U` is a union of at most `2s + 1` intervals with `|U| = e_0`, `A` is a union of at most `2s + 1` intervals with `|A| ≤ L`, `|P| ≤ s`, and `π^{-1}(U) ⊆ A ∪ P`.

Corollary 2.3. Let `n ≥ 1`, `s ≥ 1`, `L ≥ 1` and `e_0 ≥ 2` be integers and suppose that `Q(π, s, L, e_0)` holds. Then every complete Version A pebbling `P` of `Δ(n, π)` with `space(P) ≤ s` satisfies

`time(P) ≥ L · (⌈n/(e_0 − 1)⌉ − 1)`.

Proof. Let `T = time(P) ≥ 1` and `W = ⌈T/L⌉`. Cut the sequence of moves into `W` windows: for `1 ≤ w ≤ W − 1` the `w`-th window ends immediately after the `(wL)`-th placement, and the last window ends with the last move of the pebbling (the removals after the last placement belong to the last window). Every move lies in exactly one window, each window has at most `L` placements, and each window except the last has exactly `L` placements.

Let `E_w, A_w, P_w` be the sets of the `w`-th window. We claim `|E_w| ≤ e_0 − 1`. Otherwise let `U` consist of the `e_0` smallest elements of `E_w`. Then `U` is a union of at most `2s + 1` intervals (it consists of some of the maximal intervals of `E_w` and an initial part of one further interval), `|U| = e_0`, and by Lemma 2.2 `π^{-1}(U) ⊆ π^{-1}(E_w) ⊆ A_w ∪ P_w`, where `A_w` is a union of at most `2s + 1` intervals with `|A_w| ≤ L` and `|P_w| ≤ s`. This contradicts `Q(π, s, L, e_0)`.

By Fact 2.1 every output vertex has an event, and every event lies in some window, so the union of the sets `E_w` is `[n]`. Hence `W · (e_0 − 1) ≥ n`, that is, `W ≥ ⌈n/(e_0 − 1)⌉`, and `T ≥ L · (W − 1)`. □

## 3. Random permutations and the proof of Theorem 1

Lemma 3.1. For `K ≥ 0` the number of subsets of `[n]` that are unions of at most `K` intervals is `N(K) = Σ_{k=0}^{K} C(n + 1, 2k)`, where `C(a, b)` denotes the binomial coefficient.

Proof. Encode `S ⊆ [n]` by the sequence `b_0, b_1, …, b_{n+1}` with `b_0 = b_{n+1} = 0` and `b_i = 1` exactly if `i ∈ S`. The set `S` has exactly `k` maximal intervals if and only if exactly `2k` of the `n + 1` positions `i ∈ {0, …, n}` satisfy `b_i ≠ b_{i+1}`, and `S` is determined by this set of positions. Conversely every set of `2k` positions arises. □

Lemma 3.2. Let `n ≥ 8` and let `s` be an integer with `2 ≤ s ≤ (n − 1)/4`. Put `L = ⌊n/2⌋`, `K = 2s + 1` and

`e_0 = e_0(n, s) = ⌈ (2 · log₂ N(K) + log₂ Σ_{i=0}^{s} C(n, i) + 2 · log₂ n) / log₂(4/3) ⌉`.

Then for `π` uniform on `S_n`, the probability that `Q(π, s, L, e_0)` fails is at most `n^{−2}`. Moreover `e_0 ≥ 2`, and there is an absolute constant `C` (one can take `C = 27`) with `e_0 ≤ C · s · log₂(en/s) + C · log₂ n`.

Proof. Fix `U` with `|U| = e_0`, a set `A` with `|A| ≤ L`, and a set `P` with `|P| ≤ s`, and put `B = A ∪ P`, so `|B| ≤ L + s ≤ n/2 + (n − 1)/4 < 3n/4`. For uniform `π` the set `π^{-1}(U)` is a uniformly random subset of `[n]` of size `e_0` (if `e_0 > n` there is no such `U` and nothing is to be shown). Hence `Pr[π^{-1}(U) ⊆ B] = C(|B|, e_0)/C(n, e_0) = Π_{i=0}^{e_0−1} (|B| − i)/(n − i) ≤ (|B|/n)^{e_0} ≤ (3/4)^{e_0}`, which also holds (with probability 0) when `|B| < e_0`. By Lemma 3.1 the number of triples `(U, A, P)` that are relevant for Property Q is at most `N(K)² · Σ_{i=0}^{s} C(n, i)`. By the union bound the probability that `Q` fails is at most `N(K)² · Σ_{i=0}^{s} C(n, i) · (3/4)^{e_0} ≤ n^{−2}`, by the definition of `e_0`.

For the estimate of `e_0` we use `Σ_{j=0}^{m} C(M, j) ≤ (eM/m)^m` for `1 ≤ m ≤ M`. With `(M, m) = (n + 1, 2K)`, which is allowed since `2K = 4s + 2 ≤ n + 1`, we get `N(K) ≤ (e(n + 1)/(2K))^{2K} ≤ (en/(2s))^{4s+2}`, using `(n + 1)/(4s + 2) ≤ n/(2s)`. With `(M, m) = (n, s)` we get `Σ_{i=0}^{s} C(n, i) ≤ (en/s)^s`. Hence the numerator in the definition of `e_0` is at most `(2(4s + 2) + s) · log₂(en/s) + 2 · log₂ n ≤ 11 · s · log₂(en/s) + 2 · log₂ n` for `s ≥ 2`, and dividing by `log₂(4/3) > 0.415` gives the claim. Finally `e_0 ≥ 2` since the numerator is at least `2 · log₂ n ≥ 6`. □

Proof of Theorem 1, Version A. Let `C` be the constant of Lemma 3.2 and put `c = 1/(24C)`. Recall that `time(P) ≥ 2n` for every complete pebbling (Section 1.2), so it remains to prove `time(P) ≥ c · n²/f(s)` with `f(s) = s · log₂(en/s)`, on an event of probability `1 − O(1/n)`. Since `f` is increasing on `[1, n]`, for `2 ≤ s ≤ n` we have `f(s) ≥ f(2) = 2 · log₂(en/2) ≥ max(2, log₂ n)`.

Case 1: `n < 8`. Then `c · n²/f(s) ≤ c · n²/2 < 2n` for all `2 ≤ s ≤ n`, and the claim holds for every permutation.

Case 2: `n ≥ 8` and `(n − 1)/4 < s ≤ n`. Then `f(s) ≥ s > (n − 1)/4`, so `c · n²/f(s) < 4c · n²/(n − 1) ≤ 5c · n < 2n`, and the claim holds for every permutation.

Case 3: `n ≥ 8` and `2 ≤ s ≤ (n − 1)/4`. By Lemma 3.2 and the union bound over the at most `n/4` values of `s` in this range, with probability at least `1 − (n/4) · n^{−2} ≥ 1 − 1/n` the permutation `π` has Property `Q(π, s, ⌊n/2⌋, e_0(n, s))` for all these `s` simultaneously. Assume this event, fix `s`, write `e_0 = e_0(n, s)`, and let `P` be a complete pebbling with `space(P) ≤ s`. Since `log₂ n ≤ f(s)`, Lemma 3.2 gives `e_0 ≤ 2C · f(s)`.

If `e_0 > n/8`, then `f(s) > n/(16C) ≥ n/(24C)`, so `c · n²/f(s) < 24C · c · n = n ≤ 2n ≤ time(P)`.

If `e_0 ≤ n/8`, Corollary 2.3 with `L = ⌊n/2⌋` gives `time(P) ≥ ⌊n/2⌋ · (⌈n/(e_0 − 1)⌉ − 1) ≥ ⌊n/2⌋ · (n/e_0 − 1)`. For `n ≥ 8` we have `⌊n/2⌋ ≥ (n − 1)/2 ≥ 7n/16`, and for `e_0 ≤ n/8` we have `n/e_0 − 1 ≥ 7n/(8e_0)`. Hence `time(P) ≥ (49/128) · n²/e_0 ≥ (49/(256C)) · n²/f(s) ≥ c · n²/f(s)`. □

Proof of Theorem 1, Version B. Assume the event of Case 3 (for `n < 8` no event is needed). Let `2 ≤ s ≤ n` and let `P` be a complete Version B pebbling with `space_LT(P) ≤ s`. By the observation on sliding in Section 1.2 there is a complete Version A pebbling `P'` with `space(P') ≤ s + 1` and `time(P') = time_LT(P)`; in particular `time_LT(P) ≥ 2n`.

If `s ≤ n/2`, then `s + 1 ≤ 3s/2 ≤ n`, and the Version A statement for space `s + 1` gives `time_LT(P) ≥ c · n²/f(s + 1)`. Since `f` is increasing, `f(s + 1) ≤ f(3s/2) = (3s/2) · log₂(en/(3s/2)) ≤ (3/2) · f(s)`, so `time_LT(P) ≥ (2/3) · c · n²/f(s)`.

If `n/2 < s ≤ n`, then `f(s) ≥ f(n/2) = (n/2) · log₂(2e) > n`, so `c' · n²/f(s) < c' · n < 2n ≤ time_LT(P)`. □

Remark 3.3 (constants). The constants in the proof are far from the numerical values in Remark 1.3: the proof uses `C = 27` and `c = 1/(24C)`, while the numerical evaluation of the explicit expression of Corollary 2.3 with the exact value of `e_0(n, s)` gives a factor of about 0.02 in the tabulated range. Neither value has been tuned.

## 4. Further consequences of the window lemma

### 4.1 Bit reversal

Let `n = 2^m`. Index the input and output vertices by `0, …, n − 1` in this subsection, and let `rev_m(x)` be the number whose binary representation with `m` digits is the reverse of that of `x`. The bit-reversal graph is the permutation graph of `π = rev_m`.

Proposition 4.1. Let `n = 2^m` and let `s ≥ 1` with `8s + 8 ≤ n`. Then `Q(rev_m, s, ⌊n/2⌋, e_0)` holds for `e_0 = (2s + 1) · 32(s + 1)`. Consequently every complete Version A pebbling of the bit-reversal graph in space at most `s` has time at least `(n/2) · (⌈n/(e_0 − 1)⌉ − 1)`. Moreover, for all `m ≥ 1` and all `2 ≤ s ≤ n = 2^m`, every complete Version A pebbling of the bit-reversal graph in space at most `s` has time `Ω(n²/s² + n)`.

Proof. Choose `r` with `8s + 8 ≤ 2^r < 16s + 16`; then `2^r ≤ n`. Put `g = n/2^r`. For `0 ≤ q < g` the aligned output interval `{q · 2^r + t : 0 ≤ t < 2^r}` has the preimage `{rev_r(t) · g + rev_{m−r}(q) : 0 ≤ t < 2^r}`, an arithmetic progression `X` with `2^r` points and difference `g`.

Suppose `A` is a union of `k ≤ 2s + 1` intervals `J_1, …, J_k`, `|P| ≤ s`, and `X ⊆ A ∪ P`. Then `X' = X ∖ P` has at least `2^r − s` points and is covered by the `J_u`. An interval that contains `m_u ≥ 1` points of `X'` has length at least `(m_u − 1) · g + 1`. Summing over the intervals that meet `X'`, `|A| ≥ (2^r − s − k) · g + 1 ≥ (2^r − 3s − 1) · g + 1 > n · (1 − (3s + 2)/2^r) > 5n/8 > ⌊n/2⌋`.

So if `|A| ≤ ⌊n/2⌋` and `π^{-1}(U) ⊆ A ∪ P`, then `U` contains no aligned interval of length `2^r`. Every interval of length at least `2^{r+1}` contains an aligned interval of length `2^r`; hence every maximal interval of `U` has length less than `2^{r+1} < 32(s + 1)`, and `|U| < (2s + 1) · 32(s + 1)`. This is Property Q with the stated `e_0`. The bound on the time is Corollary 2.3. Since `e_0 ≤ 64(s + 1)²`, for `128(s + 1)² ≤ n` we have `e_0 ≤ n/2`, and the bound is at least `(n/2) · (n/e_0 − 1) ≥ n²/(4e_0) ≥ n²/(256(s + 1)²)`; for `128(s + 1)² > n` we have `n²/s² ≤ 4n²/(s + 1)² < 512n`. Together with the elementary bound `2n` this gives `Ω(n²/s² + n)` for all `2 ≤ s ≤ n`. (When `e_0 − 1 ≥ n` the bound of Corollary 2.3 itself is 0, so the condition `8s + 8 ≤ n` alone does not make it of order `n²/s²`.) □

This is the form of [LT82, Theorem 2.4.3] (`T > N²/(36S²) + N`), obtained from the window lemma. Only the form is recovered: the constant obtained here (`n²/(256(s + 1)²)` in the range `128(s + 1)² ≤ n`, and roughly `n²/(128(s + 1)²)` when `s²` is small compared with `n`) is worse than that of [LT82]. The upper bound `36N²/S² + 5N` of [LT82, Corollary 2.4.2] has the same form. In the language of Section 4.3, a window with `⌊n/2⌋` placements verifies `O(s²)` output vertices for bit reversal and `O(s log(en/s))` for a random permutation.

### 4.2 Permutation graphs with `k` layers

Following [ARNV17, Section 2.4], a `k`-layer permutation graph is given by `k` paths `P_1, …, P_k` with `n` vertices each and permutations `σ_1, …, σ_{k−1}` of `[n]`, with an edge from the `x`-th vertex of `P_j` to the `σ_j(x)`-th vertex of `P_{j+1}` for `1 ≤ j ≤ k − 1`. The case `k = 2` is the permutation graph.

Proposition 4.2 (proof sketched). Let `k ≥ 2` be a fixed integer. There are constants `c_0, C_0 > 0` such that the following holds. Let each `σ_j` (`1 ≤ j ≤ k − 1`) be uniformly distributed on `S_n`; no independence between the layers is assumed. With probability `1 − O(k/n)`, for all integers `s ≥ 2` with `s · log₂(en/s) ≤ c_0 · n` and all complete sequential black-white pebblings `P` of the `k`-layer graph with space at most `s` (Version A or Version B),

`time(P) ≥ n^k/(C_0 · s · log₂(en/s))^{k−1}`.

We do not track the constants `c_0, C_0`. The checks of this proposition (see the README) confirmed the recursion below in its form only, and the dependence of the constants on `k` has not been worked out.

Sketch of proof. We treat Version A; for Version B apply the Version A statement with space `s + 1` (Section 1.2), which changes only the constants. For a window and a layer `i`, let `A_i` be the set of vertices of `P_i` that receive a placement in the window and `E_i` the set of vertices of `P_i` with an event (black placement or white removal) in the window. A vertex of a middle layer has two predecessors, but the argument of Lemma 2.2 only uses that a black placement and a white removal require a pebble on the predecessor on the same path; so for each pair of layers `(j − 1, j)` the sets `A_{j−1}` and `E_j` are unions of at most `2s + 1` intervals and `σ_{j−1}^{-1}(E_j) ⊆ A_{j−1} ∪ (pebbled vertices of P_{j−1} in the initial configuration)`. Moreover `A_j ⊆ E_j ∪ (white pebbles of P_j in the final configuration)`, so `|A_j| ≤ |E_j| + s`. Lemma 2.2 holds for every set of consecutive moves, and the union bound of Lemma 3.2 uses only that `A` is a union of at most `2s + 1` intervals with `|A| ≤ ⌊n/2⌋`, not the number of placements in the window; so with `W_j` denoting the maximum of `|E_j|` over all windows with `|A_{j−1}| ≤ n/2`, one has `W_j = O(s · log₂(en/s))` for all `j` with probability `1 − O(k/n)`.

For each pair `(j − 1, j)` cut the time greedily into windows, ending a window just before `|A_{j−1}|` would exceed `⌊n/2⌋`; let `m_j` be the number of windows. Every piece of the common refinement of the windows for `(j − 1, j)` and for `(j, j + 1)` satisfies `|A_j| ≤ W_j + s`, the number of pieces is at most `m_j + m_{j+1}`, and since the number of distinct vertices is subadditive over the pieces, `(m_{j+1} − 1)(n/2 − 1) ≤ (m_j + m_{j+1})(W_j + s)`. On the last layer `P_k` every vertex has an event, so `m_k ≥ n/W_k`. When `W_j + s ≤ n/8` for all `j` this recursion gives `m_j ≥ c_1 · m_{j+1} · n/(W_j + s)` and `time ≥ (m_2 − 1)(n/2 − 1)`, which yields the claim. □

For `k` layers of bit reversal the same recursion with the bound of Proposition 4.1 gives, for `s ≤ ε√n` with a small constant `ε > 0` (so that `W_j + s ≤ n/8`), the form `Ω(n^k/s^{2k−2})` of the lower bound of [ARNV17, Theorem 10], which is stated there for `k + 1 ≤ s ≤ √n`.

### 4.3 A limit of the method

For `π ∈ S_n` and `s ≥ 1` let `W(π, s)` be the largest `|U|` over all `U ⊆ [n]` that are unions of at most `2s + 1` intervals and for which there are a union `A` of at most `2s + 1` intervals with `|A| ≤ ⌊n/2⌋` and a set `P` with `|P| ≤ s` such that `π^{-1}(U) ⊆ A ∪ P`. Then `Q(π, s, ⌊n/2⌋, e_0)` holds if and only if `e_0 > W(π, s)` (a set `U` can be reduced to any smaller size without increasing the number of intervals). So Corollary 2.3 with `L = ⌊n/2⌋` gives a lower bound of at most `(n/2) · n/W(π, s)`. Lemma 3.2 says `W(π, s) = O(s · log₂(en/s))` for random `π`, and Proposition 4.1 says `W(rev_m, s) = O(s²)`.

Proposition 4.3. There are absolute constants `c, C > 0` such that for all integers `n, s` with `C · (log₂ n)² ≤ s ≤ n/C` and all `π ∈ S_n`,

`W(π, s) ≥ c · s · log₂(n/s)`.

Proof. Let `m` be the largest power of two with `m ≤ 4s + 2`; then `m` is even and `s + 1 ≤ m/2 ≤ 2s + 1`. Divide the inputs `1, …, m · ⌊n/m⌋` into `m` consecutive blocks of length `⌊n/m⌋`; the remaining fewer than `m` inputs are not used. For a set `S` of `m/2` blocks let `A_S` be the union of the blocks in `S`. Then `A_S` is a union of at most `m/2 ≤ 2s + 1` intervals and `|A_S| = (m/2) · ⌊n/m⌋ ≤ ⌊n/2⌋`. Give each output `j` the label `b(j)`, the block containing `π^{-1}(j)` (no label if `π^{-1}(j)` is unused), and let `Q_S` be the set of outputs whose label is in `S`; then `π^{-1}(Q_S) ⊆ A_S`.

Let `t = ⌊log₂(n/m) − log₂ log₂(n/m)⌋ − 4`. If `C` is large enough, the assumptions on `s` give `t ≥ c_1 · log₂(n/s) ≥ 1`, `t² ≤ m`, `t ≤ m/4` and `m · t ≤ n/4`. Call an output window `{j, …, j + t − 1}` good if all its elements have labels; fewer than `m` inputs are unused and the output of each of them lies in at most `t` windows, so at most `(m − 1) · t` of the `n − t + 1` windows are not good, and at least `n − m · t + 1 ≥ 3n/4` are good. Choose `S` uniformly at random among the sets of `m/2` blocks. A good window with `d ≤ t` distinct labels lies in `Q_S` with probability `Π_{i=0}^{d−1} (m/2 − i)/(m − i) ≥ 2^{−t} · e^{−2t²/m} ≥ 2^{−t} · e^{−2}`, using `(m/2 − i)/(m − i) = (1/2)(1 − i/(m − i))`, `i/(m − i) ≤ 2i/m ≤ 1/2`, and `1 − x ≥ e^{−2x}` for `0 ≤ x ≤ 1/2`. By the choice of `t`, `2^{−t} ≥ 16 · (m/n) · log₂(n/m)`. So the expected number of good windows contained in `Q_S` is at least `(3n/4) · 16 · (m/n) · log₂(n/m) · e^{−2} = (12/e²) · m · log₂(n/m) ≥ m · t`, and there is a set `S` for which at least `m · t` windows of length `t` are contained in `Q_S`.

Fix such an `S` and consider the maximal intervals (runs) of `Q_S`. A window of length `t` contained in `Q_S` lies in a run of length at least `t`, and a run of length `ℓ` contains at most `ℓ` such windows. If there are at least `m/2` runs of length at least `t`, the `m/2` longest runs have total size at least `(m/2) · t`. Otherwise all the windows lie in fewer than `m/2` runs, whose total size is at least the number of windows, `m · t`. In both cases the union `U` of the `m/2` longest runs is a union of at most `2s + 1` intervals with `π^{-1}(U) ⊆ A_S` and `|U| ≥ m · t/2 ≥ (s + 1) · c_1 · log₂(n/s)`. □

Consequently, for `C · (log₂ n)² ≤ s ≤ n/C` and every permutation `π`, the lower bound that Corollary 2.3 with windows of `⌊n/2⌋` placements can give is at most `n²/(2c · s · log₂(n/s))`. In this range the form `n²/s` of the conjecture cannot be obtained from Corollary 2.3 with such windows for any permutation, and random permutations reach the limit of this framework up to a constant factor. This is a statement about Corollary 2.3 (windows of a fixed number of placements together with Property Q); it does not restrict arguments that combine the window lemma with the order of the events inside a window or with the space used at each moment. For windows with `L ≥ ⌊n/2⌋` placements the same conclusion holds up to a factor 2: the quantity `W_L` defined like `W(π, s)` but with `|A| ≤ L` is at least `W(π, s)`, so the bound of Corollary 2.3 is at most `L · n/W_L ≤ n²/W(π, s)` for `L < n`, and it is 0 for `L ≥ n` (then `A = [n]` is allowed). The case of shorter windows has not been examined.

### 4.4 A remark on upper bounds for all permutations

For bit reversal there is a black-white strategy with time `O((n/s)² + n)` [LT82, Corollary 2.4.2]. Theorem 1 shows that such a strategy does not exist for all permutations: there is no constant `C_1` such that for all `n`, all `π ∈ S_n` and all `3 ≤ s ≤ n` the graph `Δ(n, π)` has a complete black-white pebbling in space `s` and time at most `C_1 · ((n/s)² + n)`; this holds in Version A and in Version B. Indeed, for `s = ⌊√n⌋` Theorem 1 gives time `Ω(n^{3/2}/log n)` for most permutations, while `(n/s)² + n = O(n)`. More generally the bound of Theorem 1 is asymptotically larger than `(n/s)² + n` when `(log n)^{1+ε} ≤ s` and `s = o(n)`; for `s` of order `n` both quantities are of order `n`.

## 5. Remarks and questions

1. The logarithmic factor. For a uniformly random permutation, is the minimum time of black-white pebblings in space `s` of order `n²/s`, as the conjecture of [LT82] would suggest, or is there a black-white strategy that saves a factor growing with `n/s`? By Section 4.3, Corollary 2.3 with windows of at least `⌊n/2⌋` placements cannot give the form `n²/s` when `C · (log₂ n)² ≤ s ≤ n/C`. An argument for `n²/s` would have to go beyond this, for example by using the order of the events inside a window or the space available at each moment. We have no such argument, and we have no strategy that saves a growing factor either.
2. Explicit permutations. Property Q is a pseudorandomness property of a permutation with respect to pairs of unions of intervals. Which explicit permutations satisfy `Q(π, s, ⌊n/2⌋, e_0)` with `e_0 = O(s log(en/s))`? For bit reversal Section 4.1 gives `e_0 = O(s²)`, and by the upper bound of [LT82, Corollary 2.4.2] and Corollary 2.3 no `e_0` of smaller order is admissible when `s ≤ ε√n` for a small constant `ε > 0` (for `s ≥ 3`, compare Corollary 2.3 with [LT82, Corollary 2.4.2] in space `s − 1` of Version B).
3. Limited independence. The union bound in Lemma 3.2 concerns the image of sets of size `e_0`. Can a uniformly random permutation be replaced by a permutation drawn from a small family with limited independence, as a step towards an explicit family? We have not examined this.
4. Cumulative space. Theorem 1 does not bound cumulative space. Is there a common strengthening of Theorem 1 and of the cumulative space bound `Ω(n²/s)` of [ARNV17, Theorem 8] for random permutation graphs?
5. Range of the limit. Proposition 4.3 is proved for `C · (log₂ n)² ≤ s ≤ n/C`. We have not determined `W(π, s)` for smaller `s`.
6. Other models. We have not examined whether the bound of Theorem 1 transfers to trade-offs between length and space in resolution through pebbling formulas, where time-space trade-offs for pebbling have been used before (see [Nor15]).

## 6. Formalization status

There is no Lean formalization; the proofs are on paper only. The script `verify.py` checks small instances and the arithmetic of the note (see the README); it does not check Theorem 1, which is asymptotic.

## References

- [ARNV17] J. Alwen, S. F. de Rezende, J. Nordström, M. Vinyals. Cumulative space in black-white pebbling and resolution. 8th Innovations in Theoretical Computer Science Conference (ITCS 2017), LIPIcs vol. 67, Article No. 38, 38:1–38:21. (Conference version.)
- [dR19] S. F. de Rezende. Lower bounds and trade-offs in proof complexity. PhD thesis, KTH Royal Institute of Technology, 2019.
- [LT82] T. Lengauer, R. E. Tarjan. Asymptotically tight bounds on time-space trade-offs in a pebble game. Journal of the ACM 29(4) (1982), 1087–1130.
- [Nor15] J. Nordström. New wine into old wineskins: a survey of some pebbling classics with supplemental results. Manuscript (draft of 25 March 2015).
- [Vin17] M. Vinyals. Space in proof complexity. PhD thesis, KTH Royal Institute of Technology, 2017.
