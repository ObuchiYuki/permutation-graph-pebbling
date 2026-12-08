# An Asymptotic Time–Space Lower Bound for Black-White Pebbling of Random Permutation Graphs (a Logarithmic Factor Remains; the Lengauer–Tarjan Conjecture Itself Remains Open)

**For a uniformly random permutation π of n elements, with probability 1 − O(1/n), every complete sequential black-white pebbling of the permutation graph of π in space at most s takes time at least max(c·n²/(s·log₂(en/s)), 2n), for all 2 ≤ s ≤ n simultaneously (c > 0 an absolute constant). This is an asymptotic statement; it differs from the form n²/s of the Lengauer–Tarjan conjecture by a logarithmic factor, and the conjecture itself remains open.**

[![verify](https://github.com/ObuchiYuki/permutation-graph-pebbling/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/permutation-graph-pebbling/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24970479.svg)](https://doi.org/10.5281/zenodo.24970479)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24970479](https://doi.org/10.5281/zenodo.24970479) (all versions)  
**Status:** research note (not peer-reviewed). The proofs are on paper only ([PROOF.md](PROOF.md)); there is no Lean formalization. A standard-library script ([verify.py](verify.py)) checks small instances and the arithmetic of the note.

## The model

A **permutation graph** Δ(n, π) on n elements ([Lengauer–Tarjan 1982, Definition 2.1.1]) has an input path u_1 → … → u_n, an output path w_1 → … → w_n, and cross edges u_i → w_{π(i)}. It has 2n vertices and maximum indegree 2; the sink is w_n.

A **complete sequential black-white pebbling** starts and ends with no pebbles on the graph and places a pebble on the sink at least once. A black pebble may be placed on a vertex whose predecessors all carry pebbles; a white pebble may be placed anywhere and removed from a vertex whose predecessors all carry pebbles; black pebbles may be removed at any time. The space is the maximum number of pebbles on the graph, and the time is the number of placements.

- **Version A** (no sliding): the four moves above, as in Nordström's survey draft and in Alwen–de Rezende–Nordström–Vinyals (ITCS 2017). Those sources count every move as time; for a complete pebbling that is exactly twice the number of placements.
- **Version B** (with sliding, the version of Lengauer–Tarjan): in addition, black pebbles may slide forward and white pebbles backward; time counts placements and slides.

PROOF.md, Section 1.2, states the conventions precisely and relates them to the literature.

## Result

**Theorem 1.** There is an absolute constant c > 0 such that the following holds for all integers n ≥ 2. Let π be chosen uniformly at random from S_n. With probability 1 − O(1/n), for all integers s with 2 ≤ s ≤ n and all complete sequential black-white pebblings P of Δ(n, π):

- (Version A) if space(P) ≤ s, then time(P) ≥ max(c·n²/(s·log₂(en/s)), 2n);
- (Version B) if space_LT(P) ≤ s, then time_LT(P) ≥ max(c′·n²/(s·log₂(en/s)), 2n), with c′ = (2/3)c.

The restriction s ≤ n is part of the statement and cannot be dropped: at s = ⌊en⌋ a bound of this form would be false for every permutation (Remark 1.2).

Further statements (PROOF.md, Section 4):

| Statement | Content |
| :--- | :--- |
| Lemma 2.2 (window lemma) | In a window of at most L placements, the input vertices that receive a placement and the output vertices that are verified each form a union of at most 2s + 1 intervals, and the predecessors of the verified outputs lie in the former set plus at most s further vertices |
| Corollary 2.3 | A pseudorandomness property Q of π with respect to pairs of unions of intervals gives time ≥ L·(⌈n/(e_0 − 1)⌉ − 1) |
| Proposition 4.1 | The same framework re-derives the form n²/s² for the bit-reversal permutation (with a worse constant than Lengauer–Tarjan) |
| Proposition 4.2 (proof sketched) | For each fixed k, permutation graphs with k layers of uniformly random permutations: time ≥ n^k/(C_0·s·log₂(en/s))^{k−1} when s·log₂(en/s) ≤ c_0·n; constants not tracked, their dependence on k not worked out |
| Proposition 4.3 (a limit of the method) | For C·(log₂ n)² ≤ s ≤ n/C and every permutation, Corollary 2.3 with windows of at least ⌊n/2⌋ placements cannot give the form n²/s |

## Where this sits

- **Upper bound.** Every permutation graph has a black pebbling with T ≤ N²/(S − 1) + N [LT82, Lemma 2.2.2]. Together with Theorem 1, for a uniformly random permutation white pebbles save at most a factor of order log₂(en/s) over this black strategy, with high probability.
- **Bit reversal.** With black and white pebbles the bit-reversal graph has a trade-off of the form T = Θ(N²/S² + N) [LT82, Corollary 2.4.2 and Theorem 2.4.3].
- **The conjecture.** Lengauer and Tarjan conjectured that there are permutations for which the black-white trade-off has the same form as the black one, ST = Θ(N²) [LT82, end of Section 2.4]. This is Open Problem 4 in Nordström's survey draft, which adds that a result for a random permutation, although non-constructive, would be interesting.
- **Random permutation graphs.** Alwen, de Rezende, Nordström and Vinyals [ARNV17, Theorem 8] proved that any pebbling in maximal space s has cumulative space Ω(n²/s), which gives time of order at least n²/s².
- **This note.** Theorem 1 is larger than the form n²/s² when s grows faster than log n. It gives nothing new for s = O(log n), in particular for constant space, where the n²/s² form is stronger.

**The conjecture itself remains open.** Theorem 1 differs from the form n²/s by the factor log₂(en/s) and a constant, it is about a random permutation (non-constructive), and it gives no explicit family. Proposition 4.3 shows that, for C·(log₂ n)² ≤ s ≤ n/C, the framework used here (Corollary 2.3 with windows of at least ⌊n/2⌋ placements) cannot remove the logarithmic factor.

**The statement is asymptotic.** No attempt was made to optimize the constant. The proof constants are C = 27 and c = 1/(24C); evaluated numerically, the explicit bound of the proof is about 0.02·n²/(s·log₂(en/s)) in the tabulated range. It exceeds the elementary bound 2n only when s·log₂(en/s) is below about n/100: for n = 2^10 for no s, for n = 2^14 exactly when 2 ≤ s ≤ 14, and for n = 2^17 exactly when 2 ≤ s ≤ 123 (Remark 1.3). Theorem 1 is not a numerical bound for small n.

## What is not claimed

- The conjecture of Lengauer–Tarjan and Open Problem 4 are not decided.
- Nothing is claimed for explicit permutations (beyond re-deriving the known form for bit reversal).
- Nothing is claimed for s = O(log n) beyond the known n²/s² form.
- Nothing is claimed for pebblings that may end with white pebbles on the graph (there the statement is false), for parallel pebbling, or for reversible pebbling.
- Theorem 1 bounds time, not cumulative space; it does not strengthen the cumulative-space bound Ω(n²/s) of [ARNV17].
- Nothing is claimed about upper bounds for random permutations.
- Proposition 4.3 concerns Corollary 2.3 with windows of at least ⌊n/2⌋ placements; it is not a limit for every argument that uses the window lemma, and shorter windows have not been examined.
- The distribution: Theorem 1 is about the uniform distribution on S_n. The full versions of [ARNV17] (the theses of Vinyals and of de Rezende) define random permutation graphs through a different construction and state that it is equivalent to the uniform distribution; we have not verified that equivalence (Remark 1.5).

## The idea

The proof is elementary. Cut the pebbling into time windows with ⌊n/2⌋ placements each. In each window, the pebbles of the two boundary configurations bound the number of intervals touched on the input path and on the output path (window lemma). For a uniformly random permutation, a union bound over pairs of unions of intervals shows that a window can verify only O(s·log(en/s)) output vertices. Since every output vertex must be verified at some time, there are many windows. The counting is a variant of the interval counting of [LT82, Theorems 2.3.2 and 2.4.3], applied to windows of a fixed number of placements.

## Literature search and novelty

In the literature that we have seen, we found no lower bound on the time of black-white pebblings of permutation graphs of a larger form than n²/s², for random permutations or for any other family. The search covered [LT82], Nordström's survey draft, [ARNV17] and the two theses that contain its full version, the citation lists of [LT82] and of [ARNV17], and keyword searches for both open and resolved forms of the question. A broader search of the literature after 2017 (lecture notes, authors' pages, recent short notes) has not been completed. Because the proof is short, the risk that the bound has appeared somewhere we did not look is higher than usual. We make no claim of priority.

## Verification

**How it was checked.**

- The derivations were developed with AI assistance (Claude by Anthropic).
- The statement and every step of the proof of Theorem 1 were checked from scratch by AI agents of the same model family (two independent checks) and of a different family (Gemini by Google, one check). The cross-family check found that the upper limit s ≤ n had been left out of an earlier wording of the theorem; the statement here includes it. No error was found in the proofs.
- The English text of the note was then checked once more by each family. Neither found an error in the proof of Theorem 1. Their corrections, all outside the statement and proof of Theorem 1, are included. The final wording of the last corrections (two sentences in Section 1.2 and in the proof of Proposition 4.3, the split statement of Proposition 4.1, and a parenthesis in Question 2 of Section 5) has not been checked again; the example in Section 1.2 was reproduced by an independent exhaustive search, and `verify.py` reproduces it as well.
- Proposition 4.1 was checked by both families up to the form of the bound. Proposition 4.2 is a sketch: both families checked the recursion in its form, and the dependence of the constants on k was not worked out. Proposition 4.3 was checked by both families for windows of ⌊n/2⌋ placements; the extension to windows of at least ⌊n/2⌋ placements was checked in the text checks.
- The probabilistic part (Lemma 3.2) was checked by reading the proof and by evaluating the formulas; it cannot be tested directly at sizes that can be computed.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.

[STATEMENTS.md](STATEMENTS.md) lists every statement with its hypotheses and check level.

**There is no Lean formalization; the proofs are on paper only.**

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+) and exact integer arithmetic for the numbers it checks. It does **not** check Theorem 1, which is asymptotic: at every size that can be searched its bound is below 2n. It checks:

- exhaustive optimal black-white pebblings (minimum number of placements, by a 0-1 breadth-first search over configurations) of every permutation graph with n ≤ 4 in every space, and with n = 5 in spaces 3 and 4: time ≥ 2n, no complete Version A pebbling in space 2, Version B pebblings in space 2 exist, the relation between Version B in space s and Version A in space s + 1;
- Fact 2.1 and the window lemma (Lemma 2.2, including the refined interval counts) on all windows of these optimal pebblings and of random legal move sequences, with a detection-power check;
- Corollary 2.3 against the exhaustive optimum, with Property Q decided by brute force, for every window length L;
- the ladder (time 2n in space 3), the strategy of Remark 1.2, and the example of Section 1.2 (n = 6, space 4, π = (2, 1, 6, 3, 5, 4): 12 placements for complete pebblings, 13 for pebblings that end with a black pebble on the sink);
- Lemma 3.1 by exact counting; e_0(n, s) of Lemma 3.2 computed exactly, the union-bound inequality, and the constant C = 27 on a range of n and s;
- all numbers of Remark 1.3;
- the elementary inequalities in the proofs of Theorem 1 and of Propositions 4.1 and 4.3.

```sh
python3 verify.py          # about 30 seconds
python3 verify.py --deep   # about 13 minutes; adds n = 5 in every space and all permutations of 6 elements in space 4
```

## References

- [ARNV17] J. Alwen, S. F. de Rezende, J. Nordström, M. Vinyals. Cumulative space in black-white pebbling and resolution. ITCS 2017, LIPIcs vol. 67, 38:1–38:21.
- [dR19] S. F. de Rezende. Lower bounds and trade-offs in proof complexity. PhD thesis, KTH Royal Institute of Technology, 2019.
- [LT82] T. Lengauer, R. E. Tarjan. Asymptotically tight bounds on time-space trade-offs in a pebble game. Journal of the ACM 29(4) (1982), 1087–1130.
- [Nor15] J. Nordström. New wine into old wineskins: a survey of some pebbling classics with supplemental results. Manuscript (draft of 25 March 2015).
- [Vin17] M. Vinyals. Space in proof complexity. PhD thesis, KTH Royal Institute of Technology, 2017.

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *An Asymptotic Time–Space Lower Bound for Black-White Pebbling of Random Permutation Graphs (a Logarithmic Factor Remains; the Lengauer–Tarjan Conjecture Itself Remains Open).* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24970479. https://github.com/ObuchiYuki/permutation-graph-pebbling

## Acknowledgments

The argument was found, and its proofs, the text and the verifier were drafted and checked, with the help of AI assistants: Claude by Anthropic, and Gemini by Google for the cross-family checks. No human has reviewed the mathematics.

## License

Code (`verify.py`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
