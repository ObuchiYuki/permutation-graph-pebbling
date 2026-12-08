# Statements and check levels

Check levels are written "same-family k / cross-family m". They count independent checks by AI agents:
- same-family means agents built on the same model family as the agent that derived the statement (Claude by Anthropic);
- cross-family means an agent built on a different model family (Gemini by Google).

"Text check" means a check of the English text of the note (PROOF.md), done after the checks of the statements. No human expert has reviewed any of the statements. There is no Lean formalization.

Model for every statement: the permutation graph Δ(n, π) and complete sequential black-white pebblings, Version A (no sliding; time = placements) or Version B (sliding; time = placements and slides), as defined in PROOF.md, Section 1.2.

| # | Statement (PROOF.md) | Hypotheses | Check level | Computation |
|---|---|---|---|---|
| T1 | Theorem 1: time ≥ max(c·n²/(s·log₂(en/s)), 2n) in Version A; c′ = (2/3)c in Version B | π uniform on S_n, n ≥ 2; one event of probability 1 − O(1/n) for all 2 ≤ s ≤ n and all pebblings | same 2 / cross 1; text check same 1 / cross 1. The cross-family check found that the upper limit s ≤ n is necessary (Remark 1.2); the statement includes it | Not testable at computable sizes (Remark 1.3) |
| F2.1 | Fact 2.1: every vertex is pebbled, every output has an event | complete pebbling | same 2 / cross 1; text check same 1 / cross 1 | `verify.py`: on all optimal pebblings found (n ≤ 5) |
| L2.2 | Lemma 2.2 (window lemma), (a)–(d) and the refined interval count | any legal Version A move sequence with space ≤ s, any window with ≤ L placements | same 2 / cross 1, each with independent implementations (no violation; violations when hypotheses are dropped); text check same 1 / cross 1 | `verify.py`: all windows of optimal pebblings and of random legal sequences |
| C2.3 | Corollary 2.3: time ≥ L·(⌈n/(e_0 − 1)⌉ − 1) | Q(π, s, L, e_0), e_0 ≥ 2, Version A, space ≤ s | same 2 / cross 1; text check same 1 / cross 1. One check states a version with an extra + 1; the note uses the weaker form | `verify.py`: against exhaustive optima, n ≤ 5, all L |
| L3.1 | Lemma 3.1: number of unions of ≤ K intervals | — | same 2 / cross 1 | `verify.py`: exact count, n ≤ 12 |
| L3.2 | Lemma 3.2: Q fails with probability ≤ n^{−2}; e_0 ≥ 2; e_0 ≤ C·s·log₂(en/s) + C·log₂ n with C = 27 | n ≥ 8, 2 ≤ s ≤ (n − 1)/4, L = ⌊n/2⌋ | same 2 / cross 1 (reading of the proof and numerical evaluation of the formulas); text check same 1 / cross 1 | `verify.py`: e_0 exact; union-bound inequality; C = 27 on a range |
| R1.2 | Remark 1.2: the limit s ≤ n cannot be dropped | — | cross 1 (found it); text check same 1 / cross 1 | `verify.py`: the strategy with time 2n in space n + 1 |
| R1.3 | Remark 1.3: numerical values of the explicit bound | as stated | same 1 (two evaluations) / cross 1 (independent evaluation) | `verify.py`: all values |
| S1.2 | Section 1.2: relations between the versions and to pebblings that end with a black pebble on the sink (one direction only; example n = 6, space 4) | as stated | text check cross 1 (found that only one direction holds, with the example); the final wording was not checked again; the example was reproduced by an independent exhaustive search | `verify.py`: the example; the one-directional relation on random instances; `--deep`: all permutations of 6 elements in space 4 |
| P4.1 | Proposition 4.1: bit reversal, Ω(n²/s² + n) | n = 2^m, 2 ≤ s ≤ n; the explicit form for 8s + 8 ≤ n | same 1 / cross 1, up to the form of the bound; text check same 1 / cross 1. The split of the statement into two sentences was not checked again | `verify.py`: structural facts and constants |
| P4.2 | Proposition 4.2 (proof sketched): k layers, time ≥ n^k/(C_0·s·log₂(en/s))^{k−1} | fixed k ≥ 2; each layer uniform on S_n (no independence needed); s·log₂(en/s) ≤ c_0·n; probability 1 − O(k/n) | same 1 / cross 1: the recursion in its form; the same-family check covered the constant step only in form; dependence of the constants on k not worked out | none |
| P4.3 | Proposition 4.3: W(π, s) ≥ c·s·log₂(n/s) for every π | C·(log₂ n)² ≤ s ≤ n/C | same 1 / cross 1; text check same 1 / cross 1. The counting of bad windows was corrected after the cross-family text check; the corrected sentence was not checked again. The consequence is stated only for windows of at least ⌊n/2⌋ placements | `verify.py`: the counting steps on random instances |
| S4.4 | Section 4.4: no strategy of time C_1·((n/s)² + n) for all permutations | Versions A and B, 3 ≤ s ≤ n | same 1 / cross 1, with the range as stated (the bound exceeds (n/s)² + n when (log n)^{1+ε} ≤ s and s = o(n)) | none |

Statements deliberately not made are listed in PROOF.md, Remark 1.6, and in the README under "What is not claimed".
