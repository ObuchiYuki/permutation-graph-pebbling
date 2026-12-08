#!/usr/bin/env python3
"""Standalone sanity checker for the note "An asymptotic time-space lower
bound for black-white pebbling of random permutation graphs" (PROOF.md).

Standard library only; exact integer / rational arithmetic wherever a
number of the note is checked (floating point is used only to print
ratios and to check inequalities with a wide margin, as marked).
Exit code 0 iff every check passes.

What this script does and does not do
-------------------------------------
Theorem 1 is an asymptotic statement about large n: at every size that
can be searched exhaustively its bound is below the elementary bound 2n
(PROOF.md, Remark 1.3).  So nothing here checks Theorem 1 itself.  The
script checks
  * the deterministic lemmas (Fact 2.1, Lemma 2.2, Corollary 2.3) on all
    permutations of small size, against exhaustive optimal black-white
    pebblings and against random legal move sequences;
  * the conventions of Section 1.2 (space 3 needed without sliding,
    space 2 enough with sliding, time >= 2n, the relation between the
    two versions, the one-directional relation to pebblings that end
    with a black pebble on the sink, and the example n = 6);
  * the counting lemma 3.1 and the definition and numerical values of
    e_0(n, s) in Lemma 3.2 and Remark 1.3 (exact integers);
  * elementary inequalities used in the proofs of Theorem 1 and of
    Propositions 4.1 and 4.3.

Usage:  python3 verify.py [--deep]
  default : about 30-60 seconds
  --deep  : about 13 minutes; adds all permutations of 5 elements in every space, all
            permutations of 6 elements in space 4, and a longer scan
            of e_0.
"""

import sys
import time
import random
import itertools
from collections import deque
from math import comb, log2, log, e as EULER, ceil, floor

RESULTS = []
DEEP = "--deep" in sys.argv


def report(name, ok, detail, t0):
    tag = "PASS" if ok else "FAIL"
    print("[%s] %s: %s (%.1fs)" % (tag, name, detail, time.time() - t0),
          flush=True)
    RESULTS.append(ok)


def cdiv(a, b):
    return -((-a) // b)


# ---------------------------------------------------------------------------
# Permutation graphs.  Vertex u_i (1 <= i <= n) is bit i-1, vertex w_j is
# bit n+j-1.  Edges u_i -> u_{i+1}, w_j -> w_{j+1}, u_i -> w_{pi(i)}.
# A permutation is a tuple p with p[i-1] = pi(i).
# ---------------------------------------------------------------------------

def preds_masks(p):
    n = len(p)
    inv = [0] * (n + 1)
    for i, v in enumerate(p, start=1):
        inv[v] = i
    pm = []
    for i in range(1, n + 1):
        pm.append(0 if i == 1 else 1 << (i - 2))
    for j in range(1, n + 1):
        m = 1 << (inv[j] - 1)
        if j >= 2:
            m |= 1 << (n + j - 2)
        pm.append(m)
    return pm


def popcount(x):
    return bin(x).count("1")


def solve(p, s, version="A", ending="empty", want_path=False):
    """Minimum number of time units of a complete pebbling of Delta(n, p)
    in space <= s.  Version A: time = placements.  Version B: time =
    placements + slides.  ending = "empty" (start and end empty, sink
    pebbled at least once) or "sinkblack" (end with exactly one black
    pebble on the sink).  0-1 BFS over (black, white, visited-sink).
    Returns (cost or None, path of states or None)."""
    n = len(p)
    V = 2 * n
    pm = preds_masks(p)
    sink = 1 << (V - 1)
    start = (0, 0, 0)
    dist = {start: 0}
    parent = {start: None}
    dq = deque([(0, start)])
    while dq:
        d, st = dq.popleft()
        if dist.get(st, 1 << 60) < d:
            continue
        b, w, f = st
        occ = b | w
        if ending == "empty" and occ == 0 and f:
            return d, (_path(parent, st) if want_path else None)
        if ending == "sinkblack" and b == sink and w == 0:
            return d, (_path(parent, st) if want_path else None)
        k = popcount(occ)
        moves = []
        for v in range(V):
            bit = 1 << v
            if occ & bit:
                if b & bit:
                    moves.append(((b & ~bit, w, f), 0))
                else:
                    if (pm[v] & occ) == pm[v]:
                        moves.append(((b, w & ~bit, f), 0))
                    if version == "B":
                        miss = pm[v] & ~occ
                        if miss and (miss & (miss - 1)) == 0:
                            moves.append(((b, (w & ~bit) | miss, f), 1))
            else:
                nf = f | (1 if bit == sink else 0)
                if k + 1 <= s:
                    if (pm[v] & occ) == pm[v]:
                        moves.append(((b | bit, w, nf), 1))
                    moves.append(((b, w | bit, nf), 1))
                if version == "B" and (pm[v] & occ) == pm[v]:
                    src = pm[v] & b
                    while src:
                        lo = src & -src
                        src ^= lo
                        moves.append((((b & ~lo) | bit, w, nf), 1))
        for nst, c in moves:
            nd = d + c
            if nd < dist.get(nst, 1 << 60):
                dist[nst] = nd
                parent[nst] = st
                if c == 0:
                    dq.appendleft((nd, nst))
                else:
                    dq.append((nd, nst))
    return None, None


def _path(parent, st):
    out = []
    while st is not None:
        out.append(st)
        st = parent[st]
    return out[::-1]


def runs(mask, n):
    """Number of maximal intervals of a subset of [n] given as a bitmask."""
    r = 0
    prev = 0
    for i in range(n):
        cur = (mask >> i) & 1
        if cur and not prev:
            r += 1
        prev = cur
    return r


# ---------------------------------------------------------------------------
# Window lemma on a move sequence given as a list of configurations.
# ---------------------------------------------------------------------------

def window_check(p, s, confs):
    """confs[t] = (black, white) after move t (confs[0] = initial).  Checks
    Lemma 2.2 (a)-(d) and the refined interval counts for every window
    (t1, t2].  Returns number of windows checked, or raises."""
    n = len(p)
    inv = [0] * (n + 1)
    for i, v in enumerate(p, start=1):
        inv[v] = i
    M = len(confs) - 1
    # classify moves
    info = []
    for t in range(1, M + 1):
        b0, w0 = confs[t - 1]
        b1, w1 = confs[t]
        placed = (b1 | w1) & ~(b0 | w0)       # newly occupied (placement or slide target)
        newblack = b1 & ~b0
        whiteremoved = w0 & ~w1
        info.append((placed, newblack, whiteremoved))
    count = 0
    inmask = (1 << n) - 1
    for t1 in range(0, M):
        A = 0
        E = 0
        L = 0
        b_init, w_init = confs[t1]
        occ1 = b_init | w_init
        P = occ1 & inmask
        for t2 in range(t1 + 1, M + 1):
            placed, nb, wr = info[t2 - 1]
            if placed:
                L += 1
            A |= placed & inmask
            E |= ((nb | wr) >> n) & inmask
            occ2 = confs[t2][0] | confs[t2][1]
            count += 1
            # (a)
            assert popcount(A) <= L, "(a)"
            ra, re_ = runs(A, n), runs(E, n)
            in1, in2 = popcount(occ1 & inmask), popcount(occ2 & inmask)
            out1, out2 = popcount(occ1 >> n), popcount(occ2 >> n)
            assert ra <= 1 + in1 + in2 and ra <= 2 * s + 1, "(b)"
            assert re_ <= 1 + out1 + out2 and re_ <= 2 * s + 1, "(c)"
            pre = 0
            for j in range(1, n + 1):
                if (E >> (j - 1)) & 1:
                    pre |= 1 << (inv[j] - 1)
            assert pre & ~(A | P) == 0, "(d)"
            assert popcount(P) <= s
    return count


def random_legal_sequence(p, s, steps, rng):
    """A random legal Version A sequence of moves with space <= s,
    starting from the empty configuration (not necessarily complete)."""
    n = len(p)
    V = 2 * n
    pm = preds_masks(p)
    b = w = 0
    confs = [(0, 0)]
    for _ in range(steps):
        occ = b | w
        k = popcount(occ)
        moves = []
        for v in range(V):
            bit = 1 << v
            if occ & bit:
                if b & bit:
                    moves.append((b & ~bit, w))
                elif (pm[v] & occ) == pm[v]:
                    moves.append((b, w & ~bit))
            elif k + 1 <= s:
                if (pm[v] & occ) == pm[v]:
                    moves.append((b | bit, w))
                    moves.append((b | bit, w))   # bias towards black
                moves.append((b, w | bit))
        if not moves:
            break
        b, w = rng.choice(moves)
        confs.append((b, w))
    return confs


# ---------------------------------------------------------------------------
# Property Q / W_L(pi, s) by brute force.
# ---------------------------------------------------------------------------

def W_L(p, s, L):
    """Largest |U| over unions U of <= 2s+1 intervals such that pi^{-1}(U)
    is contained in A u P with A a union of <= 2s+1 intervals, |A| <= L,
    |P| <= s.  (Q(pi, s, L, e0) holds iff e0 > W_L.)"""
    n = len(p)
    K = 2 * s + 1
    inv = [0] * (n + 1)
    for i, v in enumerate(p, start=1):
        inv[v] = i
    masks = [m for m in range(1 << n) if runs(m, n) <= K]
    As = [a for a in masks if popcount(a) <= L]
    best = 0
    for U in masks:
        c = popcount(U)
        if c <= best:
            continue
        X = 0
        for j in range(1, n + 1):
            if (U >> (j - 1)) & 1:
                X |= 1 << (inv[j] - 1)
        if any(popcount(X & ~a) <= s for a in As):
            best = c
    return best


# ---------------------------------------------------------------------------
# Section 1: exhaustive optimal pebblings on small permutation graphs.
# ---------------------------------------------------------------------------

def check_small_graphs():
    t0 = time.time()
    ok = True
    detail = []
    sizes = [(1, None), (2, None), (3, None), (4, None), (5, [3, 4])]
    if DEEP:
        sizes[-1] = (5, None)
    n_inst = 0
    table = {}
    for n, spaces in sizes:
        for p in itertools.permutations(range(1, n + 1)):
            sp = spaces if spaces is not None else list(range(2, 2 * n + 2))
            for s in sp:
                tA, path = solve(p, s, "A", want_path=True)
                n_inst += 1
                if s == 2:
                    ok &= (tA is None) or n == 1
                    # n = 1: the graph u_1 -> w_1 has indegree 1 only
                if tA is not None:
                    ok &= tA >= 2 * n
                    table.setdefault((n, s), []).append(tA)
                    # Fact 2.1 on an optimal pebbling
                    confs = [(st[0], st[1]) for st in path]
                    got = 0
                    events = 0
                    for t in range(1, len(confs)):
                        b0, w0 = confs[t - 1]
                        b1, w1 = confs[t]
                        got |= (b1 | w1) & ~(b0 | w0)
                        events |= ((b1 & ~b0) | (w0 & ~w1)) >> n
                    ok &= got == (1 << 2 * n) - 1
                    ok &= events == (1 << n) - 1
                    # Lemma 2.2 on all windows of this pebbling
                    window_check(p, s, confs)
                    # Corollary 2.3 against the exact optimum, all L
                    if n <= 5 and s <= n:
                        for L in range(1, tA + 2):
                            e0 = max(2, W_L(p, s, L) + 1)
                            ok &= tA >= L * (cdiv(n, e0 - 1) - 1)
                # Version B with space s vs Version A with space s+1
                tB, _ = solve(p, s, "B")
                tA1, _ = solve(p, s + 1, "A")
                if n >= 2 and s == 2:
                    ok &= tB is not None           # [LT82, Fact 2.2.1]
                if tB is not None:
                    ok &= tB >= 2 * n
                    ok &= tA1 is not None and tA1 <= tB
                # the Version A optimum is at most the black-only optimum
    for (n, s), v in sorted(table.items()):
        if n >= 4 and s <= n + 1:
            detail.append("n=%d s=%d max-min-time=%d" % (n, s, max(v)))
    report("small graphs (Fact 2.1, Lemma 2.2, Cor. 2.3, Sec. 1.2)", ok,
           "%d (perm, space) instances; %s" % (n_inst, "; ".join(detail)), t0)


def check_random_windows():
    t0 = time.time()
    rng = random.Random(20261208)
    total = 0
    reps = 400 if not DEEP else 3000
    for _ in range(reps):
        n = rng.randint(2, 7)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        s = rng.randint(2, n + 1)
        confs = random_legal_sequence(tuple(p), s, rng.randint(5, 40), rng)
        total += window_check(tuple(p), s, confs)
    report("Lemma 2.2 on random legal move sequences", True,
           "%d sequences, %d windows, no violation" % (reps, total), t0)


def check_power():
    """Detection power: the interval bound (2s+1) of Lemma 2.2 is attained
    or nearly attained, and dropping P from (d) fails, on random runs."""
    t0 = time.time()
    rng = random.Random(7)
    need_P = False
    tight = False
    for _ in range(300):
        n = rng.randint(3, 7)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        p = tuple(p)
        s = rng.randint(3, n + 1)
        confs = random_legal_sequence(p, s, 40, rng)
        inv = [0] * (n + 1)
        for i, v in enumerate(p, start=1):
            inv[v] = i
        inmask = (1 << n) - 1
        M = len(confs) - 1
        for t1 in range(M):
            A = E = 0
            for t2 in range(t1 + 1, M + 1):
                b0, w0 = confs[t2 - 1]
                b1, w1 = confs[t2]
                A |= ((b1 | w1) & ~(b0 | w0)) & inmask
                E |= (((b1 & ~b0) | (w0 & ~w1)) >> n) & inmask
                pre = 0
                for j in range(1, n + 1):
                    if (E >> (j - 1)) & 1:
                        pre |= 1 << (inv[j] - 1)
                if pre & ~A:
                    need_P = True
                if runs(E, n) >= 3 or runs(A, n) >= 3:
                    tight = True
    report("detection power of the window checks", need_P and tight,
           "the set P in (d) is needed: %s; windows with >= 3 intervals occur: %s"
           % (need_P, tight), t0)


def check_ladder_and_examples():
    t0 = time.time()
    ok = True
    notes = []
    # ladder pi(k) = n+1-k: Version A space 3, time 2n
    for n in range(2, 8):
        p = tuple(n + 1 - k for k in range(1, n + 1))
        t, _ = solve(p, 3, "A")
        ok &= t == 2 * n
        tb, _ = solve(p, 2, "B")
        ok &= tb is not None and tb <= 3 * n
    notes.append("ladder: min time 2n in space 3 (Version A), n=2..7")
    # Remark 1.2: black pebbling with time 2n in space n+1 (no sliding)
    rng = random.Random(3)
    for n in range(1, 8):
        for _ in range(20):
            p = list(range(1, n + 1))
            rng.shuffle(p)
            p = tuple(p)
            pm = preds_masks(p)
            inv = [0] * (n + 1)
            for i, v in enumerate(p, start=1):
                inv[v] = i
            b = 0
            mx = 0
            placements = 0
            for i in range(n):
                assert pm[i] & b == pm[i]
                b |= 1 << i
                placements += 1
                mx = max(mx, popcount(b))
            for j in range(1, n + 1):
                v = n + j - 1
                assert pm[v] & b == pm[v]
                b |= 1 << v
                placements += 1
                mx = max(mx, popcount(b))
                if j >= 2:
                    b &= ~(1 << (n + j - 2))
                b &= ~(1 << (inv[j] - 1))
            b &= ~(1 << (2 * n - 1))
            ok &= b == 0 and placements == 2 * n and mx == n + 1
    notes.append("Remark 1.2 strategy: time 2n, space n+1, legal")
    # Section 1.2, example: n = 6, space 4, pi = (2,1,6,3,5,4)
    p = (2, 1, 6, 3, 5, 4)
    t_empty, _ = solve(p, 4, "A", "empty")
    t_sink, _ = solve(p, 4, "A", "sinkblack")
    ok &= (t_empty, t_sink) == (12, 13)
    notes.append("n=6 example: %s and %s placements" % (t_empty, t_sink))
    # one direction always holds: empty-ending optimum <= sink-ending optimum
    rng = random.Random(11)
    for _ in range(40 if not DEEP else 200):
        n = rng.randint(2, 6)
        p = list(range(1, n + 1))
        rng.shuffle(p)
        s = rng.randint(3, min(5, n + 1))
        a, _ = solve(tuple(p), s, "A", "empty")
        b2, _ = solve(tuple(p), s, "A", "sinkblack")
        ok &= (a is None and b2 is None) or (a is not None and b2 is not None and a <= b2)
    notes.append("one-directional relation on random instances")
    report("ladder, Remark 1.2, Section 1.2 example", ok, "; ".join(notes), t0)


def check_n6_space4_deep():
    if not DEEP:
        return
    t0 = time.time()
    diff = []
    for p in itertools.permutations(range(1, 7)):
        a, _ = solve(p, 4, "A", "empty")
        b2, _ = solve(p, 4, "A", "sinkblack")
        if a != b2:
            diff.append(p)
            if not (a is not None and b2 == a + 1):
                report("n=6 space 4, all permutations", False, str(p), t0)
                return
    report("n=6 space 4, all permutations (--deep)", len(diff) == 9,
           "%d permutations where the two endings differ (by exactly 1)"
           % len(diff), t0)


# ---------------------------------------------------------------------------
# Section 2: Lemma 3.1 and Lemma 3.2 (e_0), Remark 1.3.
# ---------------------------------------------------------------------------

def N_K(n, K):
    return sum(comb(n + 1, 2 * k) for k in range(K + 1))


def check_lemma31():
    t0 = time.time()
    ok = True
    for n in range(0, 13):
        cnt = {}
        for m in range(1 << n):
            r = runs(m, n)
            cnt[r] = cnt.get(r, 0) + 1
        acc = 0
        for K in range(0, n + 2):
            acc += cnt.get(K, 0)
            ok &= acc == N_K(n, K)
    report("Lemma 3.1 (unions of <= K intervals)", ok,
           "exact count for n <= 12, all K", t0)


def e0_exact(n, s):
    """e_0(n, s) of Lemma 3.2 = least integer e with
    e*log2(4/3) >= 2 log2 N(K) + log2 sum_{i<=s} C(n,i) + 2 log2 n,
    i.e. 4^e >= 3^e * N(K)^2 * S * n^2 (exact integers)."""
    K = 2 * s + 1
    X = N_K(n, K) ** 2 * sum(comb(n, i) for i in range(s + 1)) * n * n
    e = max(0, int(log2(X) / log2(4 / 3)) - 3)
    while 4 ** e < 3 ** e * X:
        e += 1
    while e > 0 and 4 ** (e - 1) >= 3 ** (e - 1) * X:
        e -= 1
    return e


def explicit(n, s):
    e0 = e0_exact(n, s)
    if e0 - 1 >= n:
        return e0, 0
    return e0, (n // 2) * (cdiv(n, e0 - 1) - 1)


def f(n, s):
    return s * log2(EULER * n / s)


def check_lemma32():
    t0 = time.time()
    ok = True
    worst = 0.0
    ns = [8, 9, 16, 33, 100, 257, 1000]
    for n in ns:
        for s in range(2, (n - 1) // 4 + 1):
            e0 = e0_exact(n, s)
            ok &= e0 >= 2
            # e0 <= C f(s) + C log2 n with C = 27 (float; margin checked)
            r = e0 / (27 * f(n, s) + 27 * log2(n))
            worst = max(worst, r)
            # the union bound: N(K)^2 * S * (3/4)^e0 <= n^-2, exactly
            K = 2 * s + 1
            X = N_K(n, K) ** 2 * sum(comb(n, i) for i in range(s + 1))
            ok &= X * 3 ** e0 * n * n <= 4 ** e0
            # elementary estimates in the proof of Lemma 3.2
            ok &= log2(N_K(n, K)) <= (4 * s + 2) * log2(EULER * n / (2 * s)) + 1e-9
            ok &= log2(sum(comb(n, i) for i in range(s + 1))) <= s * log2(EULER * n / s) + 1e-9
    ok &= worst < 0.8
    report("Lemma 3.2 (e_0 exact, union bound, C = 27)", ok,
           "n in %s, all 2 <= s <= (n-1)/4; max e0/(27 f + 27 log2 n) = %.3f"
           % (ns, worst), t0)


def check_remark13():
    t0 = time.time()
    ok = True
    lines = []
    samples = [(2 ** 14, [2, 3, 8, 32]), (2 ** 17, [2, 3, 8, 32, 128])]
    r1 = []
    r2 = []
    for n, ss in samples:
        for s in ss:
            e0, val = explicit(n, s)
            a = e0 / f(n, s)
            b = val / (n * n / f(n, s))
            r1.append(a)
            r2.append(b)
            lines.append("n=2^%d s=%d e0=%d ratio=%.2f factor=%.4f"
                         % (n.bit_length() - 1, s, e0, a, b))
    ok &= all(18 <= a <= 26 for a in r1)
    ok &= all(0.019 <= b <= 0.025 for b in r2)
    # two further values quoted in Remark 1.3
    e0, val = explicit(2 ** 14, 64)
    ok &= abs(e0 / f(2 ** 14, 64) - 17.7) < 0.05
    ok &= abs(val / (2 ** 28 / f(2 ** 14, 64)) - 0.018) < 0.001
    e0, val = explicit(2 ** 17, 123)
    ok &= abs(val / (2 ** 34 / f(2 ** 17, 123)) - 0.027) < 0.001
    # where the explicit expression exceeds 2n.  e_0(n, s) is
    # nondecreasing in s (both sums grow), so the expression is
    # nonincreasing in s and it suffices to locate the threshold.
    thr = {}
    for n in [2 ** 10, 2 ** 14, 2 ** 17]:
        last = 1
        s = 2
        while s <= (n - 1) // 4:
            _, val = explicit(n, s)
            if val > 2 * n:
                last = s
                s += 1
            else:
                break
        thr[n] = last
        # monotonicity of e_0 on the scanned range plus one step
        prev = 0
        for t in range(2, min(last + 3, (n - 1) // 4 + 1)):
            e = e0_exact(n, t)
            ok &= e >= prev
            prev = e
    ok &= thr == {2 ** 10: 1, 2 ** 14: 14, 2 ** 17: 123}
    lines.append("expression > 2n exactly for s <= %s (n = 2^10, 2^14, 2^17; 1 = none)"
                 % [thr[k] for k in sorted(thr)])
    report("Remark 1.3 numerical values", ok, "; ".join(lines), t0)


def check_monotone_e0_deep():
    if not DEEP:
        return
    t0 = time.time()
    ok = True
    for n in [2 ** 10, 2 ** 12]:
        prev = 0
        for s in range(2, (n - 1) // 4 + 1):
            e = e0_exact(n, s)
            ok &= e >= prev
            prev = e
    report("e_0 nondecreasing in s on the full range (--deep)", ok,
           "n = 2^10, 2^12", t0)


# ---------------------------------------------------------------------------
# Section 3: inequalities in the proofs.
# ---------------------------------------------------------------------------

def check_theorem1_arith():
    t0 = time.time()
    ok = True
    C = 27
    # c = 1/(24C); 49/(256C) >= c; 24C*c = 1; 5c < 2
    from fractions import Fraction as Fr
    c = Fr(1, 24 * C)
    ok &= Fr(49, 256 * C) >= c and 24 * C * c == 1 and 5 * c < 2
    # (7n/16)(7n/8) = (49/128) n^2 ; floor(n/2) >= 7n/16 for n >= 8
    ok &= all(Fr(n // 2) >= Fr(7 * n, 16) for n in range(8, 5000))
    ok &= all(Fr(n, e) - 1 >= Fr(7 * n, 8 * e)
              for n in range(8, 300) for e in range(1, n // 8 + 1))
    # f increasing on [1, n]; f(2) >= max(2, log2 n); f(3s/2) <= 1.5 f(s)
    for n in [3, 8, 50, 1000, 10 ** 6]:
        prev = 0
        for s in range(1, min(n, 3000) + 1):
            v = f(n, s)
            ok &= v >= prev - 1e-9
            prev = v
        ok &= f(n, 2) >= max(2, log2(n)) - 1e-9
        for s in range(2, min(n // 2, 3000) + 1):
            ok &= f(n, 1.5 * s) <= 1.5 * f(n, s) + 1e-9
        ok &= f(n, n / 2) > n
    # n < 8: c n^2 / 2 < 2n ; Case 2: 4c n^2/(n-1) <= 5cn for n >= 8
    ok &= all(c * n * n / 2 < 2 * n for n in range(2, 8))
    ok &= all(4 * c * n * n / (n - 1) <= 5 * c * n for n in range(8, 2000))
    # Remark 1.2: floor(e n) >= n+1 and 0 < ln(en/s) < 1/s at s = floor(en)
    for n in range(1, 20000):
        s = floor(EULER * n)
        ok &= s >= n + 1
        x = 1 + log(n) - log(s)
        ok &= 0 < x < 1 / s
    report("arithmetic in the proof of Theorem 1 and Remark 1.2", ok,
           "constants c = 1/(24C), C = 27; elementary inequalities", t0)


def rev(x, m):
    r = 0
    for _ in range(m):
        r = (r << 1) | (x & 1)
        x >>= 1
    return r


def check_bitrev():
    t0 = time.time()
    ok = True
    for m in range(1, 13):
        n = 1 << m
        pi = [rev(x, m) for x in range(n)]
        inv = [0] * n
        for x, y in enumerate(pi):
            inv[y] = x
        for r in range(0, m + 1):
            g = n >> r
            for q in range(g):
                pre = sorted(inv[q * (1 << r) + t] for t in range(1 << r))
                expect = sorted(rev(t, r) * g + rev(q, m - r)
                                for t in range(1 << r))
                ok &= pre == expect
                ok &= all(pre[i + 1] - pre[i] == g for i in range(len(pre) - 1))
    # every interval of length >= 2^{r+1} contains an aligned interval of length 2^r
    for r in range(0, 7):
        a = 1 << r
        for start in range(0, 600):
            st = cdiv(start, a) * a
            ok &= st + a <= start + 2 * a
    # (2^r - 3s - 1) g + 1 > 5n/8 when 8s + 8 <= 2^r, for g = n/2^r
    for s in range(1, 300):
        for r in range(1, 20):
            if 8 * s + 8 <= (1 << r) < 16 * s + 16:
                ok &= 8 * ((1 << r) - 3 * s - 1) > 5 * (1 << r)
    # Prop 4.1 constants: e0 <= 64(s+1)^2; e0 <= n/2 when 128(s+1)^2 <= n;
    # n^2/s^2 < 512 n when 128(s+1)^2 > n
    for s in range(1, 400):
        e0 = (2 * s + 1) * 32 * (s + 1)
        ok &= e0 <= 64 * (s + 1) ** 2
        for n in [128 * (s + 1) ** 2 - 1, 128 * (s + 1) ** 2]:
            if 128 * (s + 1) ** 2 <= n:
                ok &= e0 <= n // 2
            else:
                ok &= n * n < 512 * n * s * s
    # brute-force W for small bit-reversal graphs (informational)
    info = []
    for m, s in ([(3, 1), (4, 1)] if DEEP else [(3, 1)]):
        n = 1 << m
        p = tuple(rev(x, m) + 1 for x in range(n))
        info.append("W(rev_%d, %d)=%d" % (m, s, W_L(p, s, n // 2)))
    report("bit reversal (Proposition 4.1)", ok,
           "preimages of aligned intervals are progressions (m <= 12); %s"
           % ", ".join(info), t0)


def check_prop43():
    t0 = time.time()
    ok = True
    rng = random.Random(5)
    trials = 0
    for _ in range(1500):
        n = rng.randint(4, 60)
        m = 2 ** rng.randint(1, 4)
        if m > n:
            continue
        t = rng.randint(1, max(1, n // 4))
        p = list(range(1, n + 1))
        rng.shuffle(p)
        blk = n // m
        used = m * blk
        inv = [0] * (n + 1)
        for i, v in enumerate(p, start=1):
            inv[v] = i
        lab = [inv[j] <= used for j in range(1, n + 1)]
        windows = n - t + 1
        if windows <= 0:
            continue
        good = sum(all(lab[j:j + t]) for j in range(windows))
        bad = windows - good
        ok &= bad <= (m - 1) * t
        ok &= good >= n - m * t + 1
        trials += 1
    # product bound: prod_{i<d} (m/2-i)/(m-i) >= 2^-t e^-2 for d <= t,
    # t^2 <= m, t <= m/4 (exact rationals vs. a float bound with margin)
    from fractions import Fraction as Fr
    for k in range(2, 13):
        m = 1 << k
        for t in range(1, m // 4 + 1):
            if t * t > m:
                break
            prod = Fr(1)
            for i in range(t):
                prod *= Fr(m // 2 - i, m - i)
            ok &= float(prod) >= 2.0 ** (-t) * EULER ** (-2.0) * (1 - 1e-12)
    # choice of t: 2^-t >= 16 (m/n) log2(n/m)
    for n in [10 ** 4, 10 ** 5, 10 ** 6, 10 ** 8]:
        for k in range(2, 20):
            m = 1 << k
            if m * 64 > n:
                break
            x = log2(n / m)
            t = floor(x - log2(x)) - 4
            if t >= 1:
                ok &= 2.0 ** (-t) >= 16 * (m / n) * x * (1 - 1e-12)
    ok &= 12 / EULER ** 2 >= 1.0   # (12/e^2) m log2(n/m) >= m t
    report("counting steps of Proposition 4.3", ok,
           "%d random instances of the good-window count; product and t bounds"
           % trials, t0)


def main():
    t_all = time.time()
    print("verify.py: sanity checks for the permutation-graph pebbling note")
    print("(small instances and arithmetic only; Theorem 1 is asymptotic)\n")
    check_lemma31()
    check_lemma32()
    check_remark13()
    check_monotone_e0_deep()
    check_theorem1_arith()
    check_bitrev()
    check_prop43()
    check_ladder_and_examples()
    check_random_windows()
    check_power()
    check_small_graphs()
    check_n6_space4_deep()
    n_fail = RESULTS.count(False)
    print("\n%d checks, %d failed, %.1fs" % (len(RESULTS), n_fail,
                                            time.time() - t_all))
    sys.exit(0 if n_fail == 0 else 1)


if __name__ == "__main__":
    try:
        main()
    except AssertionError as ex:
        print("[FAIL] assertion: %s" % ex)
        sys.exit(1)
