"""Small-case check of the prefix theorem for promotion digraphs. Plain Python, no packages, under two minutes.

    python check.py            (or: python check.py 8   to stop at 8 labels)

A filling is a tuple of rows with labels 1..q, increasing along rows and down columns; labels may be unused.
Step a (a = 1..q): erase a, then slide a+1, ..., q, 1, ..., a-1: all dots next to the label b and all b next to a
dot change places at once; at the end the dots become a. S_i(a) = labels that move from row i+1 up to row i.

THEOREM. Let r >= 2, let T be r x c and T' be r x c'. If S_i(a) agree for all i and a = 1..n, then every label
d <= n occurs in both or in neither and lies in the same rows; the same holds for d = n+1 if n+1 occurs in both
(or in neither).  THEOREM A (sharper at n+1): if d <= n+1 is in row i of T and not in row i of T', then i = 1 and
d does not occur in T' at all.
"""
import sys, time
from collections import defaultdict
from itertools import product

# ---------- the definitions, literally ----------
def step_literal(T, q, a):
    r, c = len(T), len(T[0])
    B = {(i, j): (None if T[i][j] == a else T[i][j]) for i in range(r) for j in range(c)}   # None = dot
    near = {(i, j): [p for p in ((i, j+1), (i, j-1), (i+1, j), (i-1, j)) if p in B] for (i, j) in B}
    S = [set() for _ in range(r - 1)]
    for k in range(1, q):
        b = (a + k - 1) % q + 1
        for i in range(r - 1):
            if any(B[i, j] is None and B[i+1, j] == b for j in range(c)): S[i].add(b)
        new = dict(B)
        for p in B:
            if B[p] is None and any(B[s] == b for s in near[p]): new[p] = b
            elif B[p] == b and any(B[s] is None for s in near[p]): new[p] = None
        B = new
    return tuple(tuple(a if B[i, j] is None else B[i, j] for j in range(c)) for i in range(r)), S

# ---------- the path rule: entries a..a+q-1 before step a, the recycled label becomes a+q ----------
INF = 10**9
class Step:
    """before/after fillings x, y (1-based, with border), path, arrows, S[0..r]"""
    def __init__(self, T, a, q):
        r, c = self.r, self.c = len(T), len(T[0]) if T else 0
        x = self.x = [[0]*(c+2)] + [[0]+list(R)+[INF] for R in T] + [[INF]*(c+2)]
        y = self.y = [R[:] for R in x]
        self.S = [set() for _ in range(r+1)]
        self.path, self.right, self.down, self.above, self.left = set(), set(), set(), set(), set()
        self.active = c > 0 and x[1][1] == a
        if not self.active: return
        self.path.add((1, 1))
        for i in range(1, r+1):
            for j in range(1, c+1):
                if (i, j) not in self.path: continue
                m = min(x[i][j+1], x[i+1][j])
                if m == INF: y[i][j] = a + q; continue
                y[i][j] = m
                if x[i][j+1] == m: self.right.add((i, j)); self.left.add((i, j+1)); self.path.add((i, j+1))
                if x[i+1][j] == m: self.down.add((i, j)); self.above.add((i+1, j)); self.path.add((i+1, j)); self.S[i].add(m)
    def after(self): return tuple(tuple(self.y[i][1:self.c+1]) for i in range(1, self.r+1))

def records(T, q, n=None):
    """list of (S_1(a), ..., S_{r-1}(a)) as label sets 1..q, for a = 1..n"""
    out = []
    for a in range(1, (n or q) + 1):
        s = Step(T, a, q)
        out.append(tuple(frozenset((v-1) % q + 1 for v in s.S[i]) for i in range(1, len(T))))
        T = s.after()
    return out

def fillings(r, c, q, corner=None):
    if c == 0: yield tuple(() for _ in range(r)); return
    T = [[0]*(c+1) for _ in range(r+1)]
    def go(i, j):
        if j > c: i, j = i+1, 1
        if i > r: yield tuple(tuple(R[1:]) for R in T[1:]); return
        lo, hi = max(T[i-1][j], T[i][j-1]) + 1, q - (r-i) - (c-j)
        if (i, j) == (1, 1) and corner: hi = corner
        for v in range(lo, hi+1):
            T[i][j] = v
            yield from go(i, j+1)
        T[i][j] = 0
    yield from go(1, 1)

def rows_of(T, d): return frozenset(i for i, R in enumerate(T, 1) if d in R)

# ---------- 1. literal rule = path rule ----------
def check_rule(q):
    n = 0
    for r in range(1, q+1):
        for c in range(1, q-r+2):
            for T in fillings(r, c, q):
                L = U = T
                for a in range(1, q+1):
                    s = Step(U, a, q); U = s.after(); L, S = step_literal(L, q, a)
                    assert [set((v-1) % q + 1 for v in X) for X in s.S[1:r]] == S
                    assert tuple(tuple((v-1) % q + 1 for v in R) for R in U) == L
                    n += 1
    return n

# ---------- 2. the theorem: group fillings (all column counts together) by their first n records ----------
def check_theorem(r, q):
    level = [T for c in range(0, q-r+2) for T in fillings(r, c, q)]
    total = len(level); rec = {T: records(T, q) for T in level}
    groups = [level]; pairs = 0
    for n in range(0, q+1):
        if n:
            new = []
            for g in groups:
                d = defaultdict(list)
                for T in g: d[rec[T][n-1]].append(T)
                new += [h for h in d.values() if len(h) > 1]
            groups = new
            pairs += sum(len(g)*(len(g)-1)//2 for g in groups)
        for g in groups:                       # labels < n were compared at earlier levels
            if n: assert len({rows_of(T, n) for T in g}) == 1
            if n < q:
                R = {rows_of(T, n+1) for T in g}
                assert len(R - {frozenset()}) <= 1                        # n+1 in both: same rows
                assert len({x - {1} for x in R}) == 1                     # Theorem A
    assert not groups                          # n = q: the conjecture
    return total, pairs

# ---------- 3. the lemmas ----------
def col(R, v): return R.index(v, 1) if v in R[1:-1] else None
def locked(x, c, i, k, m):
    g = sum(1 for j in range(1, c+1) if x[i-1][j] < x[i][m]) - m + 1
    assert g >= 1
    return all(j+g <= c and x[i-1][j+g] < x[i][j] for j in range(k, m))

def check_lemmas(r, q):
    """every filling containing the recycled label; a = 1 is no restriction, as step a only shifts the labels"""
    cnt = defaultdict(int); a = 1; cls = defaultdict(set)
    for C in range(1, q-r+2):
        for T in fillings(r, C, q, corner=1):
            s = Step(T, a, q); x, y, S, c = s.x, s.y, s.S, C; cnt['steps'] += 1
            assert (r, c) in s.path and y[r][c] == a+q
            for i in range(1, r+1):
                X, Y = x[i][1:c+1], y[i][1:c+1]
                for j in range(1, c+1):                                               # E1, E2, E3, E5
                    on = (i, j) in s.path
                    assert (x[i][j] < y[i][j]) if on else x[i][j] == y[i][j]
                    assert j == c or (y[i][j] <= x[i][j+1] and y[i][j] < y[i][j+1])
                    assert i == r or y[i][j] < y[i+1][j]
                    if on and i < r and (i, j) not in s.right:
                        assert y[i][j] == x[i+1][j] < x[i][j+1] and y[i][j] in S[i]
                    assert ((i, j) in s.above) == (x[i][j] in S[i-1])
                assert S[i-1] <= set(X)
                for w in range(a+1, a+q):                                             # E4
                    if w in X:
                        p = (i, col(x[i], w))
                        assert (w in Y) == (p not in s.path or p in s.left or w in S[i])
                    else: assert (w in Y) == (w in S[i])
                if i >= 2:
                    for k in range(2, c):                                             # Lemma 2
                        for K in range(k+1, c+1):
                            if all((i, l) in s.right for l in range(k-1, K)) and (i, K) in s.above \
                               and not any((i, l) in s.above for l in range(k, K)):
                                k2, K2 = col(y[i], x[i][k]), col(y[i], x[i][K])
                                assert k2 and K2 and locked(y, c, i, k2, K2); cnt['Lemma 2'] += 1
                    for m in range(2, c+1):                                           # Lemma 3
                        if x[i][m] in S[i-1]: continue
                        for k in range(1, m):
                            if locked(x, c, i, k, m):
                                assert not any((i, l) in s.above for l in range(k, m+1))
                                k2, m2 = col(y[i], x[i][k]), col(y[i], x[i][m])
                                assert k2 and m2 and locked(y, c, i, k2, m2); cnt['Lemma 3'] += 1
                geo = set()                                                           # end of Lemma 1 (iii), for T
                for m in range(1, c+1):
                    u = x[i][m]; w = min((v for v in S[i-1] if v > u), default=None)
                    if u in S[i] and w and m >= 2:
                        K = col(x[i], w)
                        if all((i, l) in s.right for l in range(m-1, K)) and (i, K) in s.above \
                           and not any((i, l) in s.above for l in range(m, K)): geo.add(u)
                cls[i, frozenset(S[i-1]), frozenset(S[i])].add((frozenset(X), frozenset(Y), frozenset(geo)))
    for (i, up, dn), g in cls.items():                                                # Lemma 1, all pairs of rows
        for (N, Np, geo), (N1, N1p, _) in product(g, g):
            for u in N - N1 - {a}:
                assert u not in up                                                    # (i)
                if u not in dn: assert u in Np and u not in N1p; cnt['Lemma 1 (ii)'] += 1
                else:                                                                 # (iii)
                    assert i >= 2; w = min(v for v in up if v > u)
                    assert w in Np and w not in N1p and u in geo; cnt['Lemma 1 (iii)'] += 1
    return dict(cnt)

# ---------- 4. the theorem is sharp ----------
def agree(T, U, q):
    n = 0
    for x, y in zip(records(T, q), records(U, q)):
        if x != y: break
        n += 1
    return n

def tight(r, n):
    """r x (k+2) pair on n+2r labels, all used: labels 1..n fill r x k, then a 2-column block. Needs n >= r"""
    k = 1
    while r*k < n: k += 1
    # a filling of r x k with exactly the labels 1..n: columnwise blocks, squeezed
    low = [[i+j+1 for j in range(k)] for i in range(r)]; extra = n - (r+k-1)
    M = low
    while extra:                                      # raise all entries >= v except one corner cell
        done = False
        for i in range(r):
            for j in range(k):
                v = M[i][j]
                if done or sum(R.count(v) for R in M) < 2: continue
                N = [[e+1 if e >= v and (p, s) != (i, j) else e for s, e in enumerate(R)] for p, R in enumerate(M)]
                if all(R[s] < R[s+1] for R in N for s in range(k-1)) and all(N[p][s] < N[p+1][s] for p in range(r-1) for s in range(k)):
                    M = N; done = True
        extra -= 1; assert done
    T = [M[i] + [n+2*i+1, n+2*i+2] for i in range(r)]
    U = [R[:] for R in T]; U[0][-1], U[1][-2] = n+3, n+2
    return tuple(map(tuple, T)), tuple(map(tuple, U)), n+2*r

SMALLEST = [  # n, q, T, T': same shape, all q labels used, fewest cells for this n (exhaustive search, see notes)
    (1, 6, ((1,2,3),(4,5,6)), ((1,2,4),(3,5,6))),
    (2, 6, ((1,3,4),(2,5,6)), ((1,3,5),(2,4,6))),
    (3, 7, ((1,2,4,5),(2,3,6,7)), ((1,2,4,6),(2,3,5,7))),
    (4, 8, ((1,2,5,6),(3,4,7,8)), ((1,2,5,7),(3,4,6,8))),
    (5, 9, ((1,2,3,6,7),(2,4,5,8,9)), ((1,2,3,6,8),(2,4,5,7,9))),
    (6, 10, ((1,2,3,7,8),(4,5,6,9,10)), ((1,2,3,7,9),(4,5,6,8,10)))]

def check_sharp():
    for n, q, T, U in SMALLEST:
        assert agree(T, U, q) == n and rows_of(T, n+2) and rows_of(U, n+2) and rows_of(T, n+2) != rows_of(U, n+2)
    for n in range(0, 31):                             # unused labels allowed: 2 x 1, empty records, n+2 in row 2 / row 1
        T, U, q = ((n+1,), (n+2,)), ((n+2,), (n+3,)), n+3
        assert agree(T, U, q) == n and rows_of(T, n+2) == {2} and rows_of(U, n+2) == {1}
        assert rows_of(T, n+1) == {1} and not rows_of(U, n+1)       # and n+1 occurs in T only
    m = 0
    for r in range(2, 6):
        for n in range(r, 21):
            T, U, q = tight(r, n)
            assert {v for R in T for v in R} == {v for R in U for v in R} == set(range(1, q+1))
            assert agree(T, U, q) == n and rows_of(T, n+2) != rows_of(U, n+2); m += 1
    for n in range(2, 31):                             # the same with label 1 used: n+1 occurs in T only
        T, U, q = ((1, n+1), (2, n+2)), ((1, n+2), (2, n+3)), n+3
        assert agree(T, U, q) == n and rows_of(T, n+1) == {1} and not rows_of(U, n+1)
    assert agree(((1,2),(3,5)), ((1,3),(4,5)), 5) == 1  # n = 1
    return m

if __name__ == '__main__':
    Q = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    t0 = time.time()
    print('literal slides = path rule: %d steps, all shapes with labels in [6]; %d in [7]' % (check_rule(6), check_rule(7)))
    for q in range(4, Q+1):
        for r in range(2, q+1):
            tot, pairs = check_theorem(r, q)
            print('theorem q=%d r=%d, all column counts: %d fillings, %d pairs with equal records (summed over n >= 1)' % (q, r, tot, pairs))
    for r in range(2, Q+1): print('lemmas q=%d r=%d:' % (Q, r), check_lemmas(r, Q))
    print('sharp: %d smallest pairs and %d pairs of the general family' % (len(SMALLEST), check_sharp()))
    print('all checks passed, %.0f s' % (time.time() - t0))
