"""Independent re-check (not a port of the Lean code) of the finite steps in the human-readable
proof of the 23/16 bound (paper, Section 3).

Part A. (2,2)-pairs.  A (2,2)-pair is (A, B) with |A| = |B| = 2, A and B disjoint.  A family is
admissible if every two members p != q satisfy
  * cross-intersection: A_p meets B_q and A_q meets B_p;
  * no swap: not (A_p \\ A_q = {x} = B_q \\ B_p and A_q \\ A_p = {y} = B_p \\ B_q);
  * no balanced relation: no c in {-1,0,1}^family with sum(c) = 0, c != 0, such that
    d = sum_r c_r (1_{A_r} - 1_{B_r}) satisfies d >= -1 coordinatewise and d != 0.
Claim: every admissible family has at most 3 members and their union has at most 6 points.

Part B. The per-state certificates for k = 1, 2, 3 (Lemma 3.12 of the paper)."""
from itertools import combinations, product
from fractions import Fraction as F
from math import comb

# ---------------- Part A ----------------
def pairs_on(n):
    pts = range(n)
    out = []
    for A in combinations(pts, 2):
        rest = [x for x in pts if x not in A]
        for B in combinations(rest, 2):
            out.append((frozenset(A), frozenset(B)))
    return out

def cross(p, q):
    return bool(p[0] & q[1]) and bool(q[0] & p[1])

def swap(p, q):
    a1, a2 = p[0] - q[0], q[0] - p[0]
    b1, b2 = p[1] - q[1], q[1] - p[1]
    return len(a1) == 1 and a1 == b2 and len(a2) == 1 and a2 == b1

def balanced_relation(fam):
    pts = sorted(set().union(*[p[0] | p[1] for p in fam]))
    for c in product((-1, 0, 1), repeat=len(fam)):
        if sum(c) != 0 or not any(c):
            continue
        d = {x: 0 for x in pts}
        for cr, (A, B) in zip(c, fam):
            for x in A: d[x] += cr
            for x in B: d[x] -= cr
        if all(v >= -1 for v in d.values()) and any(d.values()):
            return True
    return False

def admissible_pair(p, q):
    return cross(p, q) and not swap(p, q) and not balanced_relation([p, q])

N = 10   # p0 plus three more pairs, each adds at most 2 new points
P = pairs_on(N)
p0 = (frozenset({0, 1}), frozenset({2, 3}))
# normal form: new points are introduced in increasing order (WLOG by relabelling 4..9)
def canonical_new_points(fam):
    seen = set(range(4)); nxt = 4
    for p in fam:
        for x in sorted(p[0]) + sorted(p[1]):
            if x not in seen:
                if x != nxt: return False
                seen.add(x); nxt += 1
    return True
C1 = [q for q in P if q != p0 and admissible_pair(p0, q)]
fam2 = [(q,) for q in C1 if canonical_new_points([p0, q])]
max_union = {2: 0, 3: 0}
fam3 = []
for (q,) in fam2:
    max_union[2] = max(max_union[2], len(p0[0] | p0[1] | q[0] | q[1]))
    for r in C1:
        if r == q or not admissible_pair(q, r) or not canonical_new_points([p0, q, r]):
            continue
        if balanced_relation([p0, q, r]):
            continue
        fam3.append((q, r))
        max_union[3] = max(max_union[3], len(p0[0] | p0[1] | q[0] | q[1] | r[0] | r[1]))
four = 0
for (q, r) in fam3:
    for s in C1:
        if s in (q, r) or not admissible_pair(q, s) or not admissible_pair(r, s):
            continue
        if not canonical_new_points([p0, q, r, s]):
            continue
        if not balanced_relation([p0, q, r, s]):
            four += 1
print("Part A: admissible families of size 2: %d (max union %d); size 3: %d (max union %d); size 4: %d"
      % (len(fam2), max_union[2], len(fam3), max_union[3], four))
assert max_union[2] <= 6 and max_union[3] <= 6 and four == 0

# ---------------- Part B ----------------
AMAX = 400
def rate_sup(ra, rb):
    """sup over a >= max(3, ra, rb) of C(2a-ra-rb, a-ra) / 2^(2a-ra-rb)   (pairs of cell (0,0))."""
    best = F(0)
    for a in range(max(3, ra, rb), AMAX):
        n = 2 * a - ra - rb
        best = max(best, F(comb(n, a - ra), 2 ** n))
    return best
def lean_lb(diff, ra, rb, no21):
    """fiveRuleLB from MinModulusGapTwentyThreeSixteenths.lean (proved there for all a)."""
    if (ra, rb) == (1, 1): return 3
    if (ra, rb) == (2, 1): return (5 if no21 else 3) if diff == 1 else (8 if diff == -1 else 6)
    if (ra, rb) == (1, 2): return (5 if no21 else 3) if diff == -1 else (8 if diff == 1 else 6)
    if diff == 0: return 6 if ra + rb == 4 else 20
    if ra + rb == 6: return 35
    if ra + rb == 5: return 10 if (ra, rb, diff) in ((3, 2, 1), (2, 3, -1)) else 30
    return 10
def lean_rate(ra, rb):
    """rate512UB from the same file."""
    if (ra, rb) == (3, 3): return 512
    if (ra, rb) in ((2, 2), (3, 2), (2, 3)): return 256
    if (ra, rb) in ((1, 1), (2, 1), (1, 2)): return 192
    if (ra, rb) in ((3, 1), (1, 3), (4, 2), (2, 4)): return 128
    if (ra, rb) in ((4, 1), (1, 4)): return 84
    return 64
def lb_inf(diff, ra, rb, no21):
    v = lb_num(diff, ra, rb, no21)
    if v is None: return None
    L = lean_lb(diff, ra, rb, no21)
    assert v >= L, (diff, ra, rb, no21, v, L)   # numeric infimum (a < AMAX) is at least the proved bound
    return F(L)                                   # use the proved bound (valid for every a)
def lb_num(diff, ra, rb, no21):
    """inf over admissible (a, b) of C(a+b, a) / C(a+b-ra-rb, a-ra), a - b = diff, a+b >= 3.
    no21 excludes the pair sizes (2,1) [diff = 1] and (1,2) [diff = -1] when the pair lies in U."""
    best = None
    for a in range(ra, AMAX):
        b = a - diff
        if b < rb or a + b < 3:
            continue
        if no21 and ((diff == 1 and (a, b) == (2, 1)) or (diff == -1 and (a, b) == (1, 2))):
            continue
        v = F(comb(a + b, a), comb(a + b - ra - rb, a - ra))
        best = v if best is None or v < best else best
    return best

def popc(x): return bin(x).count("1")
def sub(a, x): return a & x == a

def min_hit(masks, avail):
    """least size of a subset of avail meeting every mask (None if impossible)."""
    ms = [m & avail for m in masks]
    if any(m == 0 for m in ms): return None
    bits = [1 << j for j in range(8) if avail >> j & 1]
    for k in range(0, len(bits) + 1):
        for c in combinations(bits, k):
            h = sum(c)
            if all(m & h for m in ms): return k
    return None

RATE = {}
def R_state(u, P0, x):
    full = (1 << u) - 1; z = full - x
    if any(sub(A, x) and (B & x) == 0 for A, B in P0): return F(0)   # covered state
    ra0 = min_hit([B for A, B in P0], x); rb0 = min_hit([A for A, B in P0], z)
    if ra0 is None or rb0 is None or ra0 < 1 or rb0 < 1: return F(0)
    best = F(0)
    for ra in range(ra0, popc(x) + 1):
        for rb in range(rb0, popc(z) + 1):
            if (ra, rb) not in RATE:
                v = 512 * rate_sup(ra, rb); assert v <= lean_rate(ra, rb), (ra, rb, v)
                RATE[(ra, rb)] = v   # exact sup: C(2k+e,k)/2^(2k+e) decreases in k, so a < AMAX suffices
            best = max(best, RATE[(ra, rb)])
    return best

def R_unif(u, P0, x, val):
    full = (1 << u) - 1; z = full - x
    if any(sub(A, x) and (B & x) == 0 for A, B in P0): return F(0)
    if any(sub(A, x) or (B & x) == 0 for A, B in P0): return F(0)
    return F(val)

def requirements_ok(u, P0, R, no21, req):
    lim = 1 << u
    for a_in in range(1, lim):
        if not all(a_in & B for A, B in P0): continue
        for b_in in range(1, lim):
            if a_in & b_in or not all(b_in & A for A, B in P0): continue
            sR = sum(R[x] for x in range(lim) if sub(a_in, x) and (b_in & x) == 0)
            ra, rb = popc(a_in), popc(b_in)
            for diff, r in zip((1, -1, 0), req):
                lb = lb_inf(diff, ra, rb, no21 and diff != 0)
                if lb is not None and lb * sR < r * lim:
                    return False
    return True

def mask(p): return (sum(1 << x for x in p[0]), sum(1 << x for x in p[1]))
P1 = mask(p0)

def check(u, P0, no21=False, Rfun=None):
    lim = 1 << u
    k = len(P0)
    R = [Rfun(x) if Rfun else R_state(u, P0, x) for x in range(lim)]
    rhs = 512 * k * (1 << (u - 4)) + sum(R)
    direct = rhs <= 160 * lim and requirements_ok(u, P0, R, no21, (101, 101, 10))
    if direct: return "direct"
    blend_cap = {1: F(160), 2: F(448, 3), 3: F(144)}[k] * lim
    if rhs <= blend_cap and requirements_ok(u, P0, R, no21, (42, 42, 0)): return "blend"
    return None

# k = 1, subcase (a): no (2,1)-pair of cell (0,1) and no (1,2)-pair of cell (1,0) inside U
res = check(4, [P1], no21=True)
print("k=1 (a):", res); assert res

# k = 1, subcase (b): such a pair q* exists inside U = {0,1,2,3}; q* crosses p1.
cnt = 0
for a in range(16):
    for b in range(16):
        if a & b or not ((popc(a), popc(b)) in ((2, 1), (1, 2))): continue
        q = (a, b)
        if not ((P1[0] & q[1]) and (q[0] & P1[1])): continue
        lst = [P1, q]
        R = [R_unif(4, lst, x, 480) for x in range(16)]
        tot = 512 + sum(R)
        ok = 3 * tot + 101 * 16 <= 3 * 160 * 16 and requirements_ok(4, lst, R, False, (101, 101, 10))
        assert ok, q
        cnt += 1
print("k=1 (b): %d configurations, all pass" % cnt)

# k = 2, 3 on union sizes 4..6, p1 fixed, other pairs admissible (Part A conditions)
def adm(p, q):
    pa = (frozenset(i for i in range(8) if p[0] >> i & 1), frozenset(i for i in range(8) if p[1] >> i & 1))
    qa = (frozenset(i for i in range(8) if q[0] >> i & 1), frozenset(i for i in range(8) if q[1] >> i & 1))
    return admissible_pair(pa, qa)
for k in (2, 3):
    stats = {}
    for u in (4, 5, 6):
        full = (1 << u) - 1
        cands = [mask(p) for p in pairs_on(u)]
        cands = [p for p in cands if p != P1 and adm(P1, p)]
        for combo in combinations(cands, k - 1):
            if k == 3 and not adm(combo[0], combo[1]): continue
            if (15 | sum(0 for _ in []) | (combo[0][0] | combo[0][1]) | (combo[-1][0] | combo[-1][1])) != full:
                continue
            fam = [P1] + list(combo)
            r = check(u, fam)
            assert r, (u, fam)
            stats[r] = stats.get(r, 0) + 1
    print("k=%d:" % k, stats)
print("rate table used:", {k: str(v) for k, v in sorted(RATE.items())})
print("ALL FINITE CHECKS PASS")
