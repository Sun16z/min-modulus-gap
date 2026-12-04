"""Checks of the second-round outside proposals.
Laws (reduced fallback relations r = (T0, S0) of one direction x, Δ = |T0| - |S0| >= 0):
  L1: Δ(r1) <= Δ(r2)  =>  S1 ∩ T2 ≠ ∅;   L2: |Δ1 - Δ2| <= 1  =>  also T1 ∩ S2 ≠ ∅.
Identities (edges (S, x), x ∉ S, endpoint Σ(S) - x; all endpoints, inside Σ(D) included):
  I1 (per anchor):  #one-sided colliding pairs = Σ_{fallbacks (T,x,R)} |R \\ T|
  I2 (all anchors): 4 · #two-sided pairs with layer gap <= 1 = Σ_{fallbacks with |T|=|R|} (s - 2 + |T Δ R|)
A fallback is (T, x, R): T, R ⊆ D \\ x, Σ(T) + 2x = Σ(R) (then |R| <= |T| automatically)."""
import collections, itertools
pc = lambda v: bin(v).count("1")
def analyse(A, M):
    s = len(A); I1ok = True; I2l = I2r = 0; viol = 0; outer = collections.Counter()
    for b in A:
        D = [(a - b) % M for a in A if a != b]; m = len(D)
        sm = [0] * (1 << m)
        for mask in range(1, 1 << m):
            low = mask & -mask; i = low.bit_length() - 1
            sm[mask] = (sm[mask ^ low] + D[i]) % M
        inv = {v: k for k, v in enumerate(sm)}
        # fallbacks and reduced relations per direction
        rhs1 = 0
        for i in range(m):
            red = set()
            for T in range(1 << m):
                if T >> i & 1: continue
                R = inv.get((sm[T] + 2 * D[i]) % M)
                if R is None or R >> i & 1: continue
                rhs1 += pc(R & ~T)
                if pc(T) == pc(R): I2r += s - 2 + pc(T ^ R)
                C = R & T; red.add((T & ~C, R & ~C))
            for (t1, s1), (t2, s2) in itertools.permutations(red, 2):
                d1, d2 = pc(t1) - pc(s1), pc(t2) - pc(s2)
                if d1 <= d2 and not (s1 & t2): viol += 1
                if abs(d1 - d2) <= 1 and not (t1 & s2): viol += 1
        # collisions
        ends = collections.defaultdict(list)
        for S in range(1 << m):
            for i in range(m):
                if not S >> i & 1: ends[(sm[S] - D[i]) % M].append((S, i))
        sig = set(sm); one = 0
        for y, e in ends.items():
            inside = y in sig
            for (S1, i1), (S2, i2) in itertools.combinations(e, 2):
                a, c = S1 >> i2 & 1, S2 >> i1 & 1
                gap = abs(pc(S1) - pc(S2))
                if a != c:
                    one += 1
                    if not inside: outer["one"] += 1
                elif a and c:
                    if gap <= 1: I2l += 1
                    if not inside: outer["two<=1" if gap <= 1 else "two>=2"] += 1
                else: raise SystemExit("tournament violated")
        if one != rhs1: I1ok = False
    return I1ok, 4 * I2l == I2r, viol, outer
cases = []
for s in range(5, 11):
    cases.append((f"binary s={s}", [1 << i for i in range(s)], 2 ** s - 1))
for s in range(5, 11):
    m = s - 2; M = 5 * (2 ** m - 1)
    cases.append((f"two-chain s={s}", [2, 4] + [5 * 2 ** k for k in range(m)], M))
cases.append(("M=157 example", [0, 1, 3, 7, 15, 94, 125], 157))
for name, A, M in cases:
    I1, I2, viol, outer = analyse(A, M)
    print(f"{name:18s} M={M:5d}: I1 {'ok' if I1 else 'FAIL'}  I2 {'ok' if I2 else 'FAIL'}  law violations {viol}  "
          f"outer collisions one={outer['one']} two(gap<=1)={outer['two<=1']} two(gap>=2)={outer['two>=2']}", flush=True)
