import MinModulusGapC7Defs

/-!
# Half-turn-free variant of the cyclic search (no Mathlib)

For the **A-type conjecture** (a valid `n`-subset of `ZMod N` with no two elements differing by
`N / 2` needs `N ≥ 2^n - 2` for even `n` and `N ≥ 2^n - 1` for odd `n`), the search of
`MinModulusGapC7Defs` additionally prunes every prefix containing a half-turn pair
(`2 (x - a) ≡ 0 (mod N)`), and the target size `n` becomes a parameter.
-/

namespace MinModulusGap.AHDefs

open MinModulusGap.C7Defs

/-- Some prefix element differs from `x` by a half turn. -/
def halfBad (N x : Nat) (l : List Nat) : Bool :=
  l.any fun a => (2 * subMod N x a) % N == 0

def pruneH (N e c g : Nat) (ur : Bool) (l : List Nat) (T x : Nat) (sig : List Nat) : Bool :=
  halfBad N x l || prune N e c g ur l T x sig

/-- `true` iff no half-turn-free extension of `l` by increasing elements of `[lo, N)` reaches
`n` elements. -/
def searchH (N mask e c g n : Nat) (ur : Bool) : Nat → List Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, l, T, sig, lo =>
    (List.range (N - lo)).all fun i =>
      pruneH N e c g ur l T (lo + i) sig ||
        (decide (l.length + 1 < n) &&
          searchH N mask e c g n ur fuel ((lo + i) :: l) ((T + (lo + i)) % N)
            (extend N mask (lo + i) sig) (lo + i + 1))

/-- The same, with the next element restricted to `[lo, hi]`. -/
def searchTopH (N mask e c g n : Nat) (ur : Bool) (fuel : Nat) (l : List Nat) (T : Nat)
    (sig : List Nat) (lo hi : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    pruneH N e c g ur l T (lo + i) sig ||
      (decide (l.length + 1 < n) &&
        searchH N mask e c g n ur fuel ((lo + i) :: l) ((T + (lo + i)) % N)
          (extend N mask (lo + i) sig) (lo + i + 1))

/-- Translation-only normal form for size `n`: the set starts `0, b1`, third element in `[lo, hi]`. -/
def checkT (N n b1 lo hi : Nat) : Bool :=
  let mask := 2 ^ N - 1
  pruneH N 0 0 1 false [0] 0 b1 sig0 ||
    searchTopH N mask 0 0 1 n false (n - 3) [b1, 0] (b1 % N) (extend N mask b1 sig0) lo hi

def checkTRange (N n blo bhi : Nat) : Bool :=
  (List.range (bhi + 1 - blo)).all fun i => checkT N n (blo + i) (blo + i + 1) (N - 1)

/-- `n = 7`, unit root: the set starts `0, 1, c`, fourth element in `[dlo, dhi]`. -/
def checkUnitH (N e c dlo dhi : Nat) : Bool :=
  let mask := 2 ^ N - 1
  let sA := extend N mask 1 sig0
  pruneH N e c 1 true [0] 0 1 sig0 || pruneH N e c 1 true [1, 0] 1 c sA ||
    searchTopH N mask e c 1 7 true 3 [c, 1, 0] ((1 + c) % N) (extend N mask c sA) dlo dhi

def checkUnitRangeH (N e clo chi : Nat) : Bool :=
  (List.range (chi + 1 - clo)).all fun i => checkUnitH N e (clo + i) (clo + i + 1) (N - 1)

/-- `n = 7`, non-unit root `g`: the set starts `0, g`, third element in `[lo, hi]`. -/
def checkRootH (N g lo hi : Nat) : Bool :=
  let mask := 2 ^ N - 1
  pruneH N 0 0 g false [0] 0 g sig0 ||
    searchTopH N mask 0 0 g 7 false 4 [g, 0] (g % N) (extend N mask g sig0) lo hi

end MinModulusGap.AHDefs
