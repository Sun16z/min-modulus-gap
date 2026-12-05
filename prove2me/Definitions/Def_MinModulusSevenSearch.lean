/-!
# Cyclic `n = 7`: kernel-friendly search definitions (no Mathlib)

A candidate valid 7-subset of `ZMod N` is enumerated in increasing order of `ZMod.val`, after an
affine normalization (see `MinModulusGapC7Core`). Prefixes are stored newest element first.

* `sig.getD j 0` is a bitset (a `Nat`): bit `r` set means some `j`-element multiset drawn from the
  prefix has sum `≡ r (mod N)`. Only the direction "bit set ⇒ such a multiset exists" is used.
* `rival` detects a rival multiset as soon as a new element is added; validity is hereditary,
  so such a prefix can never be completed.
* `nonCanon` / `gcdBad` prune prefixes that violate the chosen normalization.

Everything here is plain `Nat`/`List`/`Bool` recursion, so `decide +kernel` evaluates it with
the kernel's GMP-accelerated `Nat` operations.
-/

namespace MinModulusSeven.C7Defs

/-- Rotation of an `N`-bit set by `k` (with `k < N`), masked to `N` bits. -/
def rot (N mask b k : Nat) : Nat := ((b <<< k) ||| (b >>> (N - k))) &&& mask

/-- `f (n-1) ||| ⋯ ||| f 0`. -/
def orRange (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => f t ||| orRange f t

/-- Sumset table after adjoining `x`: size `j` sums use `t ≤ j` copies of `x`. -/
def extend (N mask x : Nat) (sig : List Nat) : List Nat :=
  (List.range 8).map fun j =>
    orRange (fun t => rot N mask (sig.getD (j - t) 0) ((t * x) % N)) (j + 1)

/-- `(a - b) mod N` on naturals. -/
def subMod (N a b : Nat) : Nat := (a + (N - b % N)) % N

/-- Adjoining `x` to a prefix of size `m` with total `T` creates a rival multiset of size
`m + 1`: `t ≠ 1` copies of `x` plus a size `m + 1 - t` multiset of the prefix. -/
def rival (N m T x : Nat) (sig : List Nat) : Bool :=
  (List.range (m + 2)).any fun t =>
    t != 1 && (sig.getD (m + 1 - t) 0).testBit ((T + x + (N - (t * x) % N)) % N)

/-- Some affine map `y ↦ w (y - a)` with `w (b - a) ≡ 1` sends a third element into `[2, c)`. -/
def nonCanon (N e c : Nat) (s : List Nat) : Bool :=
  s.any fun a => s.any fun b => a != b &&
    let d := subMod N b a
    let w := (d ^ e) % N
    (w * d) % N == 1 && s.any fun y => y != a && y != b &&
      let z := (subMod N y a * w) % N
      2 ≤ z && z < c

/-- A difference with `x` whose `gcd` with `N` is below the normalized minimum `g`. -/
def gcdBad (N g x : Nat) (l : List Nat) : Bool :=
  l.any fun a => Nat.gcd (subMod N x a) N < g

def prune (N e c g : Nat) (ur : Bool) (l : List Nat) (T x : Nat) (sig : List Nat) : Bool :=
  rival N l.length T x sig || gcdBad N g x l || (ur && nonCanon N e c (x :: l))

/-- `true` iff no extension of `l` by increasing elements of `[lo, N)` reaches 7 elements. -/
def search (N mask e c g : Nat) (ur : Bool) : Nat → List Nat → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, l, T, sig, lo =>
    (List.range (N - lo)).all fun i =>
      prune N e c g ur l T (lo + i) sig ||
        (decide (l.length + 1 < 7) &&
          search N mask e c g ur fuel ((lo + i) :: l) ((T + (lo + i)) % N)
            (extend N mask (lo + i) sig) (lo + i + 1))

/-- The same, with the next element restricted to `[lo, hi]`. -/
def searchTop (N mask e c g : Nat) (ur : Bool) (fuel : Nat) (l : List Nat) (T : Nat)
    (sig : List Nat) (lo hi : Nat) : Bool :=
  (List.range (hi + 1 - lo)).all fun i =>
    prune N e c g ur l T (lo + i) sig ||
      (decide (l.length + 1 < 7) &&
        search N mask e c g ur fuel ((lo + i) :: l) ((T + (lo + i)) % N)
          (extend N mask (lo + i) sig) (lo + i + 1))

/-- Sumset table of the one-element prefix `[0]`. -/
def sig0 : List Nat := List.replicate 8 1

/-- Unit root: the normalized set starts `0, 1, c`; its fourth element lies in `[dlo, dhi]`. -/
def checkUnit (N e c dlo dhi : Nat) : Bool :=
  let mask := 2 ^ N - 1
  let sA := extend N mask 1 sig0
  let sB := extend N mask c sA
  rival N 1 0 1 sig0 || rival N 2 1 c sA || nonCanon N e c [c, 1, 0] ||
    searchTop N mask e c 1 true 3 [c, 1, 0] ((1 + c) % N) sB dlo dhi

/-- Non-unit root: the normalized set starts `0, g` (`g` the minimum `gcd` of a difference with
`N`); its third element lies in `[lo, hi]`. -/
def checkRoot (N g lo hi : Nat) : Bool :=
  let mask := 2 ^ N - 1
  rival N 1 0 g sig0 ||
    searchTop N mask 0 0 g false 4 [g, 0] (g % N) (extend N mask g sig0) lo hi

/-- `checkUnit` for every third point `c ∈ [clo, chi]`, with the fourth point unrestricted. -/
def checkUnitRange (N e clo chi : Nat) : Bool :=
  (List.range (chi + 1 - clo)).all fun i => checkUnit N e (clo + i) (clo + i + 1) (N - 1)

/-- `checkUnitRange` unfolds to `checkUnit` at each third point of its range. -/
theorem unitRange_spec {N e clo chi : Nat} (h : checkUnitRange N e clo chi = true) (c : Nat)
    (h1 : clo ≤ c) (h2 : c ≤ chi) : checkUnit N e c (c + 1) (N - 1) = true := by
  simp only [checkUnitRange, List.all_eq_true, List.mem_range] at h
  have := h (c - clo) (by omega)
  rwa [show clo + (c - clo) = c by omega] at this

end MinModulusSeven.C7Defs
