/-!
# Zero-Mathlib Pure-Kernel Definitions for `t = 7` Certificate Verification

This module has **zero Mathlib imports** so that all 20 parallel leaf certificate modules
(`MinModulusGapT7Cert*_*`) load in milliseconds and run in `<100 MB` RAM per core with zero swap,
both locally and on 7 GB GitHub Actions CI runners.
-/

namespace MinModulusGap.T7Defs

/-- Balanced radix-8 witness tree for `O(1)` (4-step) kernel lookup with pre-validated witnesses. -/
inductive WTree where
  | leaf : Nat → List Nat → WTree
  | node2 : WTree → WTree → WTree
  | node8 : WTree → WTree → WTree → WTree → WTree → WTree → WTree → WTree → WTree

def WTree.get : WTree → Nat → Nat × List Nat
  | .leaf len ks, _ => (len, ks)
  | .node2 a b, n => if n < 512 then a.get n else b.get (n - 512)
  | .node8 a0 a1 a2 a3 a4 a5 a6 a7, n =>
    match n % 8 with
    | 0 => a0.get (n / 8)
    | 1 => a1.get (n / 8)
    | 2 => a2.get (n / 8)
    | 3 => a3.get (n / 8)
    | 4 => a4.get (n / 8)
    | 5 => a5.get (n / 8)
    | 6 => a6.get (n / 8)
    | _ => a7.get (n / 8)

def WTree.valid : WTree → Bool
  | .leaf len ks =>
    len == 0 || (ks.length == len && ks.sum ≤ len + 1 && ks.any (· != 1))
  | .node2 a b => a.valid && b.valid
  | .node8 a0 a1 a2 a3 a4 a5 a6 a7 =>
    a0.valid && a1.valid && a2.valid && a3.valid &&
    a4.valid && a5.valid && a6.valid && a7.valid

def dot : List Nat → List Nat → Nat
  | k :: ks, b :: bs => k * b + dot ks bs
  | _, _ => 0

def dec64 (c : Char) : Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 90 then n - 55
  else if 97 ≤ n && n ≤ 122 then n - 61
  else if n == 43 then 62
  else 63

def readPair : List Char → Option (Nat × List Char)
  | c1 :: c2 :: rest => some (dec64 c1 * 64 + dec64 c2, rest)
  | _ => none

def loopRange (step : Nat → List Char → Option (List Char)) :
    Nat → Nat → List Char → Option (List Char)
  | 0, _, s => some s
  | fuel + 1, x, s =>
    match step x s with
    | none => none
    | some s' => loopRange step fuel (x + 1) s'

def forbP (p x : Nat) : Bool := x % p == 0

def noForbDiffP (p x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => !forbP p (x - y) && noForbDiffP p x ys

def checkWZMod (N : Nat) (wt : WTree) (depLen : Nat) (l : List Nat) (lsum wid : Nat) : Bool :=
  let p := wt.get wid
  p.1 == depLen && dot p.2 l % N == lsum % N

def verifyZMod7D1 (N p : Nat) (wt : WTree) :
    Nat → Nat → List Nat → Nat → Nat → Nat → List Char → Option (List Char)
  | 0, depLen, l, lsum, lo, hi, st =>
    if hi < lo then some st else
    loopRange (fun x s =>
      if forbP p x || !noForbDiffP p x l then some s
      else
        match readPair s with
        | some (wid, s1) =>
          if wid != 0 && checkWZMod N wt (depLen + 1) (x :: l) (lsum + x) wid then some s1 else none
        | _ => none) (hi + 1 - lo) lo st
  | dep + 1, depLen, l, lsum, lo, hi, st =>
    if hi < lo then some st else
    loopRange (fun x s =>
      if forbP p x || !noForbDiffP p x l then some s
      else
        let l' := x :: l
        let lsum' := lsum + x
        match readPair s with
        | some (0, s1) =>
          let nextMax := if dep == 3 then min (N + 1 - x) (N - 1) else hi + dep + 1
          verifyZMod7D1 N p wt dep (depLen + 1) l' lsum' (x + 1) (nextMax - dep) s1
        | some (wid, s1) =>
          if checkWZMod N wt (depLen + 1) l' lsum' wid then some s1 else none
        | _ => none) (hi + 1 - lo) lo st

def checkCertZMod7D1Range (wt : WTree) (N p loB2 hiB2 : Nat) (s : String) : Bool :=
  match readPair s.toList with
  | some (0, rest) =>
    match verifyZMod7D1 N p wt 4 1 [1] 1 loB2 hiB2 rest with
    | some [] => true
    | _ => false
  | _ => false

def checkWG92 (wt : WTree) (depLen : Nat) (l0 l1 l2 : List Nat) (s0 s1 s2 wid : Nat) : Bool :=
  let p := wt.get wid
  p.1 == depLen &&
    dot p.2 l0 % 2 == s0 % 2 &&
    dot p.2 l1 % 2 == s1 % 2 &&
    dot p.2 l2 % 23 == s2 % 23

def verifyG92 (wt : WTree) (b1 : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat → Nat → Nat → Nat → Nat → Nat → List Char → Option (List Char)
  | 0, depLen, l0, l1, l2, s0, s1, s2, lo, hi, st =>
    if hi < lo then some st else
    loopRange (fun c s =>
      loopRange (fun v s_ =>
        let v0 := v / 2
        let v1 := v % 2
        match readPair s_ with
        | some (wid, st1) =>
          if wid != 0 && checkWG92 wt (depLen + 1) (v0 :: l0) (v1 :: l1) (c :: l2) (s0 + v0) (s1 + v1) (s2 + c) wid
          then some st1 else none
        | _ => none) 4 0 s) (hi + 1 - lo) lo st
  | dep + 1, depLen, l0, l1, l2, s0, s1, s2, lo, hi, st =>
    if hi < lo then some st else
    let vmax := if dep == 3 then (if b1 == 1 then 2 else 3) else 4
    loopRange (fun c s =>
      let nextMax := if dep == 3 then min (24 - c) 22 else hi + dep + 1
      loopRange (fun v s_ =>
        let v0 := v / 2
        let v1 := v % 2
        let l0' := v0 :: l0; let l1' := v1 :: l1; let l2' := c :: l2
        let s0' := s0 + v0; let s1' := s1 + v1; let s2' := s2 + c
        match readPair s_ with
        | some (0, st1) => verifyG92 wt b1 dep (depLen + 1) l0' l1' l2' s0' s1' s2' (c + 1) (nextMax - dep) st1
        | some (wid, st1) => if checkWG92 wt (depLen + 1) l0' l1' l2' s0' s1' s2' wid then some st1 else none
        | _ => none) vmax 0 s) (hi + 1 - lo) lo st

def checkCertG92Range (wt : WTree) (b1 loC2 hiC2 : Nat) (s : String) : Bool :=
  match readPair s.toList with
  | some (0, rest) =>
    match verifyG92 wt b1 4 1 [b1 / 46] [(b1 / 23) % 2] [b1 % 23] (b1 / 46) ((b1 / 23) % 2) (b1 % 23) loC2 hiC2 rest with
    | some [] => true
    | _ => false
  | _ => false

end MinModulusGap.T7Defs
