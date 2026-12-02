import MinModulusGap
import MinModulusGapN5
import MinModulusGapN6Core
import MinModulusGapT6Core
import MinModulusGapTwentyThreeSixteenths
import MinModulusGapT7Defs

/-!
# Pure-GMP Kernel Certificate Verifiers for `t = 7` (`ZMod 92`, `ZMod 93`, `ZMod 94`, `ZMod 95`, `G92`)

Every certificate checker uses strictly GMP kernel primitives (`+`, `-`, `*`, `/`, `%`, `==`, `<=`)
with zero bitwise operations and zero `Nat.gcd` calls inside `decide +kernel`.
For `N = m * p ∈ {92, 93, 94, 95}`, `d > 1` is ruled out purely algebraically via
`no_two_torsion_diff_twentythree_sixteenths_gap 7` (all differences lie in a proper subgroup of
order `N / q ≤ 47 < 92`), leaving only `d = 1` with reflection `b2 + b6 ≤ N + 1`.
-/

open Finset

namespace MinModulusGap.T7Core

open MinModulusGap.N5 (validTuple_comp_perm)
open MinModulusGap.N6Core (validTuple_add_const validTuple_unit_mul)
open MinModulusGap.T6Core (sumList sumSmul InvG InvG.cons dotF sumF)
open MinModulusGap.T7Defs

abbrev G92 := ZMod 2 × ZMod 2 × ZMod 23

private lemma validTuple_neg {n : ℕ} {G : Type*} [AddCommGroup G] {g : Fin n → G}
    (hg : ValidTuple g) : ValidTuple (fun i => -g i) := by
  intro k hk hsum
  apply hg k hk
  have h1 : ∑ i, k i • (-g i) = -(∑ i, k i • g i) := by simp_rw [smul_neg, Finset.sum_neg_distrib]
  have h2 : ∑ i, (-g i) = -(∑ i, g i) := Finset.sum_neg_distrib (f := g)
  rw [h1, h2] at hsum
  exact neg_inj.mp hsum

/-! ### Section 1: 7-Tuple Hereditary Invalidity Bridges -/

theorem not_validTuple_of_inv_six {N : ℕ} [NeZero N] {b1 b2 b3 b4 b5 b6 : ℕ}
    (hinv : N6Core.Inv N [b6, b5, b4, b3, b2, b1]) :
    ¬ ValidTuple (![(0 : ZMod N), (b1 : ZMod N), (b2 : ZMod N),
      (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N), (b6 : ZMod N)]) := by
  intro hg
  obtain ⟨ks, hlen, hsum, ⟨k, hkmem, hk1⟩, hmod⟩ := hinv
  obtain ⟨c6, c5, c4, c3, c2, c1, rfl⟩ : ∃ c6 c5 c4 c3 c2 c1, ks = [c6, c5, c4, c3, c2, c1] := by
    match ks, hlen with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [dot, List.sum_cons, List.sum_nil] at hmod
  let K : Fin 7 → ℕ := ![7 - (c1 + c2 + c3 + c4 + c5 + c6), c1, c2, c3, c4, c5, c6]
  have hKsum : ∑ i, K i = 7 := by rw [Fin.sum_univ_seven]; dsimp [K]; omega
  have hc' : ((c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 + c6 * b6 : ℕ) : ZMod N) =
      ((b1 + b2 + b3 + b4 + b5 + b6 : ℕ) : ZMod N) := by
    rw [ZMod.natCast_eq_natCast_iff']
    have e1 : c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 + c6 * b6 =
        c6 * b6 + (c5 * b5 + (c4 * b4 + (c3 * b3 + (c2 * b2 + (c1 * b1 + 0))))) := by ring
    have e2 : b1 + b2 + b3 + b4 + b5 + b6 =
        b6 + (b5 + (b4 + (b3 + (b2 + (b1 + 0))))) := by ring
    rw [e1, e2]; exact hmod
  have hKval : ∑ i, K i • (![(0 : ZMod N), (b1 : ZMod N), (b2 : ZMod N),
      (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N), (b6 : ZMod N)]) i =
      ∑ i, (![(0 : ZMod N), (b1 : ZMod N), (b2 : ZMod N),
      (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N), (b6 : ZMod N)]) i := by
    rw [Fin.sum_univ_seven, Fin.sum_univ_seven]
    dsimp [K]
    simp only [nsmul_eq_mul, mul_zero, zero_add]
    push_cast at hc' ⊢; exact hc'
  have hall := hg K hKsum hKval
  have e1 : c1 = 1 := hall 1; have e2 : c2 = 1 := hall 2; have e3 : c3 = 1 := hall 3
  have e4 : c4 = 1 := hall 4; have e5 : c5 = 1 := hall 5; have e6 : c6 = 1 := hall 6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem not_validTuple_of_invG_six {G : Type*} [AddCommGroup G] {dec : ℕ → G}
    {b1 b2 b3 b4 b5 b6 : ℕ} (hinv : InvG dec [b6, b5, b4, b3, b2, b1]) :
    ¬ ValidTuple (![(0 : G), dec b1, dec b2, dec b3, dec b4, dec b5, dec b6]) := by
  intro hg
  obtain ⟨ks, hlen, hsum, ⟨k, hkmem, hk1⟩, heq⟩ := hinv
  obtain ⟨c6, c5, c4, c3, c2, c1, rfl⟩ : ∃ c6 c5 c4 c3 c2 c1, ks = [c6, c5, c4, c3, c2, c1] := by
    match ks, hlen with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [sumSmul, sumList, add_zero] at heq
  let K : Fin 7 → ℕ := ![7 - (c1 + c2 + c3 + c4 + c5 + c6), c1, c2, c3, c4, c5, c6]
  have hKsum : ∑ i, K i = 7 := by rw [Fin.sum_univ_seven]; dsimp [K]; omega
  have hKval : ∑ i, K i • (![(0 : G), dec b1, dec b2, dec b3, dec b4, dec b5, dec b6]) i =
      ∑ i, (![(0 : G), dec b1, dec b2, dec b3, dec b4, dec b5, dec b6]) i := by
    rw [Fin.sum_univ_seven, Fin.sum_univ_seven]
    dsimp [K]; simp only [smul_zero, zero_add]
    have h1 : c1 • dec b1 + c2 • dec b2 + c3 • dec b3 + c4 • dec b4 + c5 • dec b5 + c6 • dec b6 =
        c6 • dec b6 + (c5 • dec b5 + (c4 • dec b4 + (c3 • dec b3 + (c2 • dec b2 + c1 • dec b1)))) := by abel
    have h2 : dec b1 + dec b2 + dec b3 + dec b4 + dec b5 + dec b6 =
        dec b6 + (dec b5 + (dec b4 + (dec b3 + (dec b2 + dec b1)))) := by abel
    rw [h1, h2, heq]
  have hall := hg K hKsum hKval
  have e1 : c1 = 1 := hall 1; have e2 : c2 = 1 := hall 2; have e3 : c3 = 1 := hall 3
  have e4 : c4 = 1 := hall 4; have e5 : c5 = 1 := hall 5; have e6 : c6 = 1 := hall 6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### Section 2: Soundness of `T7Defs` (`WTree` & Pure-GMP `ZMod N` Verifier) -/

private lemma t7_dot_eq_n6_dot (ks l : List ℕ) : T7Defs.dot ks l = N6Core.dot ks l := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    cases l with
    | nil => rfl
    | cons x xs => simp [T7Defs.dot, N6Core.dot, ih]

private lemma loopRange_sound {step : ℕ → List Char → Option (List Char)}
    {P : ℕ → Prop} (hstep : ∀ x s s', step x s = some s' → P x) :
    ∀ fuel lo s s', loopRange step fuel lo s = some s' →
      ∀ x, lo ≤ x → x < lo + fuel → P x := by
  intro fuel
  induction fuel with
  | zero => intro lo s s' _ x h1 h2; omega
  | succ fuel ih =>
    intro lo s s' h x h1 h2
    dsimp [loopRange] at h
    cases hst : step lo s with
    | none => simp [hst] at h
    | some s1 =>
      rw [hst] at h
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hstep lo s s1 hst
      · exact ih (lo + 1) s1 s' h x (by omega) (by omega)

theorem WTree.get_valid {t : WTree} (ht : t.valid = true) (n : ℕ) :
    (t.get n).1 = 0 ∨
      ((t.get n).2.length = (t.get n).1 ∧ (t.get n).2.sum ≤ (t.get n).1 + 1 ∧
        ∃ k ∈ (t.get n).2, k ≠ 1) := by
  induction t generalizing n with
  | leaf len ks =>
    dsimp [WTree.valid, WTree.get] at ht ⊢
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      List.any_eq_true, bne_iff_ne] at ht
    rcases ht with h0 | ⟨⟨hl, hs⟩, ha⟩
    · exact Or.inl h0
    · exact Or.inr ⟨hl, hs, ha⟩
  | node2 a b iha ihb =>
    dsimp [WTree.valid, WTree.get] at ht ⊢
    simp only [Bool.and_eq_true] at ht
    split_ifs
    · exact iha ht.1 n
    · exact ihb ht.2 (n - 512)
  | node8 a0 a1 a2 a3 a4 a5 a6 a7 ih0 ih1 ih2 ih3 ih4 ih5 ih6 ih7 =>
    dsimp [WTree.valid, WTree.get] at ht ⊢
    simp only [Bool.and_eq_true] at ht
    match hmod : n % 8 with
    | 0 => exact ih0 ht.1.1.1.1.1.1.1 (n / 8)
    | 1 => exact ih1 ht.1.1.1.1.1.1.2 (n / 8)
    | 2 => exact ih2 ht.1.1.1.1.1.2 (n / 8)
    | 3 => exact ih3 ht.1.1.1.1.2 (n / 8)
    | 4 => exact ih4 ht.1.1.1.2 (n / 8)
    | 5 => exact ih5 ht.1.1.2 (n / 8)
    | 6 => exact ih6 ht.1.2 (n / 8)
    | _ + 7 => exact ih7 ht.2 (n / 8)

private lemma not_forbP_of_ord6 {N m p : ℕ} (hN : N = m * p) (hm : 2 ≤ m ∧ m ≤ 5) {x : ℕ}
    (h2 : 2 • (x : ZMod N) ≠ 0) (h3 : 3 • (x : ZMod N) ≠ 0)
    (h4 : 4 • (x : ZMod N) ≠ 0) (h5 : 5 • (x : ZMod N) ≠ 0) :
    forbP p x = false := by
  unfold forbP
  rw [beq_eq_false_iff_ne]
  intro hmod
  have hpd : p ∣ x := Nat.dvd_of_mod_eq_zero hmod
  have hNd : N ∣ m * x := by rw [hN]; exact Nat.mul_dvd_mul_left m hpd
  have hm0 : m • (x : ZMod N) = 0 := by
    rw [nsmul_eq_mul, ← Nat.cast_mul]; exact (ZMod.natCast_eq_zero_iff _ _).mpr hNd
  have hm1 := hm.1; have hm2 := hm.2
  interval_cases m
  · exact h2 hm0
  · exact h3 hm0
  · exact h4 hm0
  · exact h5 hm0

theorem checkWZMod_sound {N : ℕ} {wt : WTree} (hwt : wt.valid = true)
    {depLen : ℕ} {l : List ℕ} {lsum wid : ℕ}
    (hpos : 0 < depLen) (hlen : l.length = depLen) (hsum : lsum = l.sum)
    (h : checkWZMod N wt depLen l lsum wid = true) : N6Core.Inv N l := by
  dsimp [checkWZMod] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hv := WTree.get_valid hwt wid
  rcases hv with h0 | ⟨hkl, hks, hka⟩
  · omega
  · exact ⟨(wt.get wid).2, by omega, by omega, hka, by rw [← t7_dot_eq_n6_dot, ← hsum]; exact h.2⟩

private lemma noForbDiffP_eq_true {p x : ℕ} {l : List ℕ}
    (h : ∀ y ∈ l, forbP p (x - y) = false) : noForbDiffP p x l = true := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp [noForbDiffP, h y (List.mem_cons_self ..), ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

private lemma verifyZMod7D1_zero_sound {N p : ℕ} {wt : WTree} (hwt : wt.valid = true)
    {depLen : ℕ} {l : List ℕ} {lsum lo hi : ℕ}
    (hlen : l.length = depLen) (hsum : lsum = l.sum)
    {st st' : List Char} (h : verifyZMod7D1 N p wt 0 depLen l lsum lo hi st = some st')
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hfx : forbP p x = false) (hfd : noForbDiffP p x l = true) : N6Core.Inv N (x :: l) := by
  dsimp [verifyZMod7D1] at h
  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (by omega))] at h
  refine loopRange_sound (P := fun y => forbP p y = false → noForbDiffP p y l = true → N6Core.Inv N (y :: l))
    ?_ (hi + 1 - lo) lo st st' h x hlo (by omega) hfx hfd
  intro y s s1 hstep hfy hfdy
  simp only [hfy, hfdy, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hr : readPair s with
  | none => simp [hr] at hstep
  | some pr =>
    rcases pr with ⟨wid, s2⟩
    simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hstep
    split_ifs at hstep with hchk
    exact checkWZMod_sound hwt (by omega) (by simp [hlen]) (by simp [hsum, add_comm]) hchk.2

private lemma verifyZMod7D1_succ_sound {N p : ℕ} {wt : WTree} (hwt : wt.valid = true)
    {dep depLen : ℕ} {l : List ℕ} {lsum lo hi : ℕ}
    (hlen : l.length = depLen) (hsum : lsum = l.sum)
    {st st' : List Char} (h : verifyZMod7D1 N p wt (dep + 1) depLen l lsum lo hi st = some st')
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi)
    (hfx : forbP p x = false) (hfd : noForbDiffP p x l = true) :
    N6Core.Inv N (x :: l) ∨
      ∃ s1 s2,
        let nextMax := if dep == 3 then min (N + 1 - x) (N - 1) else hi + dep + 1
        verifyZMod7D1 N p wt dep (depLen + 1) (x :: l) (lsum + x) (x + 1) (nextMax - dep) s1 = some s2 := by
  dsimp [verifyZMod7D1] at h
  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (by omega))] at h
  refine loopRange_sound (P := fun y => forbP p y = false → noForbDiffP p y l = true →
      N6Core.Inv N (y :: l) ∨ ∃ s1 s2,
        let nextMax := if dep == 3 then min (N + 1 - y) (N - 1) else hi + dep + 1
        verifyZMod7D1 N p wt dep (depLen + 1) (y :: l) (lsum + y) (y + 1) (nextMax - dep) s1 = some s2)
    ?_ (hi + 1 - lo) lo st st' h x hlo (by omega) hfx hfd
  intro y s s' hstep hfy hfdy
  simp only [hfy, hfdy, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hr : readPair s with
  | none => simp [hr] at hstep
  | some pr =>
    rcases pr with ⟨wid, s1⟩
    rw [hr] at hstep
    cases wid with
    | zero => exact Or.inr ⟨s1, s', hstep⟩
    | succ wid' =>
      simp only at hstep
      split_ifs at hstep with hchk
      exact Or.inl (checkWZMod_sound hwt (by omega) (by simp [hlen]) (by simp [hsum, add_comm]) hchk)

theorem checkCertZMod7D1Range_sound {N p loB2 hiB2 : ℕ} {wt : WTree} (hwt : wt.valid = true) {s : String}
    (hc : checkCertZMod7D1Range wt N p loB2 hiB2 s = true)
    {b2 b3 b4 b5 b6 : ℕ}
    (h2lo : loB2 ≤ b2) (h2hi : b2 ≤ hiB2) (h23 : b2 < b3) (h34 : b3 < b4)
    (h45 : b4 < b5) (h56 : b5 < b6) (h6N : b6 < N) (hrefl : b2 + b6 ≤ N + 1)
    (hfb : ∀ x ∈ ([b6, b5, b4, b3, b2, 1] : List ℕ), forbP p x = false)
    (hfdiff : ∀ a ∈ ([b6, b5, b4, b3, b2, 1] : List ℕ), ∀ b ∈ ([b6, b5, b4, b3, b2, 1] : List ℕ),
      b < a → forbP p (a - b) = false)
    (h2ge2 : 2 ≤ b2) :
    N6Core.Inv N [b6, b5, b4, b3, b2, 1] := by
  dsimp [checkCertZMod7D1Range] at hc
  cases hr : readPair s.toList with
  | none => simp [hr] at hc
  | some pr =>
    rcases pr with ⟨w0, rest⟩
    rw [hr] at hc
    cases w0 with
    | succ _ => simp at hc
    | zero =>
      cases hv : verifyZMod7D1 N p wt 4 1 [1] 1 loB2 hiB2 rest with
      | none => simp [hv] at hc
      | some rem =>
        have hfd2 : noForbDiffP p b2 [1] = true := noForbDiffP_eq_true (fun y hy => by
          rw [List.mem_singleton.mp hy]; exact hfdiff b2 (by simp) 1 (by simp) (by omega))
        rcases verifyZMod7D1_succ_sound hwt rfl rfl hv (x := b2) h2lo h2hi (hfb b2 (by simp)) hfd2 with
          hinv | ⟨s1, s2, hv3⟩
        · exact (((hinv.cons b3).cons b4).cons b5).cons b6
        simp only [beq_self_eq_true, ↓reduceIte] at hv3
        set M := min (N + 1 - b2) (N - 1)
        have hb6M : b6 ≤ M := by omega
        have hfd3 : noForbDiffP p b3 [b2, 1] = true := noForbDiffP_eq_true (fun y hy => by
          rcases List.mem_cons.mp hy with hy_eq | hy'
          · rw [hy_eq]; exact hfdiff b3 (by simp) b2 (by simp) (by omega)
          · rw [List.mem_singleton.mp hy']; exact hfdiff b3 (by simp) 1 (by simp) (by omega))
        rcases verifyZMod7D1_succ_sound hwt rfl (by simp [add_comm]) hv3 (x := b3) (by omega) (by omega) (hfb b3 (by simp)) hfd3 with
          hinv | ⟨s3, s4, hv2⟩
        · exact ((hinv.cons b4).cons b5).cons b6
        simp only [show (2 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv2
        rw [show M - 3 + 2 + 1 - 2 = M - 2 by omega] at hv2
        have hfd4 : noForbDiffP p b4 [b3, b2, 1] = true := noForbDiffP_eq_true (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl <;> exact hfdiff b4 (by simp) _ (by simp) (by omega))
        rcases verifyZMod7D1_succ_sound hwt rfl (by simp; ring) hv2 (x := b4) (by omega) (by omega) (hfb b4 (by simp)) hfd4 with
          hinv | ⟨s5, s6, hv1⟩
        · exact (hinv.cons b5).cons b6
        simp only [show (1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv1
        rw [show M - 2 + 1 + 1 - 1 = M - 1 by omega] at hv1
        have hfd5 : noForbDiffP p b5 [b4, b3, b2, 1] = true := noForbDiffP_eq_true (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> exact hfdiff b5 (by simp) _ (by simp) (by omega))
        rcases verifyZMod7D1_succ_sound hwt rfl (by simp; ring) hv1 (x := b5) (by omega) (by omega) (hfb b5 (by simp)) hfd5 with
          hinv | ⟨s7, s8, hv0⟩
        · exact hinv.cons b6
        simp only [show (0 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv0
        rw [show M - 1 + 0 + 1 - 0 = M by omega] at hv0
        have hfd6 : noForbDiffP p b6 [b5, b4, b3, b2, 1] = true := noForbDiffP_eq_true (fun y hy => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact hfdiff b6 (by simp) _ (by simp) (by omega))
        exact verifyZMod7D1_zero_sound hwt rfl (by simp; ring) hv0 (x := b6) (by omega) hb6M (hfb b6 (by simp)) hfd6

/-! ### Section 3: Algebraic Elimination of `d > 1` + `d = 1` Normal Form for `N = m * p ∈ {92..95}` -/

/-- If `N = m * p` with `p` prime, `m ∈ {2, 3, 4, 5}`, `q` prime dividing `m` such that
every `1 < d ∣ m` satisfies `q ∣ d`, and `N / q < 92`, then any valid 7-tuple in `ZMod N`
with `ord(g r - g s) ≥ 6` MUST have some pair `(r0, r1)` with `Nat.Coprime (g r1 - g r0).val N`! -/
private lemma exists_coprime_diff_of_ord6 {N m p q : ℕ}
    (hN : N = m * p) (hp : Nat.Prime p) (hm : 2 ≤ m ∧ m ≤ 5)
    (hq_prime : Nat.Prime q) (hq_m : q ∣ m) (hq_all : ∀ k, k ∣ m → 1 < k → q ∣ k)
    (hNq : N / q < 92)
    (g : Fin 7 → ZMod N) (hg : ValidTuple g)
    (hord : ∀ r s : Fin 7, r ≠ s →
      2 • (g r - g s) ≠ 0 ∧ 3 • (g r - g s) ≠ 0 ∧ 4 • (g r - g s) ≠ 0 ∧ 5 • (g r - g s) ≠ 0) :
    ∃ r0 r1 : Fin 7, r0 ≠ r1 ∧ Nat.Coprime (g r1 - g r0).val N := by
  classical
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos (by omega) hp.pos
  haveI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  by_contra hno
  push Not at hno
  -- Every `g k - g 0` (`k ≠ 0`) has `q ∣ (g k - g 0).val`, hence lies in the subgroup `H = {x | (N / q) • x = 0}`!
  have hq_N : q ∣ N := hN ▸ dvd_mul_of_dvd_left hq_m p
  have hq_dvd_diff : ∀ k : Fin 7, q ∣ (g k - g 0).val := by
    intro k
    by_cases hk0 : k = 0
    · subst hk0; simp
    · have hnot_cop : ¬ Nat.Coprime (g k - g 0).val N := hno 0 k (Ne.symm hk0)
      have hgt1 : 1 < Nat.gcd (g k - g 0).val N := by
        have hpos : 0 < Nat.gcd (g k - g 0).val N := Nat.gcd_pos_of_pos_right _ hNpos
        have hne1 : Nat.gcd (g k - g 0).val N ≠ 1 := hnot_cop
        omega
      -- `p` cannot divide `(g k - g 0).val`, otherwise `m • (g k - g 0) = 0`!
      have hp_ndvd : ¬ p ∣ (g k - g 0).val := by
        intro hpd
        have hNdvd : N ∣ m * (g k - g 0).val := by
          obtain ⟨t, ht⟩ := hpd; refine ⟨t, ?_⟩
          calc m * (g k - g 0).val = m * (p * t) := by rw [ht]
            _ = (m * p) * t := by ring
            _ = N * t := by rw [← hN]
        have hm0 : m • (g k - g 0) = 0 := by
          rw [← ZMod.natCast_zmod_val (g k - g 0), nsmul_eq_mul, ← Nat.cast_mul]
          exact (ZMod.natCast_eq_zero_iff _ _).mpr hNdvd
        have ho := hord k 0 hk0
        have hm1 := hm.1; have hm2 := hm.2
        interval_cases m
        · exact ho.1 hm0
        · exact ho.2.1 hm0
        · exact ho.2.2.1 hm0
        · exact ho.2.2.2 hm0
      -- Since `p` is prime and `¬ p ∣ val`, `gcd(val, m * p) = gcd(val, m)`!
      have hcop_p : Nat.Coprime (g k - g 0).val p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
      have hgcd_m : Nat.gcd (g k - g 0).val N = Nat.gcd (g k - g 0).val m := by
        let v := (g k - g 0).val
        have hcop_v : Nat.Coprime v p := hcop_p
        change Nat.gcd v N = Nat.gcd v m
        rw [hN, Nat.gcd_comm v (m * p), hcop_v.symm.gcd_mul_right_cancel m, Nat.gcd_comm]
      rw [hgcd_m] at hgt1
      exact dvd_trans (hq_all _ (Nat.gcd_dvd_right _ _) hgt1) (Nat.gcd_dvd_left _ _)
  -- Map `k ↦ g k - g 0` into `ZMod (N / q)` via `x ↦ (x.val / q : ZMod (N / q))`? Even cleaner: subgroup `H`!
  let H : AddSubgroup (ZMod N) :=
    { carrier := {x : ZMod N | (N / q) • x = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by change (N / q) • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by change (N / q) • (-x) = 0; rw [smul_neg, hx, neg_zero] }
  have hmemH : ∀ k : Fin 7, g k - g 0 ∈ H := fun k => by
    change (N / q) • (g k - g 0) = 0
    obtain ⟨t, ht⟩ := hq_dvd_diff k
    have hNdvd : N ∣ (N / q) * (g k - g 0).val := by
      refine ⟨t, ?_⟩
      calc (N / q) * (g k - g 0).val = (N / q) * (q * t) := by rw [ht]
        _ = (N / q * q) * t := by ring
        _ = N * t := by rw [Nat.div_mul_cancel hq_N]
    rw [← ZMod.natCast_zmod_val (g k - g 0), nsmul_eq_mul, ← Nat.cast_mul]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hNdvd
  let h : Fin 7 → H := fun k => ⟨g k - g 0, hmemH k⟩
  have hh_val : ValidTuple h := by
    intro c hc hsum
    have hg0 : ValidTuple (fun i => g i + (-g 0)) := validTuple_add_const hg (-g 0)
    apply hg0 c hc
    have hval := congrArg Subtype.val hsum
    simpa [h, sub_eq_add_neg] using hval
  have hh_no2 : ∀ r s : Fin 7, r ≠ s → 2 • (h r - h s) ≠ 0 := by
    intro r s hrs h0
    apply (hord r s hrs).1
    have hval := congrArg Subtype.val h0
    have hsub : (g r - g 0) - (g s - g 0) = g r - g s := by abel
    simpa [h, hsub] using hval
  have hcardH : Fintype.card H ≤ N / q := by
    -- Inject `H` into `Fin (N / q)` via `x ↦ ⟨x.val.val / q, ...⟩`
    have hq_mem : ∀ x : H, q ∣ x.val.val := by
      intro ⟨x, hx⟩
      change (N / q) • x = 0 at hx
      rw [← ZMod.natCast_zmod_val x, nsmul_eq_mul, ← Nat.cast_mul] at hx
      have hdvd : N ∣ (N / q) * x.val := (ZMod.natCast_eq_zero_iff _ _).mp hx
      have hNq_pos : 0 < N / q := Nat.div_pos (Nat.le_of_dvd hNpos hq_N) hq_prime.pos
      obtain ⟨t, ht⟩ := hdvd
      refine ⟨t, ?_⟩
      have h1 : (N / q) * x.val = (N / q) * (q * t) := by
        calc (N / q) * x.val = N * t := ht
          _ = (N / q * q) * t := by rw [Nat.div_mul_cancel hq_N]
          _ = (N / q) * (q * t) := by ring
      exact Nat.eq_of_mul_eq_mul_left hNq_pos h1
    let emb : H → Fin (N / q) := fun x => ⟨x.val.val / q, by
      have hlt : x.val.val < N := ZMod.val_lt _
      have hmul : q * (N / q) = N := Nat.mul_div_cancel' hq_N
      exact Nat.div_lt_of_lt_mul (by linarith)⟩
    have hinj : Function.Injective emb := by
      intro x y hxy
      have hdiv : x.val.val / q = y.val.val / q := congrArg Fin.val hxy
      have hveq : x.val.val = y.val.val := by
        rw [← Nat.mul_div_cancel' (hq_mem x), ← Nat.mul_div_cancel' (hq_mem y), hdiv]
      exact Subtype.ext (ZMod.val_injective N hveq)
    simpa using Fintype.card_le_of_injective emb hinj
  have h92 := no_two_torsion_diff_twentythree_sixteenths_gap 7 (by decide) h hh_val hh_no2
  omega

theorem not_validTuple_zmod7_of_cover (N m p q : ℕ)
    (hN : N = m * p) (hp : Nat.Prime p) (hm : 2 ≤ m ∧ m ≤ 5)
    (hq_prime : Nat.Prime q) (hq_m : q ∣ m) (hNq : N / q < 92)
    (g : Fin 7 → ZMod N) (hg : ValidTuple g)
    (hord : ∀ r s : Fin 7, r ≠ s →
      2 • (g r - g s) ≠ 0 ∧ 3 • (g r - g s) ≠ 0 ∧ 4 • (g r - g s) ≠ 0 ∧ 5 • (g r - g s) ≠ 0)
    (wt : WTree) (hwt : wt.valid = true)
    (hcover : ∀ b2, 2 ≤ b2 → b2 ≤ (N + 1) / 2 →
      ∃ lo hi s, lo ≤ b2 ∧ b2 ≤ hi ∧ checkCertZMod7D1Range wt N p lo hi s = true) : False := by
  classical
  have hq_all : ∀ k, k ∣ m → 1 < k → q ∣ k := by
    have hm1 := hm.1; have hm2 := hm.2
    have hq_le : q ≤ m := Nat.le_of_dvd (by omega) hq_m
    interval_cases m <;> interval_cases q <;>
      first
      | exact absurd hq_prime (by decide)
      | exact absurd hq_m (by decide)
      | (intro k hk hk1; have hk_le : k ≤ _ := Nat.le_of_dvd (by omega) hk; interval_cases k <;> omega)
  obtain ⟨r0, r1, hr_ne, hcop⟩ := exists_coprime_diff_of_ord6 hN hp hm hq_prime hq_m hq_all hNq g hg hord
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos (by omega) hp.pos
  haveI : NeZero N := ⟨Nat.ne_of_gt hNpos⟩
  have hunit_diff : IsUnit (g r1 - g r0) := by
    rw [← ZMod.natCast_zmod_val (g r1 - g r0)]
    exact (ZMod.isUnit_iff_coprime _ N).mpr hcop
  obtain ⟨u, hu_inv⟩ := hunit_diff.exists_left_inv
  have hu_unit : IsUnit u := ⟨⟨u, g r1 - g r0, hu_inv, by rw [mul_comm]; exact hu_inv⟩, rfl⟩
  let g1 : Fin 7 → ZMod N := fun i => u * (g i + (-g r0))
  have hg1 : ValidTuple g1 := validTuple_unit_mul (validTuple_add_const hg (-g r0)) hu_unit
  have hg1_inj : Function.Injective g1 := validTuple_injective g1 hg1
  have hg1_ord : ∀ r s : Fin 7, r ≠ s →
      2 • (g1 r - g1 s) ≠ 0 ∧ 3 • (g1 r - g1 s) ≠ 0 ∧ 4 • (g1 r - g1 s) ≠ 0 ∧ 5 • (g1 r - g1 s) ≠ 0 := by
    intro r s hrs
    have hdiff : g1 r - g1 s = u * (g r - g s) := by dsimp [g1]; ring
    have hkill : ∀ k : ℕ, k • (g r - g s) ≠ 0 → k • (g1 r - g1 s) ≠ 0 := fun k hk h0 => by
      rw [hdiff, nsmul_eq_mul, ← mul_assoc, mul_comm (k : ZMod N) u, mul_assoc, ← nsmul_eq_mul] at h0
      obtain ⟨v, hv⟩ := hu_unit.exists_left_inv
      have := congrArg (v * ·) h0
      rw [← mul_assoc, hv, one_mul, mul_zero] at this; exact hk this
    exact ⟨hkill 2 (hord r s hrs).1, hkill 3 (hord r s hrs).2.1,
      hkill 4 (hord r s hrs).2.2.1, hkill 5 (hord r s hrs).2.2.2⟩
  have hg1_r0 : g1 r0 = 0 := by simp [g1]
  have hg1_r1 : g1 r1 = 1 := by
    have : g r1 + -g r0 = g r1 - g r0 := (sub_eq_add_neg _ _).symm
    dsimp [g1]; rw [this, hu_inv]
  have hrem_card : ((Finset.univ : Finset (Fin 7)).erase r0 |>.erase r1).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let e5 := Finset.equivFinOfCardEq hrem_card
  let idx5 : Fin 5 → Fin 7 := fun k => (e5.symm k).val
  have hidx5_inj : Function.Injective idx5 := fun a b h => e5.symm.injective (Subtype.ext h)
  have hidx5_ne0 : ∀ k, idx5 k ≠ r0 := fun k => (Finset.mem_erase.mp (Finset.mem_erase.mp (e5.symm k).property).2).1
  have hidx5_ne1 : ∀ k, idx5 k ≠ r1 := fun k => (Finset.mem_erase.mp (e5.symm k).property).1
  let σ5 : Equiv.Perm (Fin 5) := Tuple.sort (fun k => (g1 (idx5 k)).val)
  let seq : Fin 5 → Fin 7 := fun k => idx5 (σ5 k)
  let b : Fin 5 → ℕ := fun k => (g1 (seq k)).val
  have hb_sm : StrictMono b :=
    (Tuple.monotone_sort (fun k => (g1 (idx5 k)).val)).strictMono_of_injective (fun i j hij =>
      σ5.injective (hidx5_inj (hg1_inj (ZMod.val_injective N hij))))
  let fn7 : Fin 7 → Fin 7 := ![r0, r1, seq 0, seq 1, seq 2, seq 3, seq 4]
  have hfn7_inj : Function.Injective fn7 := by
    intro i j hij
    have hseq_inj : Function.Injective seq := hidx5_inj.comp σ5.injective
    have hseq_ne0 : ∀ k, seq k ≠ r0 := fun k => hidx5_ne0 (σ5 k)
    have hseq_ne1 : ∀ k, seq k ≠ r1 := fun k => hidx5_ne1 (σ5 k)
    fin_cases i <;> fin_cases j <;> dsimp [fn7] at hij ⊢
    all_goals first
      | rfl | exact absurd hij hr_ne | exact absurd hij.symm hr_ne
      | exact absurd hij (hseq_ne0 _) | exact absurd hij.symm (hseq_ne0 _)
      | exact absurd hij (hseq_ne1 _) | exact absurd hij.symm (hseq_ne1 _)
      | (have := hseq_inj hij; omega)
  let π : Equiv.Perm (Fin 7) := Equiv.ofBijective fn7 (Finite.injective_iff_bijective.mp hfn7_inj)
  have hg2 : ValidTuple (![(0 : ZMod N), (1 : ZMod N), (b 0 : ZMod N), (b 1 : ZMod N),
      (b 2 : ZMod N), (b 3 : ZMod N), (b 4 : ZMod N)]) := by
    have hcomp : ValidTuple (fun i => g1 (π i)) := validTuple_comp_perm hg1 π
    have heq : (fun i => g1 (π i)) = ![(0 : ZMod N), (1 : ZMod N), (b 0 : ZMod N), (b 1 : ZMod N),
        (b 2 : ZMod N), (b 3 : ZMod N), (b 4 : ZMod N)] := by
      ext i; fin_cases i <;> simp [π, fn7, hg1_r0, hg1_r1, b]
    rwa [heq] at hcomp
  have hb_pos : ∀ k : Fin 5, 0 < b k := fun k =>
    Nat.pos_of_ne_zero (fun h0 => hidx5_ne0 (σ5 k) (hg1_inj (by rw [hg1_r0]; exact (ZMod.val_eq_zero _).mp h0)))
  have hb_ne1 : ∀ k : Fin 5, b k ≠ 1 := fun k h =>
    hidx5_ne1 (σ5 k) (hg1_inj (by rw [hg1_r1, ← ZMod.natCast_zmod_val (g1 (seq k))]; exact (congrArg Nat.cast h).trans Nat.cast_one))
  have hb_lt : ∀ k : Fin 5, b k < N := fun k => ZMod.val_lt _
  have h2 : 2 ≤ b 0 := by have := hb_pos 0; have := hb_ne1 0; omega
  have h23 : b 0 < b 1 := hb_sm (by decide)
  have h34 : b 1 < b 2 := hb_sm (by decide)
  have h45 : b 2 < b 3 := hb_sm (by decide)
  have h56 : b 3 < b 4 := hb_sm (by decide)
  have h6N : b 4 < N := hb_lt 4
  have hclose : ∀ (x2 x3 x4 x5 x6 : ℕ), 2 ≤ x2 → x2 < x3 → x3 < x4 → x4 < x5 → x5 < x6 →
      x6 < N → x2 + x6 ≤ N + 1 →
      (∀ x ∈ ([x6, x5, x4, x3, x2, 1] : List ℕ), forbP p x = false) →
      (∀ a ∈ ([x6, x5, x4, x3, x2, 1] : List ℕ), ∀ c ∈ ([x6, x5, x4, x3, x2, 1] : List ℕ),
        c < a → forbP p (a - c) = false) →
      ValidTuple (![(0 : ZMod N), (1 : ZMod N), (x2 : ZMod N), (x3 : ZMod N),
        (x4 : ZMod N), (x5 : ZMod N), (x6 : ZMod N)]) → False := by
    intro x2 x3 x4 x5 x6 hx2 hx23 hx34 hx45 hx56 hx6N hrefl hfb hfdiff hval
    obtain ⟨lo, hi, s, hlo, hhi, hcs⟩ := hcover x2 hx2 (by omega)
    have hinv : N6Core.Inv N [x6, x5, x4, x3, x2, 1] :=
      checkCertZMod7D1Range_sound hwt hcs hlo hhi hx23 hx34 hx45 hx56 hx6N hrefl hfb hfdiff hx2
    exact not_validTuple_of_inv_six hinv (by simpa using hval)
  have hforb_pair : ∀ (f : Fin 7 → ZMod N),
      (∀ r s : Fin 7, r ≠ s → 2 • (f r - f s) ≠ 0 ∧ 3 • (f r - f s) ≠ 0 ∧ 4 • (f r - f s) ≠ 0 ∧ 5 • (f r - f s) ≠ 0) →
      ∀ r s : Fin 7, r ≠ s → ∀ x : ℕ, 0 < x → (x : ZMod N) = f r - f s → forbP p x = false := by
    intro f hfo r s hrs x _ hx
    have ho := hfo r s hrs; rw [← hx] at ho
    exact not_forbP_of_ord6 hN hm ho.1 ho.2.1 ho.2.2.1 ho.2.2.2
  by_cases hrefl : b 0 + b 4 ≤ N + 1
  · refine hclose (b 0) (b 1) (b 2) (b 3) (b 4) h2 h23 h34 h45 h56 h6N hrefl ?_ ?_ hg2
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hforb_pair g1 hg1_ord (seq 4) r0 (hidx5_ne0 _) _ (hb_pos 4) (by simp [b, hg1_r0])
      · exact hforb_pair g1 hg1_ord (seq 3) r0 (hidx5_ne0 _) _ (hb_pos 3) (by simp [b, hg1_r0])
      · exact hforb_pair g1 hg1_ord (seq 2) r0 (hidx5_ne0 _) _ (hb_pos 2) (by simp [b, hg1_r0])
      · exact hforb_pair g1 hg1_ord (seq 1) r0 (hidx5_ne0 _) _ (hb_pos 1) (by simp [b, hg1_r0])
      · exact hforb_pair g1 hg1_ord (seq 0) r0 (hidx5_ne0 _) _ (hb_pos 0) (by simp [b, hg1_r0])
      · exact hforb_pair g1 hg1_ord r1 r0 hr_ne.symm 1 (by decide) (by simp [hg1_r0, hg1_r1])
    · intro x hx y hy hyx
      have hmem_cast : ∀ z ∈ ([b 4, b 3, b 2, b 1, b 0, 1] : List ℕ), ∃ r : Fin 7, g1 r = (z : ZMod N) := by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨seq 4, by simp [b]⟩
        · exact ⟨seq 3, by simp [b]⟩
        · exact ⟨seq 2, by simp [b]⟩
        · exact ⟨seq 1, by simp [b]⟩
        · exact ⟨seq 0, by simp [b]⟩
        · exact ⟨r1, by simp [hg1_r1]⟩
      obtain ⟨rx, hrx⟩ := hmem_cast x hx; obtain ⟨ry, hry⟩ := hmem_cast y hy
      have hxN : x < N := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hrne : rx ≠ ry := fun h => by
        rw [h] at hrx
        have heq := (ZMod.natCast_eq_natCast_iff' x y N).mp (hrx.symm.trans hry)
        rw [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt (by omega : y < N)] at heq; omega
      exact hforb_pair g1 hg1_ord rx ry hrne (x - y) (by omega)
        (by rw [hrx, hry, Nat.cast_sub (le_of_lt hyx)])
  · let c0 := N + 1 - b 4; let c1 := N + 1 - b 3; let c2 := N + 1 - b 2
    let c3 := N + 1 - b 1; let c4 := N + 1 - b 0
    have hg2_refl : ValidTuple (![(0 : ZMod N), (1 : ZMod N), (c0 : ZMod N), (c1 : ZMod N),
        (c2 : ZMod N), (c3 : ZMod N), (c4 : ZMod N)]) := by
      have hneg := validTuple_add_const (validTuple_neg hg2) (1 : ZMod N)
      let τ : Equiv.Perm (Fin 7) :=
        { toFun := ![1, 0, 6, 5, 4, 3, 2], invFun := ![1, 0, 6, 5, 4, 3, 2],
          left_inv := by decide, right_inv := by decide }
      have hcomp : ValidTuple (fun i => (fun j => -((![(0 : ZMod N), (1 : ZMod N), (b 0 : ZMod N), (b 1 : ZMod N),
          (b 2 : ZMod N), (b 3 : ZMod N), (b 4 : ZMod N)] j)) + 1) (τ i)) := validTuple_comp_perm hneg τ
      have hcast_c : ∀ k : Fin 5, ((N + 1 - b k : ℕ) : ZMod N) = -(b k : ZMod N) + 1 := fun k => by
        rw [Nat.cast_sub (by have := hb_lt k; omega), Nat.cast_add, ZMod.natCast_self, zero_add]; ring
      have heq : (fun i => (fun j => -((![(0 : ZMod N), (1 : ZMod N), (b 0 : ZMod N), (b 1 : ZMod N),
          (b 2 : ZMod N), (b 3 : ZMod N), (b 4 : ZMod N)] j)) + 1) (τ i)) =
          ![(0 : ZMod N), (1 : ZMod N), (c0 : ZMod N), (c1 : ZMod N),
            (c2 : ZMod N), (c3 : ZMod N), (c4 : ZMod N)] := by
        ext i; fin_cases i <;> simp [τ, c0, c1, c2, c3, c4, hcast_c]
      rwa [heq] at hcomp
    let g3 : Fin 7 → ZMod N := fun i => -g1 i + 1
    have hg3_ord : ∀ r s : Fin 7, r ≠ s →
        2 • (g3 r - g3 s) ≠ 0 ∧ 3 • (g3 r - g3 s) ≠ 0 ∧ 4 • (g3 r - g3 s) ≠ 0 ∧ 5 • (g3 r - g3 s) ≠ 0 := by
      intro r s hrs; rw [show g3 r - g3 s = g1 s - g1 r by dsimp [g3]; abel]; exact hg1_ord s r hrs.symm
    have hc_cast : ∀ k : Fin 5, ((N + 1 - b k : ℕ) : ZMod N) = g3 (seq k) := fun k => by
      rw [Nat.cast_sub (by have := hb_lt k; omega), Nat.cast_add, ZMod.natCast_self, zero_add]
      dsimp [g3, b]; rw [ZMod.natCast_zmod_val]; ring
    have hg3_r1 : g3 r1 = 0 := by dsimp [g3]; rw [hg1_r1]; simp
    have hg3_r0 : g3 r0 = 1 := by dsimp [g3]; rw [hg1_r0]; simp
    refine hclose c0 c1 c2 c3 c4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ ?_ hg2_refl
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hforb_pair g3 hg3_ord (seq 0) r1 (hidx5_ne1 _) _ (by omega) (by rw [hc_cast 0, hg3_r1, sub_zero])
      · exact hforb_pair g3 hg3_ord (seq 1) r1 (hidx5_ne1 _) _ (by omega) (by rw [hc_cast 1, hg3_r1, sub_zero])
      · exact hforb_pair g3 hg3_ord (seq 2) r1 (hidx5_ne1 _) _ (by omega) (by rw [hc_cast 2, hg3_r1, sub_zero])
      · exact hforb_pair g3 hg3_ord (seq 3) r1 (hidx5_ne1 _) _ (by omega) (by rw [hc_cast 3, hg3_r1, sub_zero])
      · exact hforb_pair g3 hg3_ord (seq 4) r1 (hidx5_ne1 _) _ (by omega) (by rw [hc_cast 4, hg3_r1, sub_zero])
      · exact hforb_pair g3 hg3_ord r0 r1 hr_ne 1 (by decide) (by rw [hg3_r0, hg3_r1, sub_zero]; simp)
    · intro x hx y hy hyx
      have hmem_cast : ∀ z ∈ ([c4, c3, c2, c1, c0, 1] : List ℕ), ∃ r : Fin 7, g3 r = (z : ZMod N) := by
        intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨seq 0, (hc_cast 0).symm⟩
        · exact ⟨seq 1, (hc_cast 1).symm⟩
        · exact ⟨seq 2, (hc_cast 2).symm⟩
        · exact ⟨seq 3, (hc_cast 3).symm⟩
        · exact ⟨seq 4, (hc_cast 4).symm⟩
        · exact ⟨r0, by simp [hg3_r0]⟩
      obtain ⟨rx, hrx⟩ := hmem_cast x hx; obtain ⟨ry, hry⟩ := hmem_cast y hy
      have hxN : x < N := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      have hrne : rx ≠ ry := fun h => by
        rw [h] at hrx
        have heq := (ZMod.natCast_eq_natCast_iff' x y N).mp (hrx.symm.trans hry)
        rw [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt (by omega : y < N)] at heq; omega
      exact hforb_pair g3 hg3_ord rx ry hrne (x - y) (by omega)
        (by rw [hrx, hry, Nat.cast_sub (le_of_lt hyx)])

/-! ### Section 4: Pure-GMP `G92 = ZMod 2 × ZMod 2 × ZMod 23` Verifier & Normal Form -/

def decode92 (x : ℕ) : G92 :=
  (((x / 46 : ℕ) : ZMod 2), (((x / 23) % 2 : ℕ) : ZMod 2), ((x % 23 : ℕ) : ZMod 23))

private lemma dot_map_eq_dotF (f : ℕ → ℕ) (ks l : List ℕ) :
    dot ks (l.map f) = dotF f ks l := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    cases l with
    | nil => rfl
    | cons x xs => simp [dot, dotF, ih]

private lemma sum_map_eq_sumF (f : ℕ → ℕ) (l : List ℕ) :
    (l.map f).sum = sumF f l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sumF, ih]

private lemma sumSmul_decode92 (ks l : List ℕ) :
    sumSmul decode92 ks l =
      (((dotF (fun x => x / 46) ks l : ℕ) : ZMod 2),
       ((dotF (fun x => (x / 23) % 2) ks l : ℕ) : ZMod 2),
       ((dotF (fun x => x % 23) ks l : ℕ) : ZMod 23)) := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [sumSmul, dotF, ih xs, decode92]
      apply Prod.ext
      · simp [nsmul_eq_mul]
      · apply Prod.ext <;> simp [nsmul_eq_mul]

private lemma sumList_decode92 (l : List ℕ) :
    sumList decode92 l =
      (((sumF (fun x => x / 46) l : ℕ) : ZMod 2),
       ((sumF (fun x => (x / 23) % 2) l : ℕ) : ZMod 2),
       ((sumF (fun x => x % 23) l : ℕ) : ZMod 23)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, sumF, ih, decode92]
    apply Prod.ext
    · simp
    · apply Prod.ext <;> simp

theorem checkWG92_sound {wt : WTree} (hwt : wt.valid = true) {depLen : ℕ} {l l0 l1 l2 : List ℕ}
    {s0 s1 s2 wid : ℕ} (hpos : 0 < depLen) (hlen : l.length = depLen)
    (hl0 : l0 = l.map (fun x => x / 46)) (hl1 : l1 = l.map (fun x => (x / 23) % 2))
    (hl2 : l2 = l.map (fun x => x % 23))
    (hs0 : s0 = l0.sum) (hs1 : s1 = l1.sum) (hs2 : s2 = l2.sum)
    (h : checkWG92 wt depLen l0 l1 l2 s0 s1 s2 wid = true) : InvG decode92 l := by
  dsimp [checkWG92] at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hv := WTree.get_valid hwt wid
  rcases hv with h0 | ⟨hkl, hks, hka⟩
  · omega
  · refine ⟨(wt.get wid).2, by omega, by omega, hka, ?_⟩
    rw [sumSmul_decode92, sumList_decode92]
    subst hl0 hl1 hl2 hs0 hs1 hs2
    rw [dot_map_eq_dotF, sum_map_eq_sumF] at h
    rw [dot_map_eq_dotF, sum_map_eq_sumF] at h
    rw [dot_map_eq_dotF, sum_map_eq_sumF] at h
    exact Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h.1.1.2)
      (Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h.1.2)
        ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h.2))

private lemma decode_vc_parts {v c : ℕ} (hc : c < 23) :
    (v * 23 + c) / 46 = v / 2 ∧ ((v * 23 + c) / 23) % 2 = v % 2 ∧ (v * 23 + c) % 23 = c := by
  exact ⟨by omega, by omega, by omega⟩

private lemma verifyG92_zero_sound {wt : WTree} (hwt : wt.valid = true) {b1 depLen : ℕ}
    {l l0 l1 l2 : List ℕ} {s0 s1 s2 lo hi : ℕ}
    (hlen : l.length = depLen)
    (hl0 : l0 = l.map (fun x => x / 46)) (hl1 : l1 = l.map (fun x => (x / 23) % 2))
    (hl2 : l2 = l.map (fun x => x % 23))
    (hs0 : s0 = l0.sum) (hs1 : s1 = l1.sum) (hs2 : s2 = l2.sum)
    {st st' : List Char}
    (h : verifyG92 wt b1 0 depLen l0 l1 l2 s0 s1 s2 lo hi st = some st')
    {c v : ℕ} (hlo : lo ≤ c) (hhi : c ≤ hi) (hc23 : c < 23) (hv : v < 4) :
    InvG decode92 ((v * 23 + c) :: l) := by
  dsimp [verifyG92] at h
  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (by omega))] at h
  refine loopRange_sound (P := fun c' => c' < 23 → ∀ v' < 4, InvG decode92 ((v' * 23 + c') :: l))
    ?_ (hi + 1 - lo) lo st st' h c hlo (by omega) hc23 v hv
  intro c' s s1_ hstep hc'23 v' hv'
  refine loopRange_sound (P := fun v'' => InvG decode92 ((v'' * 23 + c') :: l))
    ?_ 4 0 s s1_ hstep v' (by omega) (by omega)
  intro v'' s0_ s2_ hstep2
  cases hr : readPair s0_ with
  | none => simp [hr] at hstep2
  | some pr =>
    rcases pr with ⟨wid, s3⟩
    simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hstep2
    split_ifs at hstep2 with hchk
    obtain ⟨hd0, hd1, hd2⟩ := decode_vc_parts (v := v'') hc'23
    exact checkWG92_sound hwt (by omega) (by simp [hlen])
      (by simp [hl0, hd0]) (by simp [hl1, hd1]) (by simp [hl2, hd2])
      (by simp [hs0, add_comm]) (by simp [hs1, add_comm]) (by simp [hs2, add_comm]) hchk.2

private lemma verifyG92_succ_sound {wt : WTree} (hwt : wt.valid = true) {b1 dep depLen : ℕ}
    {l l0 l1 l2 : List ℕ} {s0 s1 s2 lo hi : ℕ}
    (hlen : l.length = depLen)
    (hl0 : l0 = l.map (fun x => x / 46)) (hl1 : l1 = l.map (fun x => (x / 23) % 2))
    (hl2 : l2 = l.map (fun x => x % 23))
    (hs0 : s0 = l0.sum) (hs1 : s1 = l1.sum) (hs2 : s2 = l2.sum)
    {st st' : List Char}
    (h : verifyG92 wt b1 (dep + 1) depLen l0 l1 l2 s0 s1 s2 lo hi st = some st')
    {c v : ℕ} (hlo : lo ≤ c) (hhi : c ≤ hi) (hc23 : c < 23)
    (hv : v < (if dep == 3 then (if b1 == 1 then 2 else 3) else 4)) :
    InvG decode92 ((v * 23 + c) :: l) ∨
      ∃ st1 st2,
        let nextMax := if dep == 3 then min (24 - c) 22 else hi + dep + 1
        verifyG92 wt b1 dep (depLen + 1)
          ((v / 2) :: l0) ((v % 2) :: l1) (c :: l2)
          (s0 + v / 2) (s1 + v % 2) (s2 + c) (c + 1) (nextMax - dep) st1 = some st2 := by
  dsimp [verifyG92] at h
  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (by omega))] at h
  set vmax := if dep == 3 then (if b1 == 1 then 2 else 3) else 4
  refine loopRange_sound (P := fun c' => c' < 23 → ∀ v' < vmax,
      InvG decode92 ((v' * 23 + c') :: l) ∨
        ∃ st1 st2,
          let nextMax := if dep == 3 then min (24 - c') 22 else hi + dep + 1
          verifyG92 wt b1 dep (depLen + 1)
            ((v' / 2) :: l0) ((v' % 2) :: l1) (c' :: l2)
            (s0 + v' / 2) (s1 + v' % 2) (s2 + c') (c' + 1) (nextMax - dep) st1 = some st2)
    ?_ (hi + 1 - lo) lo st st' h c hlo (by omega) hc23 v hv
  intro c' s s1_ hstep hc'23 v' hv'
  refine loopRange_sound (P := fun v'' =>
      InvG decode92 ((v'' * 23 + c') :: l) ∨
        ∃ st1 st2,
          let nextMax := if dep == 3 then min (24 - c') 22 else hi + dep + 1
          verifyG92 wt b1 dep (depLen + 1)
            ((v'' / 2) :: l0) ((v'' % 2) :: l1) (c' :: l2)
            (s0 + v'' / 2) (s1 + v'' % 2) (s2 + c') (c' + 1) (nextMax - dep) st1 = some st2)
    ?_ vmax 0 s s1_ hstep v' (by omega) (by omega)
  intro v'' s0_ s2_ hstep2
  cases hr : readPair s0_ with
  | none => simp [hr] at hstep2
  | some pr =>
    rcases pr with ⟨wid, s3⟩
    rw [hr] at hstep2
    cases wid with
    | zero => exact Or.inr ⟨s3, s2_, hstep2⟩
    | succ wid' =>
      simp only at hstep2
      split_ifs at hstep2 with hchk
      obtain ⟨hd0, hd1, hd2⟩ := decode_vc_parts (v := v'') hc'23
      exact Or.inl (checkWG92_sound hwt (by omega) (by simp [hlen])
        (by simp [hl0, hd0]) (by simp [hl1, hd1]) (by simp [hl2, hd2])
        (by simp [hs0, add_comm]) (by simp [hs1, add_comm]) (by simp [hs2, add_comm]) hchk)

theorem checkCertG92Range_sound {wt : WTree} (hwt : wt.valid = true) {b1 loC2 hiC2 : ℕ}
    {s : String} (hc : checkCertG92Range wt b1 loC2 hiC2 s = true)
    {v2 v3 v4 v5 v6 c2 c3 c4 c5 c6 : ℕ}
    (hv2 : v2 < (if b1 == 1 then 2 else 3)) (hv3 : v3 < 4) (hv4 : v4 < 4) (hv5 : v5 < 4) (hv6 : v6 < 4)
    (hc2lo : loC2 ≤ c2) (hc2hi : c2 ≤ hiC2) (hc23 : c2 < c3) (hc34 : c3 < c4)
    (hc45 : c4 < c5) (hc56 : c5 < c6) (hc6 : c6 < 23) (hrefl : c2 + c6 ≤ 24) :
    InvG decode92 [v6 * 23 + c6, v5 * 23 + c5, v4 * 23 + c4, v3 * 23 + c3, v2 * 23 + c2, b1] := by
  dsimp [checkCertG92Range] at hc
  cases hr : readPair s.toList with
  | none => simp [hr] at hc
  | some pr =>
    rcases pr with ⟨w0, rest⟩
    rw [hr] at hc
    cases w0 with
    | succ _ => simp at hc
    | zero =>
      cases hv4' : verifyG92 wt b1 4 1 [b1 / 46] [(b1 / 23) % 2] [b1 % 23] (b1 / 46) ((b1 / 23) % 2) (b1 % 23) loC2 hiC2 rest with
      | none => simp [hv4'] at hc
      | some rem =>
        have hc2_23 : c2 < 23 := by omega
        have hc3_23 : c3 < 23 := by omega
        have hc4_23 : c4 < 23 := by omega
        have hc5_23 : c5 < 23 := by omega
        obtain ⟨d20, d21, d22⟩ := decode_vc_parts (v := v2) hc2_23
        obtain ⟨d30, d31, d32⟩ := decode_vc_parts (v := v3) hc3_23
        obtain ⟨d40, d41, d42⟩ := decode_vc_parts (v := v4) hc4_23
        obtain ⟨d50, d51, d52⟩ := decode_vc_parts (v := v5) hc5_23
        rcases verifyG92_succ_sound hwt (l := [b1]) rfl rfl rfl rfl (by simp) (by simp) (by simp) hv4'
            (c := c2) (v := v2) hc2lo hc2hi hc2_23 (by simpa using hv2) with
          hinv | ⟨s1, s2, hv3'⟩
        · exact (((hinv.cons _).cons _).cons _).cons _
        simp only [beq_self_eq_true, ↓reduceIte] at hv3'
        set M := min (24 - c2) 22
        have hc6M : c6 ≤ M := by omega
        rcases verifyG92_succ_sound hwt (l := [v2 * 23 + c2, b1]) rfl
            (by simp [d20]) (by simp [d21]) (by simp [d22])
            (by simp; ring) (by simp; ring) (by simp; ring) hv3'
            (c := c3) (v := v3) (by omega) (by omega) hc3_23 (by simpa using hv3) with
          hinv | ⟨s3, s4, hv2'⟩
        · exact ((hinv.cons _).cons _).cons _
        simp only [show (2 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv2'
        rw [show M - 3 + 2 + 1 - 2 = M - 2 by omega] at hv2'
        rcases verifyG92_succ_sound hwt (l := [v3 * 23 + c3, v2 * 23 + c2, b1]) rfl
            (by simp [d20, d30]) (by simp [d21, d31]) (by simp [d22, d32])
            (by simp; ring) (by simp; ring) (by simp; ring) hv2'
            (c := c4) (v := v4) (by omega) (by omega) hc4_23 (by simpa using hv4) with
          hinv | ⟨s5, s6, hv1'⟩
        · exact (hinv.cons _).cons _
        simp only [show (1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv1'
        rw [show M - 2 + 1 + 1 - 1 = M - 1 by omega] at hv1'
        rcases verifyG92_succ_sound hwt (l := [v4 * 23 + c4, v3 * 23 + c3, v2 * 23 + c2, b1]) rfl
            (by simp [d20, d30, d40]) (by simp [d21, d31, d41]) (by simp [d22, d32, d42])
            (by simp; ring) (by simp; ring) (by simp; ring) hv1'
            (c := c5) (v := v5) (by omega) (by omega) hc5_23 (by simpa using hv5) with
          hinv | ⟨s7, s8, hv0'⟩
        · exact hinv.cons _
        simp only [show (0 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv0'
        rw [show M - 1 + 0 + 1 - 0 = M by omega] at hv0'
        exact verifyG92_zero_sound hwt (l := [v5 * 23 + c5, v4 * 23 + c4, v3 * 23 + c3, v2 * 23 + c2, b1]) rfl
          (by simp [d20, d30, d40, d50]) (by simp [d21, d31, d41, d51]) (by simp [d22, d32, d42, d52])
          (by simp; ring) (by simp; ring) (by simp; ring) hv0'
          (c := c6) (v := v6) (by omega) hc6M hc6 hv6

private lemma exists_addEquiv_zmod2_sq_pair (p q : ZMod 2 × ZMod 2) :
    ∃ e : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2),
      (e p = (0, 0) ∧ (e q = (0, 0) ∨ e q = (0, 1))) ∨
      (e p = (0, 1) ∧ (e q = (0, 0) ∨ e q = (0, 1) ∨ e q = (1, 0))) := by
  let idE : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) := AddEquiv.refl _
  let swE : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (x.2, x.1), invFun := fun x => (x.2, x.1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl,
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl }
  let sh1 : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (x.1 + x.2, x.2), invFun := fun x => (x.1 + x.2, x.2),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp [add_assoc, CharTwo.add_self_eq_zero],
      right_inv := fun ⟨a, b⟩ => by ext <;> simp [add_assoc, CharTwo.add_self_eq_zero],
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by ext <;> (dsimp; try ring) }
  let sh2 : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
    { toFun := fun x => (x.1, x.1 + x.2), invFun := fun x => (x.1, x.1 + x.2),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp [← add_assoc, CharTwo.add_self_eq_zero],
      right_inv := fun ⟨a, b⟩ => by ext <;> simp [← add_assoc, CharTwo.add_self_eq_zero],
      map_add' := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by ext <;> (dsimp; try ring) }
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d
  · exact ⟨idE, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  · exact ⟨idE, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  · exact ⟨swE, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  · exact ⟨sh1, Or.inl ⟨by decide, Or.inr (by decide)⟩⟩
  · exact ⟨idE, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · exact ⟨idE, Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
  · exact ⟨idE, Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨sh2, Or.inr ⟨by decide, Or.inr (Or.inr (by decide))⟩⟩
  · exact ⟨swE, Or.inr ⟨rfl, Or.inl rfl⟩⟩
  · exact ⟨swE, Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩⟩
  · exact ⟨swE, Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩⟩
  · exact ⟨swE.trans sh2, Or.inr ⟨by decide, Or.inr (Or.inr (by decide))⟩⟩
  · exact ⟨sh1, Or.inr ⟨by decide, Or.inl (by decide)⟩⟩
  · exact ⟨sh1.trans sh2, Or.inr ⟨by decide, Or.inr (Or.inr (by decide))⟩⟩
  · exact ⟨sh1, Or.inr ⟨by decide, Or.inr (Or.inr (by decide))⟩⟩
  · exact ⟨sh1, Or.inr ⟨by decide, Or.inr (Or.inl (by decide))⟩⟩

set_option maxHeartbeats 600000 in
theorem not_validTuple_G92_of_cover (g : Fin 7 → G92) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin 7, r ≠ s → 2 • (g r - g s) ≠ 0)
    (wt : WTree) (hwt : wt.valid = true)
    (hcover0 : ∀ c2, 2 ≤ c2 → c2 ≤ 12 →
      ∃ lo hi s, lo ≤ c2 ∧ c2 ≤ hi ∧ checkCertG92Range wt 1 lo hi s = true)
    (hcover1 : ∀ c2, 2 ≤ c2 → c2 ≤ 12 →
      ∃ lo hi s, lo ≤ c2 ∧ c2 ≤ hi ∧ checkCertG92Range wt 24 lo hi s = true) : False := by
  classical
  let g1 : Fin 7 → G92 := fun i => g i + (-g 0)
  have hg1 : ValidTuple g1 := validTuple_add_const hg (-g 0)
  have hg1_0 : g1 0 = 0 := by simp [g1]
  have h23_inj : Function.Injective (fun i : Fin 7 => (g1 i).2.2) := by
    intro i j hij
    by_contra hne
    apply hno2 i j hne
    have hdiff : g i - g j = g1 i - g1 j := by dsimp [g1]; abel
    rw [hdiff]
    apply Prod.ext
    · change 2 • ((g1 i).1 - (g1 j).1) = (0 : ZMod 2); rw [two_smul]; exact CharTwo.add_self_eq_zero _
    · apply Prod.ext
      · change 2 • ((g1 i).2.1 - (g1 j).2.1) = (0 : ZMod 2); rw [two_smul]; exact CharTwo.add_self_eq_zero _
      · change 2 • ((g1 i).2.2 - (g1 j).2.2) = (0 : ZMod 23); dsimp at hij; rw [hij, sub_self, smul_zero]
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hc1_ne : (g1 1).2.2 ≠ 0 := fun h0 => (by decide : (1 : Fin 7) ≠ 0) (h23_inj (by dsimp only; rw [h0, hg1_0]; rfl))
  let u : ZMod 23 := ((g1 1).2.2)⁻¹
  have hu_mul : u * (g1 1).2.2 = 1 := inv_mul_cancel₀ hc1_ne
  let e23 : ZMod 23 ≃+ ZMod 23 :=
    { toFun := fun c => u * c, invFun := fun c => (g1 1).2.2 * c,
      left_inv := fun c => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul],
      right_inv := fun c => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc1_ne, one_mul],
      map_add' := fun a b => mul_add u a b }
  let eS : G92 ≃+ G92 := (AddEquiv.refl (ZMod 2)).prodCongr ((AddEquiv.refl (ZMod 2)).prodCongr e23)
  let g2 : Fin 7 → G92 := fun i => eS (g1 i)
  have hg2 : ValidTuple g2 := validTuple_comp_addEquiv eS hg1
  have hg2_0 : g2 0 = 0 := by dsimp [g2]; rw [hg1_0, map_zero]
  have hg2_1c : (g2 1).2.2 = 1 := hu_mul
  have hg2_23_inj : Function.Injective (fun i : Fin 7 => (g2 i).2.2) := fun i j hij =>
    h23_inj (mul_left_cancel₀ (inv_ne_zero hc1_ne) hij)
  let idx5 : Fin 5 → Fin 7 := ![2, 3, 4, 5, 6]
  have hidx5_ne01 : ∀ m : Fin 5, idx5 m ≠ 0 ∧ idx5 m ≠ 1 := by decide
  let σ5 : Equiv.Perm (Fin 5) := Tuple.sort (fun k => (g2 (idx5 k)).2.2.val)
  let r : Fin 5 → G92 := fun k => g2 (idx5 (σ5 k))
  let c : Fin 5 → ℕ := fun k => (r k).2.2.val
  have hc_sm : StrictMono c :=
    (Tuple.monotone_sort (fun k => (g2 (idx5 k)).2.2.val)).strictMono_of_injective (fun a b h =>
      σ5.injective ((by decide : Function.Injective idx5) (hg2_23_inj (ZMod.val_injective 23 h))))
  have hc_ge2 : ∀ k : Fin 5, 2 ≤ c k := fun k => by
    have h0 : c k ≠ 0 := fun h => (hidx5_ne01 (σ5 k)).1 (hg2_23_inj (by dsimp only; rw [hg2_0]; exact (ZMod.val_eq_zero _).mp h))
    have h1 : c k ≠ 1 := fun h => (hidx5_ne01 (σ5 k)).2 (hg2_23_inj (by
      dsimp only; rw [hg2_1c, ← ZMod.natCast_zmod_val (g2 (idx5 (σ5 k))).2.2]; exact congrArg Nat.cast h))
    omega
  let π : Equiv.Perm (Fin 7) :=
    Equiv.ofBijective ![0, 1, idx5 (σ5 0), idx5 (σ5 1), idx5 (σ5 2), idx5 (σ5 3), idx5 (σ5 4)]
      (Finite.injective_iff_bijective.mp (by
        intro i j hij
        have hidx : Function.Injective (fun k => idx5 (σ5 k)) := (by decide : Function.Injective idx5).comp σ5.injective
        fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
        all_goals first
          | rfl
          | exact absurd hij (by decide)
          | exact absurd hij (hidx5_ne01 _).1
          | exact absurd hij.symm (hidx5_ne01 _).1
          | exact absurd hij (hidx5_ne01 _).2
          | exact absurd hij.symm (hidx5_ne01 _).2
          | (have := hidx hij; omega)))
  let g3 : Fin 7 → G92 := fun i => g2 (π i)
  have hg3 : ValidTuple g3 := validTuple_comp_perm hg2 π
  have hnorm_refl : ∃ g4 : Fin 7 → G92, ValidTuple g4 ∧ g4 0 = 0 ∧ (g4 1).2.2 = 1 ∧
      2 ≤ (g4 2).2.2.val ∧ (g4 2).2.2.val < (g4 3).2.2.val ∧ (g4 3).2.2.val < (g4 4).2.2.val ∧
      (g4 4).2.2.val < (g4 5).2.2.val ∧ (g4 5).2.2.val < (g4 6).2.2.val ∧
      (g4 2).2.2.val + (g4 6).2.2.val ≤ 24 := by
    by_cases hrefl : c 0 + c 4 ≤ 24
    · exact ⟨g3, hg3, by simp [g3, π, hg2_0], by simp [g3, π, hg2_1c],
        hc_ge2 0, hc_sm (by decide), hc_sm (by decide), hc_sm (by decide), hc_sm (by decide), hrefl⟩
    · let τ : Equiv.Perm (Fin 7) :=
        { toFun := ![1, 0, 6, 5, 4, 3, 2], invFun := ![1, 0, 6, 5, 4, 3, 2],
          left_inv := by decide, right_inv := by decide }
      let g4 : Fin 7 → G92 := fun i => (-g3 (τ i)) + g3 1
      have hg4 : ValidTuple g4 := validTuple_comp_perm (validTuple_add_const (validTuple_neg hg3) (g3 1)) τ
      have hval_refl : ∀ k : Fin 5, (-(r k).2.2 + 1 : ZMod 23).val = 24 - c k := by
        intro k
        have hck_ge : 2 ≤ c k := hc_ge2 k; have hck_lt : c k < 23 := ZMod.val_lt _
        have hcast : ((24 - c k : ℕ) : ZMod 23) = -(r k).2.2 + 1 := by
          have h24 : ((24 : ℕ) : ZMod 23) = 1 := rfl
          rw [Nat.cast_sub (by omega : c k ≤ 24), h24]; dsimp [c]; rw [ZMod.natCast_zmod_val]; ring
        rw [← hcast, ZMod.val_natCast_of_lt (by omega)]
      have hg3_r : ∀ k : Fin 5, (g4 ⟨k.val + 2, by omega⟩).2.2.val = 24 - c ⟨4 - k.val, by omega⟩ := by
        intro k; fin_cases k <;>
          (dsimp [g4, τ, g3, π]; rw [show (g2 1).2.2 = 1 from hg2_1c]; exact hval_refl _)
      have h0 : g4 0 = 0 := by simp [g4, τ]
      have h1 : (g4 1).2.2 = 1 := by simp [g4, τ, g3, π, hg2_0, hg2_1c]
      have hlt4 : c 4 < 23 := ZMod.val_lt _
      have h23 : c 0 < c 1 := hc_sm (by decide); have h34 : c 1 < c 2 := hc_sm (by decide)
      have h45 : c 2 < c 3 := hc_sm (by decide); have h56 : c 3 < c 4 := hc_sm (by decide)
      have h20 : 2 ≤ c 0 := hc_ge2 0
      refine ⟨g4, hg4, h0, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        have e2 := hg3_r 0; have e3 := hg3_r 1; have e4 := hg3_r 2; have e5 := hg3_r 3; have e6 := hg3_r 4
        dsimp at e2 e3 e4 e5 e6; omega
  obtain ⟨g4, hg4, hg4_0, hg4_1c, hc2, hc23, hc34, hc45, hc56, hrefl⟩ := hnorm_refl
  obtain ⟨e2, he2⟩ := exists_addEquiv_zmod2_sq_pair ((g4 1).1, (g4 1).2.1) ((g4 2).1, (g4 2).2.1)
  let eG : G92 ≃+ G92 :=
    AddEquiv.prodAssoc.symm.trans ((e2.prodCongr (AddEquiv.refl (ZMod 23))).trans AddEquiv.prodAssoc)
  let g5 : Fin 7 → G92 := fun i => eG (g4 i)
  have hg5 : ValidTuple g5 := validTuple_comp_addEquiv eG hg4
  let vOf : G92 → ℕ := fun p => p.1.val * 2 + p.2.1.val
  have hdec : ∀ p : G92, decode92 (vOf p * 23 + p.2.2.val) = p := by
    rintro ⟨a, b, c⟩
    have ha := a.val_lt; have hb := b.val_lt; have hc' := c.val_lt
    dsimp [decode92, vOf]
    apply Prod.ext
    · rw [show (a.val * 2 + b.val) * 23 + c.val = a.val * 46 + (b.val * 23 + c.val) by ring,
        show (a.val * 46 + (b.val * 23 + c.val)) / 46 = a.val by omega, ZMod.natCast_zmod_val]
    · apply Prod.ext
      · rw [show ((a.val * 2 + b.val) * 23 + c.val) / 23 % 2 = b.val by omega, ZMod.natCast_zmod_val]
      · rw [show ((a.val * 2 + b.val) * 23 + c.val) % 23 = c.val by omega, ZMod.natCast_zmod_val]
  have hv_lt4 : ∀ p : G92, vOf p < 4 := fun p => by have := p.1.val_lt; have := p.2.1.val_lt; dsimp [vOf]; omega
  rcases he2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
  · have hg5_1 : g5 1 = decode92 1 := by
      change ((e2 ((g4 1).1, (g4 1).2.1)).1, (e2 ((g4 1).1, (g4 1).2.1)).2, (g4 1).2.2) = (0, 0, 1)
      rw [hp, hg4_1c]
    have hv2 : vOf (g5 2) < 2 := by
      change (e2 ((g4 2).1, (g4 2).2.1)).1.val * 2 + (e2 ((g4 2).1, (g4 2).2.1)).2.val < 2
      rcases hq with hq | hq <;> rw [hq] <;> decide
    have hg5_eq : g5 = ![(0 : G92), decode92 1,
        decode92 (vOf (g5 2) * 23 + (g4 2).2.2.val), decode92 (vOf (g5 3) * 23 + (g4 3).2.2.val),
        decode92 (vOf (g5 4) * 23 + (g4 4).2.2.val), decode92 (vOf (g5 5) * 23 + (g4 5).2.2.val),
        decode92 (vOf (g5 6) * 23 + (g4 6).2.2.val)] := by
      funext i; fin_cases i
      · simp [g5, hg4_0]
      · simp [hg5_1]
      all_goals (change g5 _ = decode92 (vOf (g5 _) * 23 + (g5 _).2.2.val); exact (hdec _).symm)
    rw [hg5_eq] at hg5
    obtain ⟨lo, hi, s, hlo, hhi, hcs⟩ := hcover0 (g4 2).2.2.val hc2 (by omega)
    exact not_validTuple_of_invG_six
      (checkCertG92Range_sound hwt hcs hv2 (hv_lt4 _) (hv_lt4 _) (hv_lt4 _) (hv_lt4 _)
        hlo hhi hc23 hc34 hc45 hc56 (ZMod.val_lt _) hrefl) hg5
  · have hg5_1 : g5 1 = decode92 24 := by
      change ((e2 ((g4 1).1, (g4 1).2.1)).1, (e2 ((g4 1).1, (g4 1).2.1)).2, (g4 1).2.2) = (0, 1, 1)
      rw [hp, hg4_1c]
    have hv2 : vOf (g5 2) < 3 := by
      change (e2 ((g4 2).1, (g4 2).2.1)).1.val * 2 + (e2 ((g4 2).1, (g4 2).2.1)).2.val < 3
      rcases hq with hq | hq | hq <;> rw [hq] <;> decide
    have hg5_eq : g5 = ![(0 : G92), decode92 24,
        decode92 (vOf (g5 2) * 23 + (g4 2).2.2.val), decode92 (vOf (g5 3) * 23 + (g4 3).2.2.val),
        decode92 (vOf (g5 4) * 23 + (g4 4).2.2.val), decode92 (vOf (g5 5) * 23 + (g4 5).2.2.val),
        decode92 (vOf (g5 6) * 23 + (g4 6).2.2.val)] := by
      funext i; fin_cases i
      · simp [g5, hg4_0]
      · simp [hg5_1]
      all_goals (change g5 _ = decode92 (vOf (g5 _) * 23 + (g5 _).2.2.val); exact (hdec _).symm)
    rw [hg5_eq] at hg5
    obtain ⟨lo, hi, s, hlo, hhi, hcs⟩ := hcover1 (g4 2).2.2.val hc2 (by omega)
    exact not_validTuple_of_invG_six
      (checkCertG92Range_sound hwt hcs hv2 (hv_lt4 _) (hv_lt4 _) (hv_lt4 _) (hv_lt4 _)
        hlo hhi hc23 hc34 hc45 hc56 (ZMod.val_lt _) hrefl) hg5

end MinModulusGap.T7Core
