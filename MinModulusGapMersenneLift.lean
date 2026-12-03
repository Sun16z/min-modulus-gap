import MinModulusGapFoldObs

/-!
# Full Multi-Step Rigidity and Over-Folding Bound for the Mersenne Family

This module closes the Mersenne over-folding gap (`k > ⌊log₂ n⌋`) for all terminal sizes `s ≥ 3`
and all folding depths `k ≥ 0`, strictly using the three standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (0 `sorry`, 0 `admit`, 0 `native_decide`):

1. **Step-`k` Rigidity (`canonical_binary_step_rigid`)**:
   For every `s ≥ 2` and `1 ≤ k ≤ s`, every valid one-step lift of the canonical binary set
   `L_k = {2^0, 2^1, ..., 2^(s + k - 1)} ⊆ ZMod (2^k * (2^s - 1))` to `ZMod (2^(k + 1) * (2^s - 1))`
   must duplicate `2^k` and assign the same lift bit to all `i ≥ 1, i ≠ k`, hence is affinely
   equivalent to `L_{k+1}`.

2. **All-Depth Iterated Rigidity (`iterated_valid_lift_affine_canonical`)**:
   For every `s ≥ 3` and every `k ≥ 0`, every `k`-step iterated valid lift of the Mersenne
   construction `{2^0, ..., 2^(s - 1)} ⊆ ZMod (2^s - 1)` is affinely equivalent to `L_k`, and
   satisfies `2^k ≤ s + k` (i.e. `k ≤ ⌊log₂ (s + k)⌋`).

3. **No Over-Folding (`mersenne_no_overfold`)**:
   For every `s ≥ 3` and every `k ≥ 1` with `s + k < 2^k`, the Mersenne construction admits NO
   `k`-step iterated valid lift.
-/

open Finset
open scoped BigOperators

namespace MinModulusGap.MersenneLift

open MinModulusGap.FoldObs

/-- Canonical `k`-step binary set `{2^0, 2^1, ..., 2^(s + k - 1)} ⊆ ZMod (2^k * (2^s - 1))`. -/
def canonicalBinarySet (s k : ℕ) : Finset (ZMod (2 ^ k * mersenneMod s)) :=
  Finset.univ.image (fun i : Fin (s + k) => (2 : ZMod (2 ^ k * mersenneMod s)) ^ i.val)

/-- One-step reduction homomorphism `ZMod (2^(k + 1) * (2^s - 1)) →+* ZMod (2^k * (2^s - 1))`. -/
def stepProj (s k : ℕ) : ZMod (2 ^ (k + 1) * mersenneMod s) →+* ZMod (2 ^ k * mersenneMod s) :=
  ZMod.castHom ⟨2, by rw [pow_succ]; ring⟩ (ZMod (2 ^ k * mersenneMod s))

/-- Affine equivalence on `ZMod N`: `B` is the image of `A` under `x ↦ u * x + t` for a unit `u`. -/
def AffineEquivSet {N : ℕ} (A B : Finset (ZMod N)) : Prop :=
  ∃ (u : (ZMod N)ˣ) (t : ZMod N), A.image (fun x => (u : ZMod N) * x + t) = B

/-- A `k`-step iterated valid lift starting from the Mersenne construction
`{2^0, ..., 2^(s - 1)} ⊆ ZMod (2^s - 1)` (up to affine equivalence at the base). -/
inductive IteratedValidLift (s : ℕ) :
    (k : ℕ) → Finset (ZMod (2 ^ k * mersenneMod s)) → Prop
  | base {A : Finset (ZMod (2 ^ 0 * mersenneMod s))} :
      AffineEquivSet A (canonicalBinarySet s 0) → IteratedValidLift s 0 A
  | step {k : ℕ} {A : Finset (ZMod (2 ^ k * mersenneMod s))}
      {L : Finset (ZMod (2 ^ (k + 1) * mersenneMod s))} :
      IteratedValidLift s k A →
      #L = #A + 1 →
      IsValidMod L →
      L.image (stepProj s k) = A →
      IteratedValidLift s (k + 1) L

/-! ### Section 1: Elementary arithmetic, CRT, and affine-lifting helpers -/

private lemma prod_fst_pow {R S : Type*} [Monoid R] [Monoid S] (x : R × S) (n : ℕ) :
    (x ^ n).1 = x.1 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private lemma prod_snd_pow {R S : Type*} [Monoid R] [Monoid S] (x : R × S) (n : ℕ) :
    (x ^ n).2 = x.2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private lemma prod_fst_zsmul {R S : Type*} [AddCommGroup R] [AddCommGroup S] (n : ℤ) (x : R × S) :
    (n • x).1 = n • x.1 := map_zsmul (AddMonoidHom.fst R S) n x

private lemma prod_snd_zsmul {R S : Type*} [AddCommGroup R] [AddCommGroup S] (n : ℤ) (x : R × S) :
    (n • x).2 = n • x.2 := map_zsmul (AddMonoidHom.snd R S) n x

private lemma geom_sum_two_pow {R : Type*} [CommSemiring R] (a b : ℕ) (hab : a ≤ b) :
    (2 : R) ^ a + ∑ r ∈ Finset.Ico a b, (2 : R) ^ r = (2 : R) ^ b := by
  obtain ⟨t, rfl⟩ : ∃ t, b = a + t := ⟨b - a, by omega⟩
  clear hab
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show a + (t + 1) = (a + t) + 1 by omega,
      Finset.sum_Ico_succ_top (by omega : a ≤ a + t), ← add_assoc, ih, ← two_mul, ← pow_succ']

private lemma mersenneMod_pos' {s : ℕ} (hs : 2 ≤ s) : 0 < mersenneMod s := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < s by omega)
  dsimp [mersenneMod]; omega

private lemma coprime_two_pow_mersenne {s : ℕ} (hs : 2 ≤ s) (k : ℕ) :
    Nat.Coprime (2 ^ k) (mersenneMod s) := by
  have hodd : Odd (mersenneMod s) := by
    apply Nat.odd_iff.mpr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    dsimp [mersenneMod]; rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  exact (Nat.coprime_two_left.mpr hodd).pow_left k

private lemma two_mul_le_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; decide
    · have := ih (by omega)
      rw [pow_succ]
      omega

private lemma stepProj_natCast (s k n : ℕ) :
    stepProj s k (n : ZMod (2 ^ (k + 1) * mersenneMod s)) = (n : ZMod (2 ^ k * mersenneMod s)) := by
  simp [stepProj]

private lemma stepProj_eq_zero_iff {s : ℕ} (hs : 2 ≤ s) (k : ℕ)
    (x : ZMod (2 ^ (k + 1) * mersenneMod s)) :
    stepProj s k x = 0 ↔ x = 0 ∨ x = ((2 ^ k * mersenneMod s : ℕ) : ZMod (2 ^ (k + 1) * mersenneMod s)) := by
  have hpos : 0 < 2 ^ k * mersenneMod s := Nat.mul_pos (Nat.two_pow_pos k) (mersenneMod_pos' hs)
  have hpos2 : 0 < 2 ^ (k + 1) * mersenneMod s :=
    Nat.mul_pos (Nat.two_pow_pos (k + 1)) (mersenneMod_pos' hs)
  have : NeZero (2 ^ (k + 1) * mersenneMod s) := ⟨by omega⟩
  have : NeZero (2 ^ k * mersenneMod s) := ⟨by omega⟩
  constructor
  · intro hx
    have hval : ((x.val : ℕ) : ZMod (2 ^ k * mersenneMod s)) = 0 := by
      simpa [stepProj, ZMod.natCast_zmod_val] using hx
    have hdvd : 2 ^ k * mersenneMod s ∣ x.val := (ZMod.natCast_eq_zero_iff _ _).mp hval
    obtain ⟨q, hq⟩ := hdvd
    have hlt : x.val < 2 ^ (k + 1) * mersenneMod s := ZMod.val_lt x
    have h2 : 2 ^ (k + 1) * mersenneMod s = 2 * (2 ^ k * mersenneMod s) := by rw [pow_succ]; ring
    have hq_lt : q < 2 := by nlinarith
    interval_cases q
    · left; rw [← ZMod.natCast_zmod_val x, hq]; simp
    · right; rw [← ZMod.natCast_zmod_val x, hq]; simp
  · rintro (rfl | rfl)
    · simp
    · rw [stepProj_natCast, ZMod.natCast_self]

private lemma crt_stepProj_compat {s : ℕ} (hs : 2 ≤ s) (k : ℕ)
    (x : ZMod (2 ^ (k + 1) * mersenneMod s)) :
    let ek := ZMod.chineseRemainder (coprime_two_pow_mersenne hs k)
    let ek1 := ZMod.chineseRemainder (coprime_two_pow_mersenne hs (k + 1))
    (ek (stepProj s k x)).1 = ZMod.castHom ⟨2, by rw [pow_succ]⟩ (ZMod (2 ^ k)) (ek1 x).1 ∧
    (ek (stepProj s k x)).2 = (ek1 x).2 := by
  intro ek ek1
  have hpos : 0 < 2 ^ (k + 1) * mersenneMod s :=
    Nat.mul_pos (Nat.two_pow_pos (k + 1)) (mersenneMod_pos' hs)
  have : NeZero (2 ^ (k + 1) * mersenneMod s) := ⟨by omega⟩
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast, and_self]

private lemma isValidMod_affine {N : ℕ} {A : Finset (ZMod N)} (hval : IsValidMod A)
    (u : (ZMod N)ˣ) (t : ZMod N) :
    IsValidMod (A.image (fun x => (u : ZMod N) * x + t)) := by
  let f : ZMod N → ZMod N := fun x => (u : ZMod N) * x + t
  have hf_inj : Function.Injective f := fun x y hxy =>
    u.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  intro m hm_sum hm_val y hy
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hy
  let m' : ZMod N → ℕ := fun x => m (f x)
  have hm'_sum : ∑ x ∈ A, m' x = #A := by
    have h1 := Finset.sum_image (f := m) (g := f) (s := A) (fun _ _ _ _ h' => hf_inj h')
    rw [Finset.card_image_of_injective A hf_inj] at hm_sum
    exact h1.symm.trans hm_sum
  have hm'_val : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∑ x ∈ A, (m' x : ZMod N) * f x = ∑ x ∈ A, f x := by
      have hl := Finset.sum_image (f := fun z => (m z : ZMod N) * z) (g := f) (s := A)
        (fun _ _ _ _ h' => hf_inj h')
      have hr := Finset.sum_image (f := id) (g := f) (s := A)
        (fun _ _ _ _ h' => hf_inj h')
      simpa [m'] using hl.symm.trans (hm_val.trans hr)
    have hlin : ∑ x ∈ A, (m' x : ZMod N) * ((u : ZMod N) * x + t) =
        (u : ZMod N) * (∑ x ∈ A, (m' x : ZMod N) * x) + (∑ x ∈ A, (m' x : ZMod N)) * t := by
      simp_rw [mul_add, ← mul_assoc, mul_comm _ (u : ZMod N), mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    have hlin2 : ∑ x ∈ A, ((u : ZMod N) * x + t) =
        (u : ZMod N) * (∑ x ∈ A, x) + (#A : ZMod N) * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcnt : ∑ x ∈ A, (m' x : ZMod N) = (#A : ZMod N) := by rw [← Nat.cast_sum, hm'_sum]
    dsimp [f] at h1
    rw [hlin, hlin2, hcnt] at h1
    exact u.isUnit.mul_right_inj.mp (add_right_cancel h1)
  exact hval m' hm'_sum hm'_val a haA

private lemma affineEquivSet_trans {N : ℕ} {A B C : Finset (ZMod N)}
    (h1 : AffineEquivSet A B) (h2 : AffineEquivSet B C) : AffineEquivSet A C := by
  rcases h1 with ⟨u₁, t₁, rfl⟩
  rcases h2 with ⟨u₂, t₂, rfl⟩
  refine ⟨u₂ * u₁, (u₂ : ZMod N) * t₁ + t₂, ?_⟩
  ext z
  simp only [Finset.mem_image, Units.val_mul]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(u₁ : ZMod N) * a + t₁, ⟨a, ha, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by ring⟩

private lemma affineEquivSet_card {N : ℕ} {A B : Finset (ZMod N)} (h : AffineEquivSet A B) :
    #A = #B := by
  rcases h with ⟨u, t, rfl⟩
  have hinj : Function.Injective (fun x : ZMod N => (u : ZMod N) * x + t) := fun x y hxy =>
    u.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  exact (Finset.card_image_of_injective A hinj).symm

/-- Lifting an affine equivalence from `ZMod (2^k * h)` to `ZMod (2^(k + 1) * h)`. -/
private lemma lift_affine_equiv {s : ℕ} (hs : 2 ≤ s) (k : ℕ)
    {A B : Finset (ZMod (2 ^ k * mersenneMod s))}
    {L : Finset (ZMod (2 ^ (k + 1) * mersenneMod s))}
    (haff : AffineEquivSet A B) (hL_card : #L = #A + 1) (hL_val : IsValidMod L)
    (hL_img : L.image (stepProj s k) = A) :
    ∃ L' : Finset (ZMod (2 ^ (k + 1) * mersenneMod s)),
      AffineEquivSet L L' ∧ #L' = #B + 1 ∧ IsValidMod L' ∧ L'.image (stepProj s k) = B := by
  have hpos1 : 0 < 2 ^ k * mersenneMod s := Nat.mul_pos (Nat.two_pow_pos k) (mersenneMod_pos' hs)
  have hpos2 : 0 < 2 ^ (k + 1) * mersenneMod s :=
    Nat.mul_pos (Nat.two_pow_pos (k + 1)) (mersenneMod_pos' hs)
  have : NeZero (2 ^ k * mersenneMod s) := ⟨by omega⟩
  have : NeZero (2 ^ (k + 1) * mersenneMod s) := ⟨by omega⟩
  rcases haff with ⟨u, t, rfl⟩
  have hcop_k : Nat.Coprime (u : ZMod (2 ^ k * mersenneMod s)).val (2 ^ k * mersenneMod s) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  -- Lift `u` to a unit `u'` in `ZMod (2^(k + 1) * mersenneMod s)`.
  -- Note: when `k = 0`, `(u : ZMod h).val` might be even, so pick `v = u.val` if odd else `u.val + h`!
  have hodd_h : Odd (mersenneMod s) := by
    apply Nat.odd_iff.mpr
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    dsimp [mersenneMod]; rw [pow_succ]; have := Nat.two_pow_pos j; omega
  let uval : ℕ := if (u : ZMod (2 ^ k * mersenneMod s)).val % 2 = 1 then
    (u : ZMod (2 ^ k * mersenneMod s)).val
  else (u : ZMod (2 ^ k * mersenneMod s)).val + 2 ^ k * mersenneMod s
  have huval_odd : uval % 2 = 1 := by
    dsimp [uval]
    by_cases hpar : (u : ZMod (2 ^ k * mersenneMod s)).val % 2 = 1
    · simp only [hpar, ↓reduceIte]
    · simp only [hpar, ↓reduceIte]
      rcases k with _ | k'
      · simp only [pow_zero, one_mul]
        have := Nat.odd_iff.mp hodd_h
        omega
      · exfalso
        have h2dvd : 2 ∣ 2 ^ (k' + 1) * mersenneMod s := by
          rw [pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
        have hcop2 : Nat.Coprime (u : ZMod (2 ^ (k' + 1) * mersenneMod s)).val 2 :=
          hcop_k.coprime_dvd_right h2dvd
        have := Nat.odd_iff.mp (Nat.coprime_two_right.mp hcop2)
        omega
  have huval_cop_h : Nat.Coprime uval (mersenneMod s) := by
    have hcop_h : Nat.Coprime (u : ZMod (2 ^ k * mersenneMod s)).val (mersenneMod s) :=
      hcop_k.coprime_dvd_right (dvd_mul_left _ _)
    dsimp [uval]
    split_ifs
    · exact hcop_h
    · have hmod : ((u : ZMod (2 ^ k * mersenneMod s)).val + 2 ^ k * mersenneMod s) % mersenneMod s =
          (u : ZMod (2 ^ k * mersenneMod s)).val % mersenneMod s := by
        rw [Nat.add_mul_mod_self_right]
      rwa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod, ← Nat.gcd_rec,
        Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
  have huval_cop2 : Nat.Coprime uval (2 ^ (k + 1)) :=
    (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr huval_odd)).pow_right (k + 1)
  have hcop_k1 : Nat.Coprime uval (2 ^ (k + 1) * mersenneMod s) := huval_cop2.mul_right huval_cop_h
  let u' : (ZMod (2 ^ (k + 1) * mersenneMod s))ˣ := ZMod.unitOfCoprime uval hcop_k1
  have hu'_proj : stepProj s k (u' : ZMod (2 ^ (k + 1) * mersenneMod s)) =
      (u : ZMod (2 ^ k * mersenneMod s)) := by
    change stepProj s k (uval : ZMod (2 ^ (k + 1) * mersenneMod s)) = _
    rw [stepProj_natCast]
    dsimp [uval]
    split_ifs
    · simp
    · simp
  let t' : ZMod (2 ^ (k + 1) * mersenneMod s) := (t.val : ZMod (2 ^ (k + 1) * mersenneMod s))
  have ht'_proj : stepProj s k t' = t := by dsimp [t']; rw [stepProj_natCast, ZMod.natCast_zmod_val]
  let f : ZMod (2 ^ (k + 1) * mersenneMod s) → ZMod (2 ^ (k + 1) * mersenneMod s) :=
    fun y => (u' : ZMod _) * y + t'
  have hf_inj : Function.Injective f := fun x y hxy =>
    u'.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  have hf_base_inj : Function.Injective (fun x : ZMod (2 ^ k * mersenneMod s) => (u : ZMod _) * x + t) :=
    fun x y hxy => u.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  refine ⟨L.image f, ⟨u', t', rfl⟩, ?_, isValidMod_affine hL_val u' t', ?_⟩
  · rw [Finset.card_image_of_injective L hf_inj, hL_card,
      Finset.card_image_of_injective A hf_base_inj]
  · ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨y, hyL, rfl⟩, rfl⟩
      refine ⟨stepProj s k y, ?_, ?_⟩
      · rw [← hL_img]; exact Finset.mem_image_of_mem _ hyL
      · dsimp [f]; rw [map_add, map_mul, hu'_proj, ht'_proj]
    · rintro ⟨a, haA, rfl⟩
      rw [← hL_img] at haA
      obtain ⟨y, hyL, rfl⟩ := Finset.mem_image.mp haA
      refine ⟨f y, ⟨y, hyL, rfl⟩, ?_⟩
      dsimp [f]; rw [map_add, map_mul, hu'_proj, ht'_proj]

/-- `i ↦ 2^i` is injective on `Fin (s + k)` in `ZMod (2^k * (2^s - 1))` whenever `k ≤ s`. -/
private lemma canonical_pow_injective {s k : ℕ} (hs : 2 ≤ s) (hks : k ≤ s) :
    Function.Injective (fun i : Fin (s + k) => (2 : ZMod (2 ^ k * mersenneMod s)) ^ i.val) := by
  let h := mersenneMod s
  let ek := ZMod.chineseRemainder (coprime_two_pow_mersenne hs k)
  have h2m : (2 : ZMod h) ^ s = 1 := by
    have h0 := ZMod.natCast_self h
    simp only [h, mersenneMod, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hpow_lt : ∀ r : ℕ, r < s → 2 ^ r < h := by
    intro r hr
    have h1 : 2 ≤ 2 ^ (s - 1) :=
      Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
      conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
    have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ s - 1 by omega)
    dsimp [h, mersenneMod]; omega
  have hpow_mod_h : ∀ a b : ℕ, a < s → b < s →
      (2 : ZMod h) ^ a = (2 : ZMod h) ^ b → a = b := by
    intro a b ha hb hab
    have he := (ZMod.natCast_eq_natCast_iff (2 ^ a) (2 ^ b) h).mp (by simpa using hab)
    have hnat : 2 ^ a = 2 ^ b := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hpow_lt a ha),
        Nat.mod_eq_of_lt (hpow_lt b hb)] using he
    exact Nat.pow_right_injective (by decide : 1 < 2) hnat
  have hpow_k_ne : ∀ r : ℕ, r < k → (2 : ZMod (2 ^ k)) ^ r ≠ 0 := by
    intro r hr h0
    have hd := (ZMod.natCast_eq_zero_iff (2 ^ r) (2 ^ k)).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (Nat.two_pow_pos r) hd
    have hlt := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
    omega
  have hpow_k_eq0 : ∀ r : ℕ, k ≤ r → (2 : ZMod (2 ^ k)) ^ r = 0 := by
    intro r hr
    obtain ⟨d, rfl⟩ : ∃ d, r = k + d := ⟨r - k, by omega⟩
    rw [pow_add]
    have h0 : (2 : ZMod (2 ^ k)) ^ k = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ k)
    rw [h0, zero_mul]
  intro i j hij
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  have he := congrArg ek hij
  have hf : (2 : ZMod (2 ^ k)) ^ i.val = (2 : ZMod (2 ^ k)) ^ j.val := by
    have := congrArg Prod.fst he
    simpa only [map_pow, map_ofNat, prod_fst_pow, Prod.fst_ofNat] using this
  have hsnd : (2 : ZMod h) ^ i.val = (2 : ZMod h) ^ j.val := by
    have := congrArg Prod.snd he
    simpa only [map_pow, map_ofNat, prod_snd_pow, Prod.snd_ofNat] using this
  have hred : ∀ n : ℕ, n < s + k →
      (2 : ZMod h) ^ n = (2 : ZMod h) ^ (n % s) := by
    intro n _
    conv_lhs => rw [← Nat.mod_add_div n s, pow_add, pow_mul, h2m, one_pow, mul_one]
  rw [hred i.val i.isLt, hred j.val j.isLt] at hsnd
  have hmod_eq : i.val % s = j.val % s :=
    hpow_mod_h _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hsnd
  -- Either `i.val = j.val`, or one is `< k` and the other is `= r + s ≥ s ≥ k` (impossible by `hf`!).
  by_cases hi : i.val < s <;> by_cases hj : j.val < s
  · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod_eq
    exact Fin.ext hmod_eq
  · exfalso
    have hj_eq : j.val = i.val + s := by
      have h1 : j.val % s = j.val - s := by
        have hsub : j.val = (j.val - s) + s := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hi, h1] at hmod_eq
      omega
    have hi_lt_k : i.val < k := by omega
    rw [hpow_k_eq0 j.val (by omega)] at hf
    exact hpow_k_ne i.val hi_lt_k hf
  · exfalso
    have hi_eq : i.val = j.val + s := by
      have h1 : i.val % s = i.val - s := by
        have hsub : i.val = (i.val - s) + s := by omega
        conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hj, h1] at hmod_eq
      omega
    have hj_lt_k : j.val < k := by omega
    rw [hpow_k_eq0 i.val (by omega)] at hf
    exact hpow_k_ne j.val hj_lt_k hf.symm
  · have hi1 : i.val % s = i.val - s := by
      have hsub : i.val = (i.val - s) + s := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hj1 : j.val % s = j.val - s := by
      have hsub : j.val = (j.val - s) + s := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hi1, hj1] at hmod_eq
    exact Fin.ext (by omega)

private lemma card_canonicalBinarySet {s k : ℕ} (hs : 2 ≤ s) (hks : k ≤ s) :
    #(canonicalBinarySet s k) = s + k := by
  rw [canonicalBinarySet, Finset.card_image_of_injective _ (canonical_pow_injective hs hks),
    Finset.card_univ, Fintype.card_fin]

/-! ### Section 2: Step-`k` Rigidity (`L_k → L_{k+1}` uniqueness for all `1 ≤ k ≤ s`) -/

set_option maxHeartbeats 800000 in
/-- **Step-`k` Rigidity Theorem**:
For every `s ≥ 2` and `1 ≤ k ≤ s`, every valid one-step lift `L ⊆ ZMod (2^(k + 1) * (2^s - 1))`
of `canonicalBinarySet s k` is affinely equivalent to `canonicalBinarySet s (k + 1)`. -/
theorem canonical_binary_step_rigid {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k) (hks : k ≤ s)
    {L : Finset (ZMod (2 ^ (k + 1) * mersenneMod s))}
    (hL_card : #L = s + k + 1) (hL_val : IsValidMod L)
    (hL_img : L.image (stepProj s k) = canonicalBinarySet s k) :
    AffineEquivSet L (canonicalBinarySet s (k + 1)) := by
  classical
  let h := mersenneMod s
  let ek := ZMod.chineseRemainder (coprime_two_pow_mersenne hs k)
  let ek1 := ZMod.chineseRemainder (coprime_two_pow_mersenne hs (k + 1))
  have hh : 0 < h := mersenneMod_pos' hs
  have h2m : (2 : ZMod h) ^ s = 1 := by
    have h0 := ZMod.natCast_self h
    simp only [h, mersenneMod, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hpow_inj := canonical_pow_injective hs hks
  have hA_card : #(canonicalBinarySet s k) = s + k := card_canonicalBinarySet hs hks
  -- Extract the duplicated index `d : Fin (s + k)` and its two lifts `d₀, d₁ ∈ L`.
  have hnotinj : ¬ Set.InjOn (stepProj s k) (L : Set (ZMod (2 ^ (k + 1) * h))) := by
    intro hinj
    have := Finset.card_image_of_injOn hinj
    rw [hL_img, hA_card] at this
    omega
  simp only [Set.InjOn, not_forall, exists_prop] at hnotinj
  obtain ⟨d₀, hd₀L, d₁, hd₁L, hproj_eq, hdne⟩ := hnotinj
  have hd_mem : stepProj s k d₀ ∈ canonicalBinarySet s k := by
    rw [← hL_img]; exact Finset.mem_image_of_mem _ hd₀L
  obtain ⟨d, _, hd_eq⟩ := Finset.mem_image.mp hd_mem
  have hp0 : stepProj s k d₀ = (2 : ZMod (2 ^ k * h)) ^ d.val := hd_eq.symm
  have hp1 : stepProj s k d₁ = (2 : ZMod (2 ^ k * h)) ^ d.val := hproj_eq.symm.trans hp0
  have hdup : d₁ - d₀ = ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h)) := by
    have hsub0 : stepProj s k (d₁ - d₀) = 0 := by rw [map_sub, hproj_eq, sub_self]
    rcases (stepProj_eq_zero_iff hs k _).mp hsub0 with h0 | hM'
    · exact False.elim (hdne (sub_eq_zero.mp h0).symm)
    · exact hM'
  -- Pick `y : Fin (s + k) → ZMod (2^(k + 1) * h)` lifting `2^i`, with `y d = d₀`.
  have hex_y : ∀ i : Fin (s + k), ∃ y ∈ L, stepProj s k y = (2 : ZMod (2 ^ k * h)) ^ i.val := by
    intro i
    have hmem : (2 : ZMod (2 ^ k * h)) ^ i.val ∈ L.image (stepProj s k) := by
      rw [hL_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.mem_image.mp hmem
  choose y_raw hy_rawL hy_rawp using hex_y
  let y : Fin (s + k) → ZMod (2 ^ (k + 1) * h) := fun i => if i = d then d₀ else y_raw i
  have hyL : ∀ i : Fin (s + k), y i ∈ L := fun i => by
    dsimp [y]; split_ifs; exact hd₀L; exact hy_rawL i
  have hyp : ∀ i : Fin (s + k), stepProj s k (y i) = (2 : ZMod (2 ^ k * h)) ^ i.val := fun i => by
    dsimp [y]; split_ifs with hi
    · rw [hi, hp0]
    · exact hy_rawp i
  have hy_inj : Function.Injective y := fun a b hab =>
    hpow_inj (by dsimp only; rw [← hyp a, ← hyp b, hab])
  have hy_ne_d1 : ∀ i : Fin (s + k), y i ≠ d₁ := by
    intro i hEq
    by_cases hi : i = d
    · subst hi; simp [y] at hEq; exact hdne hEq
    · exact hi (hpow_inj (by dsimp only; rw [← hyp i, hEq, hp1]))
  have hsubL : insert d₁ (Finset.univ.image y) ⊆ L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨i, rfl⟩
    · exact hd₁L
    · exact hyL i
  have hd1_not_img : d₁ ∉ Finset.univ.image y := by
    intro hm'; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm'; exact hy_ne_d1 i hi
  have hcard_ins : (insert d₁ (Finset.univ.image y)).card = s + k + 1 := by
    rw [Finset.card_insert_of_notMem hd1_not_img, Finset.card_image_of_injective _ hy_inj,
      Finset.card_univ, Fintype.card_fin]
  have hL_decomp : insert d₁ (Finset.univ.image y) = L :=
    Finset.eq_of_subset_of_card_le hsubL (by rw [hcard_ins, hL_card])
  -- Compute CRT coordinates of `y i` and `d₁`:
  -- `(ek1 (y i)).2 = (2 : ZMod h) ^ i.val`, and `(ek1 (y i)).1 = 2^i + b i * 2^k` in `ZMod (2^(k + 1))`.
  have hy_snd : ∀ i : Fin (s + k), (ek1 (y i)).2 = (2 : ZMod h) ^ i.val := by
    intro i
    have h1 := (crt_stepProj_compat hs k (y i)).2
    rw [hyp i] at h1
    rw [← h1]
    simp only [map_pow, map_ofNat, prod_snd_pow, Prod.snd_ofNat]
  have hd1_snd : (ek1 d₁).2 = (2 : ZMod h) ^ d.val := by
    have h1 := (crt_stepProj_compat hs k d₁).2
    rw [hp1] at h1
    rw [← h1]
    simp only [map_pow, map_ofNat, prod_snd_pow, Prod.snd_ofNat]
  -- Extract lift bit `b i : ZMod 2` via `y i - 2^i ∈ {0, 2^k * h}` in `ZMod (2^(k + 1) * h)`!
  -- Even cleaner: in `ZMod (2^(k + 1))`, `(ek1 (y i)).1 - (2 : ZMod (2^(k + 1))) ^ i.val`
  -- is either `0` or `(2 : ZMod (2^(k + 1))) ^ k`!
  have htau_crt : ek1 ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h)) =
      ((2 : ZMod (2 ^ (k + 1))) ^ k, 0) := by
    apply Prod.ext
    · have hodd_h : Odd h := (Nat.coprime_two_left).mp (coprime_two_pow_mersenne hs 1 |> fun hc =>
        by simpa using hc)
      obtain ⟨q, hq⟩ := hodd_h
      have h1 : (ek1 ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h))).1 =
          ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1))) := by rw [map_natCast]; rfl
      rw [h1, hq, show 2 ^ k * (2 * q + 1) = 2 ^ (k + 1) * q + 2 ^ k by rw [pow_succ]; ring]
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_pow, Nat.cast_ofNat]
    · have h1 : (ek1 ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h))).2 =
          ((2 ^ k * h : ℕ) : ZMod h) := by rw [map_natCast]; rfl
      rw [h1]; simp
  have h2k_add : (2 : ZMod (2 ^ (k + 1))) ^ k + (2 : ZMod (2 ^ (k + 1))) ^ k = 0 := by
    rw [← two_mul, ← pow_succ']
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (k + 1))
  have h2k_mul2 : (2 : ZMod (2 ^ (k + 1))) * (2 : ZMod (2 ^ (k + 1))) ^ k = 0 := by
    rw [two_mul]; exact h2k_add
  have hlift_bit : ∀ i : Fin (s + k),
      (ek1 (y i)).1 = (2 : ZMod (2 ^ (k + 1))) ^ i.val ∨
      (ek1 (y i)).1 = (2 : ZMod (2 ^ (k + 1))) ^ i.val + (2 : ZMod (2 ^ (k + 1))) ^ k := by
    intro i
    have hsub0 : stepProj s k (y i - (2 : ZMod (2 ^ (k + 1) * h)) ^ i.val) = 0 := by
      rw [map_sub, hyp i, map_pow, map_ofNat, sub_self]
    rcases (stepProj_eq_zero_iff hs k _).mp hsub0 with h0 | htau
    · left
      have heq : y i = (2 : ZMod (2 ^ (k + 1) * h)) ^ i.val := sub_eq_zero.mp h0
      rw [heq]; simp only [map_pow, map_ofNat, prod_fst_pow, Prod.fst_ofNat]
    · right
      have heq : y i = (2 : ZMod (2 ^ (k + 1) * h)) ^ i.val + ((2 ^ k * h : ℕ) : ZMod _) :=
        eq_add_of_sub_eq' htau
      rw [heq, map_add, Prod.fst_add, htau_crt]
      simp only [map_pow, map_ofNat, prod_fst_pow, Prod.fst_ofNat]
  let b : Fin (s + k) → Bool := fun i =>
    decide ((ek1 (y i)).1 ≠ (2 : ZMod (2 ^ (k + 1))) ^ i.val)
  have hy_fst : ∀ i : Fin (s + k),
      (ek1 (y i)).1 = (2 : ZMod (2 ^ (k + 1))) ^ i.val +
        (if b i then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) := by
    intro i
    rcases hlift_bit i with h0 | h1
    · have hb : b i = false := by simp [b, h0]
      rw [hb]; simp [h0]
    · by_cases heq : (ek1 (y i)).1 = (2 : ZMod (2 ^ (k + 1))) ^ i.val
      · have hb : b i = false := by simp [b, heq]
        rw [hb]; simp [heq]
      · have hb : b i = true := by simp [b, heq]
        rw [hb]; simp [h1]
  have hd01_fst : (ek1 (d₀ + d₁)).1 =
      (2 : ZMod (2 ^ (k + 1))) ^ (d.val + 1) + (2 : ZMod (2 ^ (k + 1))) ^ k := by
    have hd1_eq : d₁ = d₀ + ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h)) := eq_add_of_sub_eq' hdup
    have hyd : y d = d₀ := by simp [y]
    rw [hd1_eq, map_add, map_add, Prod.fst_add, Prod.fst_add, htau_crt, ← hyd, hy_fst d]
    cases b d
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← add_assoc, ← two_mul, ← pow_succ']
    · simp only [↓reduceIte]
      have : (2 : ZMod (2 ^ (k + 1))) ^ d.val + (2 : ZMod (2 ^ (k + 1))) ^ k +
          ((2 : ZMod (2 ^ (k + 1))) ^ d.val + (2 : ZMod (2 ^ (k + 1))) ^ k +
            (2 : ZMod (2 ^ (k + 1))) ^ k) =
          (2 * (2 : ZMod (2 ^ (k + 1))) ^ d.val) +
            ((2 : ZMod (2 ^ (k + 1))) ^ k + (2 : ZMod (2 ^ (k + 1))) ^ k) +
            (2 : ZMod (2 ^ (k + 1))) ^ k := by ring
      rw [this, h2k_add, add_zero, ← pow_succ']
  have hd01_snd : (ek1 (d₀ + d₁)).2 = (2 : ZMod h) ^ (d.val + 1) := by
    have hyd : y d = d₀ := by simp [y]
    rw [map_add, Prod.snd_add, ← hyd, hy_snd d, hd1_snd, ← two_mul, ← pow_succ']
  -- Helper: any rival `kt : Fin (s + k) → ℕ` (with `mf d₁ = 0`) that has `∑ (kt i - 1) = 1` and
  -- `∑ (kt i - 1) • y i = d₁` contradicts `hL_val`!
  have no_rival : ∀ kt : Fin (s + k) → ℕ,
      (∑ i : Fin (s + k), ((kt i : ℤ) - 1) = 1) →
      (∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).1 = (ek1 d₁).1) →
      (∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).2 = (ek1 d₁).2) →
      False := by
    intro kt hcnt hfst hsnd
    let mf : ZMod (2 ^ (k + 1) * h) → ℕ := fun x =>
      if hx : ∃ i : Fin (s + k), y i = x then kt (Classical.choose hx) else 0
    have hmf_d1 : mf d₁ = 0 := by
      dsimp [mf]; exact dite_eq_right (fun ⟨i, hi⟩ => False.elim (hy_ne_d1 i hi))
    have hmf_y : ∀ i : Fin (s + k), mf (y i) = kt i := by
      intro i
      have hex : ∃ j : Fin (s + k), y j = y i := ⟨i, rfl⟩
      dsimp [mf]; rw [dite_eq_left hex]; congr 1; exact hy_inj (Classical.choose_spec hex)
    have hmf_sum : ∑ x ∈ L, mf x = #L := by
      rw [hL_card, ← hL_decomp, Finset.sum_insert hd1_not_img, hmf_d1, zero_add,
        Finset.sum_image (fun _ _ _ _ h' => hy_inj h')]
      have h1 : ∑ i : Fin (s + k), mf (y i) = ∑ i : Fin (s + k), kt i :=
        Finset.sum_congr rfl fun i _ => hmf_y i
      rw [h1]
      have hZ : ((∑ i : Fin (s + k), kt i : ℕ) : ℤ) = ((s + k + 1 : ℕ) : ℤ) := by
        have hrew : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) =
            ((∑ i : Fin (s + k), kt i : ℕ) : ℤ) - ((s + k : ℕ) : ℤ) := by
          rw [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        omega
      exact_mod_cast hZ
    have hmf_val : ∑ x ∈ L, (mf x : ZMod (2 ^ (k + 1) * h)) * x = ∑ x ∈ L, x := by
      rw [← hL_decomp]
      rw [Finset.sum_insert hd1_not_img, Finset.sum_insert hd1_not_img,
        hmf_d1, Nat.cast_zero, zero_mul, zero_add,
        Finset.sum_image (fun _ _ _ _ h' => hy_inj h'),
        Finset.sum_image (fun _ _ _ _ h' => hy_inj h')]
      have h1 : ∑ i : Fin (s + k), (mf (y i) : ZMod (2 ^ (k + 1) * h)) * y i =
          ∑ i : Fin (s + k), (kt i : ZMod (2 ^ (k + 1) * h)) * y i :=
        Finset.sum_congr rfl fun i _ => by rw [hmf_y i]
      rw [h1]
      suffices hdiff : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • y i = d₁ by
        have hcast : ∀ i : Fin (s + k), (kt i : ZMod (2 ^ (k + 1) * h)) * y i =
            ((kt i : ℤ) - 1) • y i + y i := fun i => by
          rw [sub_smul, one_smul, zsmul_eq_mul, Int.cast_natCast, sub_add_cancel]
        calc ∑ i : Fin (s + k), (kt i : ZMod (2 ^ (k + 1) * h)) * y i
            = ∑ i : Fin (s + k), (((kt i : ℤ) - 1) • y i + y i) :=
              Finset.sum_congr rfl fun i _ => hcast i
          _ = (∑ i : Fin (s + k), ((kt i : ℤ) - 1) • y i) + ∑ i : Fin (s + k), y i :=
              Finset.sum_add_distrib
          _ = d₁ + ∑ i : Fin (s + k), y i := by rw [hdiff]
      apply ek1.injective
      apply Prod.ext
      · rw [map_sum, Prod.fst_sum]
        simpa only [map_zsmul, prod_fst_zsmul] using hfst
      · rw [map_sum, Prod.snd_sum]
        simpa only [map_zsmul, prod_snd_zsmul] using hsnd
    have hcontra := hL_val mf hmf_sum hmf_val d₁ hd₁L
    rw [hmf_d1] at hcontra
    exact absurd hcontra (by decide)
  -- Helper: `2^j = 0` in `ZMod (2^(k + 1))` when `k + 1 ≤ j`.
  have hpow_big0 : ∀ j : ℕ, k + 1 ≤ j → (2 : ZMod (2 ^ (k + 1))) ^ j = 0 := by
    intro j hj
    obtain ⟨t, rfl⟩ : ∃ t, j = k + 1 + t := ⟨j - (k + 1), by omega⟩
    rw [pow_add (2 : ZMod (2 ^ (k + 1))) (k + 1) t]
    have h0 : (2 : ZMod (2 ^ (k + 1))) ^ (k + 1) = 0 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (k + 1))
    rw [h0, zero_mul]
  -- Helper: `y_j` shifted by `s` has the same second coordinate mod `h`.
  have hpow_add_s : ∀ r : ℕ, (2 : ZMod h) ^ (r + s) = (2 : ZMod h) ^ r := by
    intro r; rw [pow_add, h2m, mul_one]
  -- STEP A: Prove `d.val = k` by ruling out `d.val < k`, `s ≤ d.val`, and `k < d.val < s`.
  have hd_eq_k : d.val = k := by
    by_contra hd_ne_k
    rcases lt_or_gt_of_ne hd_ne_k with hd_lt_k | hd_gt_k
    · -- Range 2B: `0 ≤ d.val < k` (fiber-preserving chain!).
      -- Check if there exists `j ∈ [d.val + 1, k - 1]` with `b j ≠ b (j + s)`.
      let P : ℕ → Prop := fun j => d.val < j ∧ j < k ∧
        ∃ (hj : j < s + k) (hjs : j + s < s + k), b ⟨j, hj⟩ ≠ b ⟨j + s, hjs⟩
      by_cases hex : ∃ j, P j
      · -- Take the smallest `j* = Nat.find hex`!
        let jstar : ℕ := Nat.find hex
        have hjstar_spec : P jstar := Nat.find_spec hex
        obtain ⟨hd_lt_j, hj_lt_k, hj_lt, hjs_lt, hbj_ne⟩ := hjstar_spec
        have hmin : ∀ r : ℕ, d.val < r → r < jstar →
            ∀ (hr : r < s + k) (hrs : r + s < s + k), b ⟨r, hr⟩ = b ⟨r + s, hrs⟩ := by
          intro r hdr hrj hr hrs
          by_contra hne
          exact Nat.find_min hex hrj ⟨hdr, by omega, hr, hrs, hne⟩
        -- Rival: omit `d₀ (= y d)`, `d₁`, `y r` (`d < r < j*`), `y (j* + s)`;
        -- add `+2` to `y (d + s)`, `+1` to `y (r + s)` (`d < r < j*`), `+1` to `y j*`.
        let kt : Fin (s + k) → ℕ := fun i =>
          if i.val = d.val then 0
          else if d.val < i.val ∧ i.val < jstar then 0
          else if i.val = jstar + s then 0
          else if i.val = d.val + s then 3
          else if d.val + s < i.val ∧ i.val < jstar + s then 2
          else if i.val = jstar then 2
          else 1
        have hdelta : ∀ i : Fin (s + k), ((kt i : ℤ) - 1) =
            -(if i.val = d.val then (1 : ℤ) else 0)
            - (if d.val < i.val ∧ i.val < jstar then (1 : ℤ) else 0)
            - (if i.val = jstar + s then (1 : ℤ) else 0)
            + (if i.val = d.val + s then (2 : ℤ) else 0)
            + (if d.val + s < i.val ∧ i.val < jstar + s then (1 : ℤ) else 0)
            + (if i.val = jstar then (1 : ℤ) else 0) := by
          intro i; dsimp [kt]; split_ifs <;> omega
        -- Compute sums by matching each `r ∈ Ioo d.val jstar` with `r + s`.
        have hIoo_card : (univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar)).card =
            (univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val + s, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro i hi; have := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
          · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
          · intro i hi; have := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
        have hcnt : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) = 1 := by
          simp_rw [hdelta]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have h1 : (univ.filter (fun i : Fin (s + k) => i.val = d.val)).card = 1 := by
            rw [show univ.filter (fun i : Fin (s + k) => i.val = d.val) = {d} by
              ext x; simp [Fin.ext_iff]]; simp
          have h2 : (univ.filter (fun i : Fin (s + k) => i.val = jstar + s)).card = 1 := by
            rw [show univ.filter (fun i : Fin (s + k) => i.val = jstar + s) = {⟨jstar + s, hjs_lt⟩} by
              ext x; simp [Fin.ext_iff]]; simp
          have h3 : (univ.filter (fun i : Fin (s + k) => i.val = d.val + s)).card = 1 := by
            rw [show univ.filter (fun i : Fin (s + k) => i.val = d.val + s) = {⟨d.val + s, by omega⟩} by
              ext x; simp [Fin.ext_iff]]; simp
          have h4 : (univ.filter (fun i : Fin (s + k) => i.val = jstar)).card = 1 := by
            rw [show univ.filter (fun i : Fin (s + k) => i.val = jstar) = {⟨jstar, hj_lt⟩} by
              ext x; simp [Fin.ext_iff]]; simp
          rw [h1, h2, h3, h4, hIoo_card]; ring
        -- Helper to fold `∑ i : Fin (s + k), ((kt i : ℤ) - 1) • f i` cleanly.
        have hsum_fold : ∀ {G : Type} [AddCommGroup G] (f : Fin (s + k) → G),
            ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • f i =
            -f d
            - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), f i)
            - f ⟨jstar + s, hjs_lt⟩
            + (2 : ℤ) • f ⟨d.val + s, by omega⟩
            + (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), f i)
            + f ⟨jstar, hj_lt⟩ := by
          intro G _ f
          simp_rw [hdelta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, one_smul]
          have hpt : ∀ (a : Fin (s + k)) (v : G),
              ∑ i : Fin (s + k), (if i.val = a.val then v else 0) = v := by
            intro a v
            have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
            simp_rw [hiff]; simp
          have hpt' : ∀ (a : Fin (s + k)) (c : ℤ),
              ∑ i : Fin (s + k), (if i.val = a.val then c • f i else 0) = c • f a := by
            intro a c
            have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
            simp_rw [hiff]; simp
          have hpt1 : ∀ (a : Fin (s + k)),
              ∑ i : Fin (s + k), (if i.val = a.val then f i else 0) = f a := by
            intro a
            have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
            simp_rw [hiff]; simp
          rw [hpt1 d, hpt1 ⟨jstar + s, hjs_lt⟩, hpt' ⟨d.val + s, by omega⟩ 2, hpt1 ⟨jstar, hj_lt⟩,
            Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfst : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).1 = (ek1 d₁).1 := by
          rw [hsum_fold (fun i => (ek1 (y i)).1)]
          -- Move `- (ek1 (y d)).1` to RHS so RHS becomes `(ek1 (d₀ + d₁)).1`!
          have hyd : y d = d₀ := by simp [y]
          have hgoal_iff : ∀ A : ZMod (2 ^ (k + 1)),
              -(ek1 (y d)).1 + A = (ek1 d₁).1 ↔ A = (ek1 (d₀ + d₁)).1 := by
            intro A
            rw [hyd, map_add, Prod.fst_add]
            constructor <;> intro h' <;> linear_combination h'
          have hrew :
              -(ek1 (y d)).1
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), (ek1 (y i)).1)
              - (ek1 (y ⟨jstar + s, hjs_lt⟩)).1
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).1
              + (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1)
              + (ek1 (y ⟨jstar, hj_lt⟩)).1 =
              -(ek1 (y d)).1 +
              ((∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), (ek1 (y i)).1)
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).1
              + (ek1 (y ⟨jstar, hj_lt⟩)).1 - (ek1 (y ⟨jstar + s, hjs_lt⟩)).1) := by ring
          rw [hrew, hgoal_iff, hd01_fst]
          -- Pair each `r ∈ (d, j*)` with `r + s`: since `b r = b (r + s)`, `(ek1 (y (r + s))).1 - (ek1 (y r)).1 = -2^r`!
          have hpair :
              (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), (ek1 (y i)).1) =
              -(∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar),
                (2 : ZMod (2 ^ (k + 1))) ^ i.val) := by
            have hshift :
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1 =
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar),
                  if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).1 else 0 := by
              refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
              · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hbi := (Finset.mem_filter.mp hi).2
            simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hy_fst ⟨i.val + s, by omega⟩, hy_fst i, hpow_big0 (i.val + s) (by omega), zero_add,
              hmin i.val hbi.1 hbi.2 i.isLt (by omega)]
            ring
          rw [hpair]
          -- Evaluate `2 • (ek1 (y (d + s))).1 = 0`!
          have h2ds : (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).1 = 0 := by
            rw [hy_fst ⟨d.val + s, by omega⟩, zsmul_eq_mul, Int.cast_ofNat, mul_add, ← pow_succ',
              hpow_big0 (d.val + s + 1) (by omega), zero_add]
            cases b ⟨d.val + s, by omega⟩
            · simp
            · simp only [↓reduceIte]; exact h2k_mul2
          rw [h2ds, add_zero]
          -- Geometric sum: `2^(d + 1) + ∑_{r ∈ (d, j*)} 2^r = 2^j*`!
          have hgeom : (2 : ZMod (2 ^ (k + 1))) ^ (d.val + 1) +
              ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar),
                (2 : ZMod (2 ^ (k + 1))) ^ i.val =
              (2 : ZMod (2 ^ (k + 1))) ^ jstar := by
            have hbi : ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar),
                (2 : ZMod (2 ^ (k + 1))) ^ i.val =
                ∑ r ∈ Finset.Ico (d.val + 1) jstar, (2 : ZMod (2 ^ (k + 1))) ^ r := by
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
              · intro i₁ _ i₂ _ h'; exact Fin.ext h'
              · intro r hr; have := Finset.mem_Ico.mp hr
                exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [hbi]
            exact geom_sum_two_pow (d.val + 1) jstar (by omega)
          rw [hy_fst ⟨jstar, hj_lt⟩, hy_fst ⟨jstar + s, hjs_lt⟩,
            hpow_big0 (jstar + s) (by omega), zero_add]
          -- Since `b j* ≠ b (j* + s)`, one is `true` and the other is `false`!
          cases hb1 : b ⟨jstar, hj_lt⟩ <;> cases hb2 : b ⟨jstar + s, hjs_lt⟩
          · exact False.elim (hbj_ne (hb1.trans hb2.symm))
          · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            have hneg2k : -((2 : ZMod (2 ^ (k + 1))) ^ k) = (2 : ZMod (2 ^ (k + 1))) ^ k :=
              (eq_neg_of_add_eq_zero_left h2k_add).symm
            linear_combination -hgeom + hneg2k
          · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
            linear_combination -hgeom
          · exact False.elim (hbj_ne (hb1.trans hb2.symm))
        have hsnd : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).2 = (ek1 d₁).2 := by
          rw [hsum_fold (fun i => (ek1 (y i)).2)]
          have hpair :
              (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), (ek1 (y i)).2) = 0 := by
            have hshift :
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2 =
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar),
                  if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).2 else 0 := by
              refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
              · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hshift, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun i hi => ?_
            have := (Finset.mem_filter.mp hi).2
            simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hy_snd, hy_snd, hpow_add_s, sub_self]
          have hrew :
              -(ek1 (y d)).2
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), (ek1 (y i)).2)
              - (ek1 (y ⟨jstar + s, hjs_lt⟩)).2
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).2
              + (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2)
              + (ek1 (y ⟨jstar, hj_lt⟩)).2 =
              ((∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < jstar), (ek1 (y i)).2))
              + ((ek1 (y ⟨jstar, hj_lt⟩)).2 - (ek1 (y ⟨jstar + s, hjs_lt⟩)).2)
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).2 - (ek1 (y d)).2 := by ring
          rw [hrew, hpair, zero_add, hy_snd ⟨jstar, hj_lt⟩, hy_snd ⟨jstar + s, hjs_lt⟩, hpow_add_s,
            sub_self, zero_add, hy_snd ⟨d.val + s, by omega⟩, hpow_add_s, hy_snd d, hd1_snd]
          simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
        exact no_rival kt hcnt hfst hsnd
      · -- No `j ∈ (d, k)` has `b j ≠ b (j + s)`: full chain to `k`!
        have hall_eq : ∀ r : ℕ, d.val < r → r < k →
            ∀ (hr : r < s + k) (hrs : r + s < s + k), b ⟨r, hr⟩ = b ⟨r + s, hrs⟩ := by
          intro r hdr hrk hr hrs
          by_contra hne
          exact hex ⟨r, hdr, hrk, hr, hrs, hne⟩
        let kt : Fin (s + k) → ℕ := fun i =>
          if i.val = d.val then 0
          else if d.val < i.val ∧ i.val < k then 0
          else if i.val = d.val + s then 3
          else if d.val + s < i.val ∧ i.val < k + s then 2
          else 1
        have hdelta : ∀ i : Fin (s + k), ((kt i : ℤ) - 1) =
            -(if i.val = d.val then (1 : ℤ) else 0)
            - (if d.val < i.val ∧ i.val < k then (1 : ℤ) else 0)
            + (if i.val = d.val + s then (2 : ℤ) else 0)
            + (if d.val + s < i.val ∧ i.val < k + s then (1 : ℤ) else 0) := by
          intro i; dsimp [kt]; split_ifs <;> omega
        have hIoo_card : (univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k)).card =
            (univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s)).card := by
          refine Finset.card_bij (fun i hi => ⟨i.val + s, by
            have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
          · intro i hi; have := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
          · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
          · intro i hi; have := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
              Fin.ext (by dsimp; omega)⟩
        have hcnt : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) = 1 := by
          simp_rw [hdelta]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have h1 : (univ.filter (fun i : Fin (s + k) => i.val = d.val)).card = 1 := by
            rw [show univ.filter (fun i : Fin (s + k) => i.val = d.val) = {d} by
              ext x; simp [Fin.ext_iff]]; simp
          have h3 : (univ.filter (fun i : Fin (s + k) => i.val = d.val + s)).card = 1 := by
            rw [show univ.filter (fun i : Fin (s + k) => i.val = d.val + s) = {⟨d.val + s, by omega⟩} by
              ext x; simp [Fin.ext_iff]]; simp
          rw [h1, h3, hIoo_card]; ring
        have hsum_fold : ∀ {G : Type} [AddCommGroup G] (f : Fin (s + k) → G),
            ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • f i =
            -f d
            - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), f i)
            + (2 : ℤ) • f ⟨d.val + s, by omega⟩
            + (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), f i) := by
          intro G _ f
          simp_rw [hdelta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, one_smul]
          have hpt' : ∀ (a : Fin (s + k)) (c : ℤ),
              ∑ i : Fin (s + k), (if i.val = a.val then c • f i else 0) = c • f a := by
            intro a c
            have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
            simp_rw [hiff]; simp
          have hpt1 : ∀ (a : Fin (s + k)),
              ∑ i : Fin (s + k), (if i.val = a.val then f i else 0) = f a := by
            intro a
            have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
            simp_rw [hiff]; simp
          rw [hpt1 d, hpt' ⟨d.val + s, by omega⟩ 2,
            Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfst : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).1 = (ek1 d₁).1 := by
          rw [hsum_fold (fun i => (ek1 (y i)).1)]
          have hyd : y d = d₀ := by simp [y]
          have hgoal_iff : ∀ A : ZMod (2 ^ (k + 1)),
              -(ek1 (y d)).1 + A = (ek1 d₁).1 ↔ A = (ek1 (d₀ + d₁)).1 := by
            intro A; rw [hyd, map_add, Prod.fst_add]
            constructor <;> intro h' <;> linear_combination h'
          have hrew :
              -(ek1 (y d)).1
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), (ek1 (y i)).1)
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).1
              + (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).1) =
              -(ek1 (y d)).1 +
              ((∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).1)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), (ek1 (y i)).1)
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).1) := by ring
          rw [hrew, hgoal_iff, hd01_fst]
          have hpair :
              (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).1)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), (ek1 (y i)).1) =
              -(∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k),
                (2 : ZMod (2 ^ (k + 1))) ^ i.val) := by
            have hshift :
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).1 =
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k),
                  if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).1 else 0 := by
              refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
              · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hshift, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hbi := (Finset.mem_filter.mp hi).2
            simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hy_fst ⟨i.val + s, by omega⟩, hy_fst i, hpow_big0 (i.val + s) (by omega), zero_add,
              hall_eq i.val hbi.1 hbi.2 i.isLt (by omega)]
            ring
          rw [hpair]
          have h2ds : (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).1 = 0 := by
            rw [hy_fst ⟨d.val + s, by omega⟩, zsmul_eq_mul, Int.cast_ofNat, mul_add, ← pow_succ',
              hpow_big0 (d.val + s + 1) (by omega), zero_add]
            cases b ⟨d.val + s, by omega⟩
            · simp
            · simp only [↓reduceIte]; exact h2k_mul2
          rw [h2ds, add_zero]
          have hgeom : (2 : ZMod (2 ^ (k + 1))) ^ (d.val + 1) +
              ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k),
                (2 : ZMod (2 ^ (k + 1))) ^ i.val =
              (2 : ZMod (2 ^ (k + 1))) ^ k := by
            have hbi : ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k),
                (2 : ZMod (2 ^ (k + 1))) ^ i.val =
                ∑ r ∈ Finset.Ico (d.val + 1) k, (2 : ZMod (2 ^ (k + 1))) ^ r := by
              refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
              · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
              · intro i₁ _ i₂ _ h'; exact Fin.ext h'
              · intro r hr; have := Finset.mem_Ico.mp hr
                exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
            rw [hbi]
            exact geom_sum_two_pow (d.val + 1) k (by omega)
          linear_combination -hgeom - h2k_add
        have hsnd : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).2 = (ek1 d₁).2 := by
          rw [hsum_fold (fun i => (ek1 (y i)).2)]
          have hpair :
              (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).2)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), (ek1 (y i)).2) = 0 := by
            have hshift :
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).2 =
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k),
                  if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).2 else 0 := by
              refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
              · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                  Fin.ext (by dsimp; omega)⟩
              · intro i hi; have := (Finset.mem_filter.mp hi).2
                simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hshift, ← Finset.sum_sub_distrib]
            refine Finset.sum_eq_zero fun i hi => ?_
            have := (Finset.mem_filter.mp hi).2
            simp only [show i.val + s < s + k by omega, ↓reduceDIte]
            rw [hy_snd, hy_snd, hpow_add_s, sub_self]
          have hrew :
              -(ek1 (y d)).2
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), (ek1 (y i)).2)
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).2
              + (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).2) =
              ((∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val + s < i.val ∧ i.val < k + s), (ek1 (y i)).2)
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => d.val < i.val ∧ i.val < k), (ek1 (y i)).2))
              + (2 : ℤ) • (ek1 (y ⟨d.val + s, by omega⟩)).2 - (ek1 (y d)).2 := by ring
          rw [hrew, hpair, zero_add, hy_snd ⟨d.val + s, by omega⟩, hpow_add_s, hy_snd d, hd1_snd]
          simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
        exact no_rival kt hcnt hfst hsnd
    · -- `d.val > k`: split into Range 2D (`k < d.val < s`) and Range 2C (`s ≤ d.val < s + k`).
      by_cases hd_lt_s : d.val < s
      · -- Range 2D: `k < d.val < s`.
        -- Replace `{d₀, d₁}` by `y (d + 1)`, and split `y k` into `2 * y (k - 1 + s)` (if `b (d + 1) = b k`)
        -- or `2 * y (k - 1)` (if `b (d + 1) ≠ b k`).
        let ik : Fin (s + k) := ⟨k, by omega⟩
        let id1 : Fin (s + k) := ⟨d.val + 1, by omega⟩
        let im : Fin (s + k) := if b id1 = b ik then ⟨k - 1 + s, by omega⟩ else ⟨k - 1, by omega⟩
        have hd_ne_ik : d ≠ ik := by intro h'; have := congrArg Fin.val h'; dsimp [ik] at this; omega
        have hd_ne_id1 : d ≠ id1 := by intro h'; have := congrArg Fin.val h'; dsimp [id1] at this; omega
        have hik_ne_id1 : ik ≠ id1 := by intro h'; have := congrArg Fin.val h'; dsimp [ik, id1] at this; omega
        have hd_ne_im : d ≠ im := by
          intro h'; have := congrArg Fin.val h'; dsimp [im] at this; split_ifs at this <;> (dsimp at this; omega)
        have hik_ne_im : ik ≠ im := by
          intro h'; have := congrArg Fin.val h'; dsimp [ik, im] at this; split_ifs at this <;> (dsimp at this; omega)
        let kt : Fin (s + k) → ℕ := fun i =>
          (if i = d ∨ i = ik then 0 else 1) + (if i = id1 then 1 else 0) + (if i = im then 2 else 0)
        have hdelta : ∀ i : Fin (s + k), ((kt i : ℤ) - 1) =
            -(if i = d then (1 : ℤ) else 0) - (if i = ik then (1 : ℤ) else 0) +
            (if i = id1 then (1 : ℤ) else 0) + (if i = im then (2 : ℤ) else 0) := by
          intro i; dsimp [kt]; push_cast
          by_cases h1 : i = d
          · subst h1; simp only [true_or, ↓reduceIte, hd_ne_ik]; split_ifs <;> omega
          · by_cases h2 : i = ik
            · subst h2; simp only [h1, or_true, ↓reduceIte]; split_ifs <;> omega
            · simp only [h1, h2, or_self, ↓reduceIte]; split_ifs <;> omega
        have hcnt : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) = 1 := by
          simp_rw [hdelta]
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hsum_fold : ∀ {G : Type} [AddCommGroup G] (f : Fin (s + k) → G),
            ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • f i =
            -f d - f ik + f id1 + (2 : ℤ) • f im := by
          intro G _ f
          simp only [hdelta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, one_smul]
        have hfst : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).1 = (ek1 d₁).1 := by
          rw [hsum_fold (fun i => (ek1 (y i)).1)]
          have hyd : y d = d₀ := by simp [y]
          have hgoal_iff : -(ek1 (y d)).1 - (ek1 (y ik)).1 + (ek1 (y id1)).1 +
              (2 : ℤ) • (ek1 (y im)).1 = (ek1 d₁).1 ↔
              -(ek1 (y ik)).1 + (ek1 (y id1)).1 + (2 : ℤ) • (ek1 (y im)).1 = (ek1 (d₀ + d₁)).1 := by
            rw [hyd, map_add, Prod.fst_add]
            constructor <;> intro h' <;> linear_combination h'
          rw [hgoal_iff, hd01_fst, hpow_big0 (d.val + 1) (by omega), zero_add,
            hy_fst ik, hy_fst id1, hpow_big0 id1.val (by dsimp [id1]; omega), zero_add]
          dsimp [im]
          by_cases hbb : b id1 = b ik <;> simp only [hbb, ↓reduceIte]
          · -- `b id1 = b ik`, `im = k - 1 + s`: `2 • (0 + b * 2^k) = 0`, and `-(2^k + b*2^k) + b*2^k = -2^k = 2^k`!
            rw [hy_fst ⟨k - 1 + s, by omega⟩, hpow_big0 (k - 1 + s) (by omega), zero_add]
            have h2im : (2 : ℤ) • (if b ⟨k - 1 + s, by omega⟩ then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) = 0 := by
              cases b ⟨k - 1 + s, by omega⟩
              · simp
              · simp only [↓reduceIte, zsmul_eq_mul, Int.cast_ofNat]; exact h2k_mul2
            rw [h2im, add_zero]
            have hikv : ik.val = k := rfl
            rw [hikv]
            linear_combination -h2k_add
          · -- `b id1 ≠ b ik`, `im = k - 1`: `2 • (2^(k - 1) + b * 2^k) = 2^k`!
            rw [hy_fst ⟨k - 1, by omega⟩]
            have h2im : (2 : ℤ) • ((2 : ZMod (2 ^ (k + 1))) ^ (k - 1) +
                if b ⟨k - 1, by omega⟩ then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) =
                (2 : ZMod (2 ^ (k + 1))) ^ k := by
              rw [zsmul_eq_mul, Int.cast_ofNat, mul_add]
              have h1 : (2 : ZMod (2 ^ (k + 1))) * (2 : ZMod (2 ^ (k + 1))) ^ (k - 1) =
                  (2 : ZMod (2 ^ (k + 1))) ^ k := by
                rw [← pow_succ', show k - 1 + 1 = k by omega]
              rw [h1]
              cases b ⟨k - 1, by omega⟩
              · simp
              · simp only [↓reduceIte, h2k_mul2, add_zero]
            rw [h2im]
            have hikv : ik.val = k := rfl
            rw [hikv]
            cases hb1 : b id1 <;> cases hb2 : b ik
            · exact False.elim (hbb (hb1.trans hb2.symm))
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              linear_combination -h2k_add
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              ring
            · exact False.elim (hbb (hb1.trans hb2.symm))
        have hsnd : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).2 = (ek1 d₁).2 := by
          rw [hsum_fold (fun i => (ek1 (y i)).2)]
          have hyd : y d = d₀ := by simp [y]
          have hgoal_iff : -(ek1 (y d)).2 - (ek1 (y ik)).2 + (ek1 (y id1)).2 +
              (2 : ℤ) • (ek1 (y im)).2 = (ek1 d₁).2 ↔
              -(ek1 (y ik)).2 + (ek1 (y id1)).2 + (2 : ℤ) • (ek1 (y im)).2 = (ek1 (d₀ + d₁)).2 := by
            rw [hyd, map_add, Prod.snd_add]
            constructor <;> intro h' <;> linear_combination h'
          rw [hgoal_iff, hd01_snd, hy_snd ik, hy_snd id1]
          have him_snd : (2 : ℤ) • (ek1 (y im)).2 = (2 : ZMod h) ^ k := by
            dsimp [im]
            split_ifs
            · rw [hy_snd, hpow_add_s, zsmul_eq_mul, Int.cast_ofNat, ← pow_succ', show k - 1 + 1 = k by omega]
            · rw [hy_snd, zsmul_eq_mul, Int.cast_ofNat, ← pow_succ', show k - 1 + 1 = k by omega]
          rw [him_snd]
          have hikv : ik.val = k := rfl
          have hid1v : id1.val = d.val + 1 := rfl
          rw [hikv, hid1v]; ring
        exact no_rival kt hcnt hfst hsnd
      · -- Range 2C: `s ≤ d.val < s + k` (exact mirror of Range 2B with `r₀ = d.val - s < k`!).
        let r0 : ℕ := d.val - s
        have hr0_lt_k : r0 < k := by omega
        have hd_eq_r0s : d.val = r0 + s := by omega
        let P : ℕ → Prop := fun j => r0 < j ∧ j < k ∧
          ∃ (hj : j < s + k) (hjs : j + s < s + k), b ⟨j, hj⟩ ≠ b ⟨j + s, hjs⟩
        by_cases hex : ∃ j, P j
        · let jstar : ℕ := Nat.find hex
          obtain ⟨hr0_lt_j, hj_lt_k, hj_lt, hjs_lt, hbj_ne⟩ := Nat.find_spec hex
          have hmin : ∀ r : ℕ, r0 < r → r < jstar →
              ∀ (hr : r < s + k) (hrs : r + s < s + k), b ⟨r, hr⟩ = b ⟨r + s, hrs⟩ := by
            intro r hdr hrj hr hrs
            by_contra hne
            exact Nat.find_min hex hrj ⟨hdr, by omega, hr, hrs, hne⟩
          -- Mirror rival: omit `d₀ (= y d)`, `d₁`, `y (r + s)` (`r0 < r < j*`), `y j*`;
          -- add `+2` to `y r0`, `+1` to `y r` (`r0 < r < j*`), `+1` to `y (j* + s)`.
          let kt : Fin (s + k) → ℕ := fun i =>
            if i.val = d.val then 0
            else if r0 + s < i.val ∧ i.val < jstar + s then 0
            else if i.val = jstar then 0
            else if i.val = r0 then 3
            else if r0 < i.val ∧ i.val < jstar then 2
            else if i.val = jstar + s then 2
            else 1
          have hdelta : ∀ i : Fin (s + k), ((kt i : ℤ) - 1) =
              -(if i.val = d.val then (1 : ℤ) else 0)
              - (if r0 + s < i.val ∧ i.val < jstar + s then (1 : ℤ) else 0)
              - (if i.val = jstar then (1 : ℤ) else 0)
              + (if i.val = r0 then (2 : ℤ) else 0)
              + (if r0 < i.val ∧ i.val < jstar then (1 : ℤ) else 0)
              + (if i.val = jstar + s then (1 : ℤ) else 0) := by
            intro i; dsimp [kt]; split_ifs <;> omega
          have hIoo_card : (univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar)).card =
              (univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val + s, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
            · intro i hi; have := (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
            · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
            · intro i hi; have := (Finset.mem_filter.mp hi).2
              exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩
          have hcnt : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) = 1 := by
            simp_rw [hdelta]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have h1 : (univ.filter (fun i : Fin (s + k) => i.val = d.val)).card = 1 := by
              rw [show univ.filter (fun i : Fin (s + k) => i.val = d.val) = {d} by
                ext x; simp [Fin.ext_iff]]; simp
            have h2 : (univ.filter (fun i : Fin (s + k) => i.val = jstar)).card = 1 := by
              rw [show univ.filter (fun i : Fin (s + k) => i.val = jstar) = {⟨jstar, hj_lt⟩} by
                ext x; simp [Fin.ext_iff]]; simp
            have h3 : (univ.filter (fun i : Fin (s + k) => i.val = r0)).card = 1 := by
              rw [show univ.filter (fun i : Fin (s + k) => i.val = r0) = {⟨r0, by omega⟩} by
                ext x; simp [Fin.ext_iff]]; simp
            have h4 : (univ.filter (fun i : Fin (s + k) => i.val = jstar + s)).card = 1 := by
              rw [show univ.filter (fun i : Fin (s + k) => i.val = jstar + s) = {⟨jstar + s, hjs_lt⟩} by
                ext x; simp [Fin.ext_iff]]; simp
            rw [h1, h2, h3, h4, hIoo_card]; ring
          have hsum_fold : ∀ {G : Type} [AddCommGroup G] (f : Fin (s + k) → G),
              ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • f i =
              -f d
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), f i)
              - f ⟨jstar, hj_lt⟩
              + (2 : ℤ) • f ⟨r0, by omega⟩
              + (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), f i)
              + f ⟨jstar + s, hjs_lt⟩ := by
            intro G _ f
            simp_rw [hdelta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, one_smul]
            have hpt' : ∀ (a : Fin (s + k)) (c : ℤ),
                ∑ i : Fin (s + k), (if i.val = a.val then c • f i else 0) = c • f a := by
              intro a c
              have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
              simp_rw [hiff]; simp
            have hpt1 : ∀ (a : Fin (s + k)),
                ∑ i : Fin (s + k), (if i.val = a.val then f i else 0) = f a := by
              intro a
              have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
              simp_rw [hiff]; simp
            rw [hpt1 d, hpt1 ⟨jstar, hj_lt⟩, hpt' ⟨r0, by omega⟩ 2, hpt1 ⟨jstar + s, hjs_lt⟩,
              Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hfst : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).1 = (ek1 d₁).1 := by
            rw [hsum_fold (fun i => (ek1 (y i)).1)]
            have hyd : y d = d₀ := by simp [y]
            have hgoal_iff : ∀ A : ZMod (2 ^ (k + 1)),
                -(ek1 (y d)).1 + A = (ek1 d₁).1 ↔ A = (ek1 (d₀ + d₁)).1 := by
              intro A; rw [hyd, map_add, Prod.fst_add]
              constructor <;> intro h' <;> linear_combination h'
            have hrew :
                -(ek1 (y d)).1
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1)
                - (ek1 (y ⟨jstar, hj_lt⟩)).1
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).1
                + (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), (ek1 (y i)).1)
                + (ek1 (y ⟨jstar + s, hjs_lt⟩)).1 =
                -(ek1 (y d)).1 +
                ((∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), (ek1 (y i)).1)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1)
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).1
                + (ek1 (y ⟨jstar + s, hjs_lt⟩)).1 - (ek1 (y ⟨jstar, hj_lt⟩)).1) := by ring
            rw [hrew, hgoal_iff, hd01_fst, hpow_big0 (d.val + 1) (by omega), zero_add]
            have hpair :
                (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), (ek1 (y i)).1)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1) =
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar),
                  (2 : ZMod (2 ^ (k + 1))) ^ i.val := by
              have hshift :
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).1 =
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar),
                    if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).1 else 0 := by
                refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                  have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
                · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hshift, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hbi := (Finset.mem_filter.mp hi).2
              simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hy_fst i, hy_fst ⟨i.val + s, by omega⟩, hpow_big0 (i.val + s) (by omega), zero_add,
                hmin i.val hbi.1 hbi.2 i.isLt (by omega)]
              ring
            rw [hpair]
            have h2r0 : (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).1 = (2 : ZMod (2 ^ (k + 1))) ^ (r0 + 1) := by
              rw [hy_fst ⟨r0, by omega⟩, zsmul_eq_mul, Int.cast_ofNat, mul_add, ← pow_succ']
              cases b ⟨r0, by omega⟩
              · simp
              · simp only [↓reduceIte, h2k_mul2, add_zero]
            rw [h2r0]
            have hgeom : (2 : ZMod (2 ^ (k + 1))) ^ (r0 + 1) +
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar),
                  (2 : ZMod (2 ^ (k + 1))) ^ i.val =
                (2 : ZMod (2 ^ (k + 1))) ^ jstar := by
              have hbi : ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar),
                  (2 : ZMod (2 ^ (k + 1))) ^ i.val =
                  ∑ r ∈ Finset.Ico (r0 + 1) jstar, (2 : ZMod (2 ^ (k + 1))) ^ r := by
                refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
                · intro i₁ _ i₂ _ h'; exact Fin.ext h'
                · intro r hr; have := Finset.mem_Ico.mp hr
                  exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
              rw [hbi]
              exact geom_sum_two_pow (r0 + 1) jstar (by omega)
            rw [hy_fst ⟨jstar + s, hjs_lt⟩, hpow_big0 (jstar + s) (by omega), zero_add,
              hy_fst ⟨jstar, hj_lt⟩]
            cases hb1 : b ⟨jstar, hj_lt⟩ <;> cases hb2 : b ⟨jstar + s, hjs_lt⟩
            · exact False.elim (hbj_ne (hb1.trans hb2.symm))
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
              linear_combination hgeom
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hneg2k : -((2 : ZMod (2 ^ (k + 1))) ^ k) = (2 : ZMod (2 ^ (k + 1))) ^ k :=
                (eq_neg_of_add_eq_zero_left h2k_add).symm
              linear_combination hgeom + hneg2k
            · exact False.elim (hbj_ne (hb1.trans hb2.symm))
          have hsnd : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).2 = (ek1 d₁).2 := by
            rw [hsum_fold (fun i => (ek1 (y i)).2)]
            have hpair :
                (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), (ek1 (y i)).2)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2) = 0 := by
              have hshift :
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2 =
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar),
                    if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).2 else 0 := by
                refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                  have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
                · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hshift, ← Finset.sum_sub_distrib]
              refine Finset.sum_eq_zero fun i hi => ?_
              have := (Finset.mem_filter.mp hi).2
              simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hy_snd, hy_snd, hpow_add_s, sub_self]
            have hrew :
                -(ek1 (y d)).2
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2)
                - (ek1 (y ⟨jstar, hj_lt⟩)).2
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).2
                + (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), (ek1 (y i)).2)
                + (ek1 (y ⟨jstar + s, hjs_lt⟩)).2 =
                ((∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < jstar), (ek1 (y i)).2)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < jstar + s), (ek1 (y i)).2))
                + ((ek1 (y ⟨jstar + s, hjs_lt⟩)).2 - (ek1 (y ⟨jstar, hj_lt⟩)).2)
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).2 - (ek1 (y d)).2 := by ring
            rw [hrew, hpair, zero_add, hy_snd ⟨jstar + s, hjs_lt⟩, hy_snd ⟨jstar, hj_lt⟩, hpow_add_s,
              sub_self, zero_add, hy_snd ⟨r0, by omega⟩, hy_snd d, hd1_snd, hd_eq_r0s, hpow_add_s]
            simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
          exact no_rival kt hcnt hfst hsnd
        · -- No `j ∈ (r0, k)` has `b j ≠ b (j + s)`: full mirror chain to `k`!
          have hall_eq : ∀ r : ℕ, r0 < r → r < k →
              ∀ (hr : r < s + k) (hrs : r + s < s + k), b ⟨r, hr⟩ = b ⟨r + s, hrs⟩ := by
            intro r hdr hrk hr hrs
            by_contra hne
            exact hex ⟨r, hdr, hrk, hr, hrs, hne⟩
          let kt : Fin (s + k) → ℕ := fun i =>
            if i.val = d.val then 0
            else if r0 + s < i.val ∧ i.val < k + s then 0
            else if i.val = r0 then 3
            else if r0 < i.val ∧ i.val < k then 2
            else 1
          have hdelta : ∀ i : Fin (s + k), ((kt i : ℤ) - 1) =
              -(if i.val = d.val then (1 : ℤ) else 0)
              - (if r0 + s < i.val ∧ i.val < k + s then (1 : ℤ) else 0)
              + (if i.val = r0 then (2 : ℤ) else 0)
              + (if r0 < i.val ∧ i.val < k then (1 : ℤ) else 0) := by
            intro i; dsimp [kt]; split_ifs <;> omega
          have hIoo_card : (univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k)).card =
              (univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s)).card := by
            refine Finset.card_bij (fun i hi => ⟨i.val + s, by
              have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_
            · intro i hi; have := (Finset.mem_filter.mp hi).2
              exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
            · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
            · intro i hi; have := (Finset.mem_filter.mp hi).2
              exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                Fin.ext (by dsimp; omega)⟩
          have hcnt : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) = 1 := by
            simp_rw [hdelta]
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
              Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
            have h1 : (univ.filter (fun i : Fin (s + k) => i.val = d.val)).card = 1 := by
              rw [show univ.filter (fun i : Fin (s + k) => i.val = d.val) = {d} by
                ext x; simp [Fin.ext_iff]]; simp
            have h3 : (univ.filter (fun i : Fin (s + k) => i.val = r0)).card = 1 := by
              rw [show univ.filter (fun i : Fin (s + k) => i.val = r0) = {⟨r0, by omega⟩} by
                ext x; simp [Fin.ext_iff]]; simp
            rw [h1, h3, hIoo_card]; ring
          have hsum_fold : ∀ {G : Type} [AddCommGroup G] (f : Fin (s + k) → G),
              ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • f i =
              -f d
              - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), f i)
              + (2 : ℤ) • f ⟨r0, by omega⟩
              + (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), f i) := by
            intro G _ f
            simp_rw [hdelta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
              Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, one_smul]
            have hpt' : ∀ (a : Fin (s + k)) (c : ℤ),
                ∑ i : Fin (s + k), (if i.val = a.val then c • f i else 0) = c • f a := by
              intro a c
              have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
              simp_rw [hiff]; simp
            have hpt1 : ∀ (a : Fin (s + k)),
                ∑ i : Fin (s + k), (if i.val = a.val then f i else 0) = f a := by
              intro a
              have hiff : ∀ i : Fin (s + k), (i.val = a.val) ↔ (i = a) := fun i => Fin.ext_iff.symm
              simp_rw [hiff]; simp
            rw [hpt1 d, hpt' ⟨r0, by omega⟩ 2,
              Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hfst : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).1 = (ek1 d₁).1 := by
            rw [hsum_fold (fun i => (ek1 (y i)).1)]
            have hyd : y d = d₀ := by simp [y]
            have hgoal_iff : ∀ A : ZMod (2 ^ (k + 1)),
                -(ek1 (y d)).1 + A = (ek1 d₁).1 ↔ A = (ek1 (d₀ + d₁)).1 := by
              intro A; rw [hyd, map_add, Prod.fst_add]
              constructor <;> intro h' <;> linear_combination h'
            have hrew :
                -(ek1 (y d)).1
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).1)
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).1
                + (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), (ek1 (y i)).1) =
                -(ek1 (y d)).1 +
                ((∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), (ek1 (y i)).1)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).1)
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).1) := by ring
            rw [hrew, hgoal_iff, hd01_fst, hpow_big0 (d.val + 1) (by omega), zero_add]
            have hpair :
                (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), (ek1 (y i)).1)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).1) =
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k),
                  (2 : ZMod (2 ^ (k + 1))) ^ i.val := by
              have hshift :
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).1 =
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k),
                    if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).1 else 0 := by
                refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                  have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
                · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hshift, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              have hbi := (Finset.mem_filter.mp hi).2
              simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hy_fst i, hy_fst ⟨i.val + s, by omega⟩, hpow_big0 (i.val + s) (by omega), zero_add,
                hall_eq i.val hbi.1 hbi.2 i.isLt (by omega)]
              ring
            rw [hpair]
            have h2r0 : (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).1 = (2 : ZMod (2 ^ (k + 1))) ^ (r0 + 1) := by
              rw [hy_fst ⟨r0, by omega⟩, zsmul_eq_mul, Int.cast_ofNat, mul_add, ← pow_succ']
              cases b ⟨r0, by omega⟩
              · simp
              · simp only [↓reduceIte, h2k_mul2, add_zero]
            rw [h2r0]
            have hgeom : (2 : ZMod (2 ^ (k + 1))) ^ (r0 + 1) +
                ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k),
                  (2 : ZMod (2 ^ (k + 1))) ^ i.val =
                (2 : ZMod (2 ^ (k + 1))) ^ k := by
              have hbi : ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k),
                  (2 : ZMod (2 ^ (k + 1))) ^ i.val =
                  ∑ r ∈ Finset.Ico (r0 + 1) k, (2 : ZMod (2 ^ (k + 1))) ^ r := by
                refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
                · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_Ico.mpr ⟨by omega, this.2⟩
                · intro i₁ _ i₂ _ h'; exact Fin.ext h'
                · intro r hr; have := Finset.mem_Ico.mp hr
                  exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, rfl⟩
              rw [hbi]
              exact geom_sum_two_pow (r0 + 1) k (by omega)
            linear_combination hgeom
          have hsnd : ∑ i : Fin (s + k), ((kt i : ℤ) - 1) • (ek1 (y i)).2 = (ek1 d₁).2 := by
            rw [hsum_fold (fun i => (ek1 (y i)).2)]
            have hpair :
                (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), (ek1 (y i)).2)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).2) = 0 := by
              have hshift :
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).2 =
                  ∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k),
                    if hlt : i.val + s < s + k then (ek1 (y ⟨i.val + s, hlt⟩)).2 else 0 := by
                refine (Finset.sum_bij (fun i hi => ⟨i.val + s, by
                  have := (Finset.mem_filter.mp hi).2; omega⟩) ?_ ?_ ?_ ?_).symm
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩
                · intro i₁ _ i₂ _ h'; exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  exact ⟨⟨i.val - s, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
                    Fin.ext (by dsimp; omega)⟩
                · intro i hi; have := (Finset.mem_filter.mp hi).2
                  simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hshift, ← Finset.sum_sub_distrib]
              refine Finset.sum_eq_zero fun i hi => ?_
              have := (Finset.mem_filter.mp hi).2
              simp only [show i.val + s < s + k by omega, ↓reduceDIte]
              rw [hy_snd, hy_snd, hpow_add_s, sub_self]
            have hrew :
                -(ek1 (y d)).2
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).2)
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).2
                + (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), (ek1 (y i)).2) =
                ((∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 < i.val ∧ i.val < k), (ek1 (y i)).2)
                - (∑ i ∈ univ.filter (fun i : Fin (s + k) => r0 + s < i.val ∧ i.val < k + s), (ek1 (y i)).2))
                + (2 : ℤ) • (ek1 (y ⟨r0, by omega⟩)).2 - (ek1 (y d)).2 := by ring
            rw [hrew, hpair, zero_add, hy_snd ⟨r0, by omega⟩, hy_snd d, hd1_snd, hd_eq_r0s, hpow_add_s]
            simp only [zsmul_eq_mul, Int.cast_ofNat]; ring
          exact no_rival kt hcnt hfst hsnd
  -- STEP B: Now `d.val = k`! Show all `i ≥ 1, i ≠ d` have `b i = b (k + 1)`.
  let ik1 : Fin (s + k) := ⟨k + 1, by omega⟩
  have hd_ne_ik1 : d ≠ ik1 := by intro h'; have := congrArg Fin.val h'; dsimp [ik1] at this; omega
  have hbits_eq : ∀ i : Fin (s + k), 1 ≤ i.val → i ≠ d → b i = b ik1 := by
    intro i hi1 hid
    by_cases hi_ik1 : i = ik1
    · rw [hi_ik1]
    · by_contra hne_b
      let iprev : Fin (s + k) := ⟨i.val - 1, by omega⟩
      have hd_ne_iprev : d ≠ iprev := by
        intro h'; have := congrArg Fin.val h'; dsimp [iprev] at this
        apply hi_ik1; exact Fin.ext (by dsimp [ik1]; omega)
      have hi_ne_iprev : i ≠ iprev := by
        intro h'; have := congrArg Fin.val h'; dsimp [iprev] at this; omega
      let kt : Fin (s + k) → ℕ := fun t =>
        (if t = d ∨ t = i then 0 else 1) + (if t = ik1 then 1 else 0) + (if t = iprev then 2 else 0)
      have hdelta : ∀ t : Fin (s + k), ((kt t : ℤ) - 1) =
          -(if t = d then (1 : ℤ) else 0) - (if t = i then (1 : ℤ) else 0) +
          (if t = ik1 then (1 : ℤ) else 0) + (if t = iprev then (2 : ℤ) else 0) := by
        intro t; dsimp [kt]; push_cast
        by_cases h1 : t = d
        · subst h1; simp only [true_or, ↓reduceIte, hid.symm]; split_ifs <;> omega
        · by_cases h2 : t = i
          · subst h2; simp only [h1, or_true, ↓reduceIte]; split_ifs; omega
          · simp only [h1, h2, or_self, ↓reduceIte]; split_ifs <;> omega
      have hcnt : ∑ t : Fin (s + k), ((kt t : ℤ) - 1) = 1 := by
        simp_rw [hdelta]
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hsum_fold : ∀ {G : Type} [AddCommGroup G] (f : Fin (s + k) → G),
          ∑ t : Fin (s + k), ((kt t : ℤ) - 1) • f t =
          -f d - f i + f ik1 + (2 : ℤ) • f iprev := by
        intro G _ f
        simp only [hdelta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, one_smul]
      have hfst : ∑ t : Fin (s + k), ((kt t : ℤ) - 1) • (ek1 (y t)).1 = (ek1 d₁).1 := by
        rw [hsum_fold (fun t => (ek1 (y t)).1)]
        have hyd : y d = d₀ := by simp [y]
        have hgoal_iff : -(ek1 (y d)).1 - (ek1 (y i)).1 + (ek1 (y ik1)).1 +
            (2 : ℤ) • (ek1 (y iprev)).1 = (ek1 d₁).1 ↔
            -(ek1 (y i)).1 + (ek1 (y ik1)).1 + (2 : ℤ) • (ek1 (y iprev)).1 = (ek1 (d₀ + d₁)).1 := by
          rw [hyd, map_add, Prod.fst_add]
          constructor <;> intro h' <;> linear_combination h'
        rw [hgoal_iff, hd01_fst, hd_eq_k, hpow_big0 (k + 1) le_rfl, zero_add,
          hy_fst i, hy_fst ik1, hpow_big0 ik1.val (by dsimp [ik1]; omega), zero_add, hy_fst iprev]
        have h2ip : (2 : ℤ) • ((2 : ZMod (2 ^ (k + 1))) ^ iprev.val +
            if b iprev then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) =
            (2 : ZMod (2 ^ (k + 1))) ^ i.val := by
          rw [zsmul_eq_mul, Int.cast_ofNat, mul_add, ← pow_succ',
            show iprev.val + 1 = i.val by dsimp [iprev]; omega]
          cases b iprev
          · simp
          · simp only [↓reduceIte, h2k_mul2, add_zero]
        rw [h2ip]
        cases hb1 : b i <;> cases hb2 : b ik1
        · exact False.elim (hne_b (hb1.trans hb2.symm))
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; ring
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          have hneg2k : -((2 : ZMod (2 ^ (k + 1))) ^ k) = (2 : ZMod (2 ^ (k + 1))) ^ k :=
            (eq_neg_of_add_eq_zero_left h2k_add).symm
          linear_combination hneg2k
        · exact False.elim (hne_b (hb1.trans hb2.symm))
      have hsnd : ∑ t : Fin (s + k), ((kt t : ℤ) - 1) • (ek1 (y t)).2 = (ek1 d₁).2 := by
        rw [hsum_fold (fun t => (ek1 (y t)).2)]
        have hyd : y d = d₀ := by simp [y]
        have hgoal_iff : -(ek1 (y d)).2 - (ek1 (y i)).2 + (ek1 (y ik1)).2 +
            (2 : ℤ) • (ek1 (y iprev)).2 = (ek1 d₁).2 ↔
            -(ek1 (y i)).2 + (ek1 (y ik1)).2 + (2 : ℤ) • (ek1 (y iprev)).2 = (ek1 (d₀ + d₁)).2 := by
          rw [hyd, map_add, Prod.snd_add]
          constructor <;> intro h' <;> linear_combination h'
        rw [hgoal_iff, hd01_snd, hd_eq_k, hy_snd i, hy_snd ik1, hy_snd iprev,
          zsmul_eq_mul, Int.cast_ofNat, ← pow_succ', show iprev.val + 1 = i.val by dsimp [iprev]; omega]
        have hik1v : ik1.val = k + 1 := rfl
        rw [hik1v]; ring
      exact no_rival kt hcnt hfst hsnd
  -- STEP C: Construct the explicit affine map `x ↦ u * x + t` sending `L` onto `canonicalBinarySet s (k + 1)`!
  let b0 : Bool := b ⟨0, by omega⟩
  let b1 : Bool := b ik1
  -- In CRT `ZMod (2^(k + 1)) × ZMod h`:
  -- First shift by `t_crt = (if b1 then 2^k else 0, 0)`, then scale by `u_crt = (if b0 ≠ b1 then 1 + 2^k else 1, 1)`!
  -- Combined: `x ↦ u * x + u * t_crt = u * x + t_crt` (since `(1 + 2^k) * 2^k = 2^k` in `ZMod (2^(k + 1))`!).
  let u1 : ZMod (2 ^ (k + 1)) := if b0 != b1 then 1 + (2 : ZMod (2 ^ (k + 1))) ^ k else 1
  have hu1_sq : u1 * u1 = 1 := by
    dsimp [u1]
    cases b0 <;> cases b1
    · simp
    · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, ↓reduceIte]
      have : (1 + (2 : ZMod (2 ^ (k + 1))) ^ k) * (1 + (2 : ZMod (2 ^ (k + 1))) ^ k) =
          1 + ((2 : ZMod (2 ^ (k + 1))) ^ k + (2 : ZMod (2 ^ (k + 1))) ^ k) +
          (2 : ZMod (2 ^ (k + 1))) ^ (k + k) := by rw [pow_add]; ring
      rw [this, h2k_add, add_zero, hpow_big0 (k + k) (by omega), add_zero]
    · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte]
      have : (1 + (2 : ZMod (2 ^ (k + 1))) ^ k) * (1 + (2 : ZMod (2 ^ (k + 1))) ^ k) =
          1 + ((2 : ZMod (2 ^ (k + 1))) ^ k + (2 : ZMod (2 ^ (k + 1))) ^ k) +
          (2 : ZMod (2 ^ (k + 1))) ^ (k + k) := by rw [pow_add]; ring
      rw [this, h2k_add, add_zero, hpow_big0 (k + k) (by omega), add_zero]
    · simp
  let u_elem : ZMod (2 ^ (k + 1) * h) := ek1.symm (u1, 1)
  have hu_sq : u_elem * u_elem = 1 := by
    apply ek1.injective
    simp only [u_elem, map_mul, map_one, RingEquiv.apply_symm_apply]
    apply Prod.ext
    · exact hu1_sq
    · simp
  let u : (ZMod (2 ^ (k + 1) * h))ˣ := ⟨u_elem, u_elem, hu_sq, hu_sq⟩
  let t1 : ZMod (2 ^ (k + 1)) := if b1 then (2 : ZMod (2 ^ (k + 1))) ^ k else 0
  let t : ZMod (2 ^ (k + 1) * h) := ek1.symm (t1, 0)
  let f : ZMod (2 ^ (k + 1) * h) → ZMod (2 ^ (k + 1) * h) := fun x => (u : ZMod _) * x + t
  have hu1_2pow : ∀ j : ℕ, 1 ≤ j → u1 * (2 : ZMod (2 ^ (k + 1))) ^ j = (2 : ZMod (2 ^ (k + 1))) ^ j := by
    intro j hj
    dsimp [u1]
    split_ifs
    · rw [add_mul, one_mul, ← pow_add, hpow_big0 (k + j) (by omega), add_zero]
    · rw [one_mul]
  have hf_y : ∀ i : Fin (s + k), i ≠ d → f (y i) = (2 : ZMod (2 ^ (k + 1) * h)) ^ i.val := by
    intro i hid
    apply ek1.injective
    have hlhs : ek1 (f (y i)) = (u1 * (ek1 (y i)).1 + t1, (ek1 (y i)).2) := by
      dsimp [f, u, u_elem, t]
      simp only [map_add, map_mul, RingEquiv.apply_symm_apply]
      apply Prod.ext <;> simp
    rw [hlhs]
    apply Prod.ext
    · simp only [map_pow, map_ofNat, prod_fst_pow, Prod.fst_ofNat]
      rw [hy_fst i]
      by_cases hi0 : i.val = 0
      · have hi_eq0 : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi0, pow_zero, hi_eq0]
        change u1 * (1 + if b0 then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) + t1 = 1
        dsimp [u1, t1]
        cases b0 <;> cases b1
        · simp
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, bne_iff_ne, ne_eq, not_false_eq_true,
            mul_one]
          rw [add_assoc, h2k_add, add_zero]
        · simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, Bool.true_eq_false,
            not_false_eq_true, add_zero]
          have : (1 + (2 : ZMod (2 ^ (k + 1))) ^ k) * (1 + (2 : ZMod (2 ^ (k + 1))) ^ k) =
              1 + ((2 : ZMod (2 ^ (k + 1))) ^ k + (2 : ZMod (2 ^ (k + 1))) ^ k) +
              (2 : ZMod (2 ^ (k + 1))) ^ (k + k) := by rw [pow_add]; ring
          rw [this, h2k_add, add_zero, hpow_big0 (k + k) (by omega), add_zero]
        · simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, one_mul]
          rw [add_assoc, h2k_add, add_zero]
      · have hbi : b i = b1 := hbits_eq i (by omega) hid
        rw [hbi, mul_add, hu1_2pow i.val (by omega)]
        dsimp [t1]
        cases b1
        · simp
        · simp only [↓reduceIte, hu1_2pow k hk]
          rw [add_assoc, h2k_add, add_zero]
    · rw [hy_snd i]
      simp only [map_pow, map_ofNat, prod_snd_pow, Prod.snd_ofNat]
  -- Also check `f d₀` and `f d₁`: one is `2^k` and the other is `2^(k + s)`!
  have hf_d_pair : ({f d₀, f d₁} : Finset (ZMod (2 ^ (k + 1) * h))) =
      {(2 : ZMod (2 ^ (k + 1) * h)) ^ k, (2 : ZMod (2 ^ (k + 1) * h)) ^ (k + s)} := by
    have hyd : y d = d₀ := by simp [y]
    have hd1_eq : d₁ = d₀ + ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h)) := eq_add_of_sub_eq' hdup
    have hfd0 : ek1 (f d₀) =
        ((2 : ZMod (2 ^ (k + 1))) ^ k + (if b d then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) + t1,
          (2 : ZMod h) ^ k) := by
      dsimp [f, u, u_elem, t]
      simp only [map_add, map_mul, RingEquiv.apply_symm_apply]
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_mul, ← hyd, hy_fst d, hd_eq_k]
        rw [mul_add, hu1_2pow k hk]
        cases b d
        · simp
        · simp only [↓reduceIte, hu1_2pow k hk]
      · simp only [Prod.snd_add, Prod.snd_mul, one_mul, add_zero, ← hyd, hy_snd d, hd_eq_k]
    have hfd1 : ek1 (f d₁) =
        ((2 : ZMod (2 ^ (k + 1))) ^ k + (if b d then (2 : ZMod (2 ^ (k + 1))) ^ k else 0) + t1 +
          (2 : ZMod (2 ^ (k + 1))) ^ k,
          (2 : ZMod h) ^ k) := by
      have hfd1' : f d₁ = f d₀ + (u : ZMod _) * ((2 ^ k * h : ℕ) : ZMod (2 ^ (k + 1) * h)) := by
        dsimp [f]; rw [hd1_eq]; ring
      rw [hfd1', map_add, hfd0, map_mul]
      dsimp [u, u_elem]
      rw [RingEquiv.apply_symm_apply, htau_crt]
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_mul, hu1_2pow k hk]
      · simp
    have h2k_crt : ek1 ((2 : ZMod (2 ^ (k + 1) * h)) ^ k) =
        ((2 : ZMod (2 ^ (k + 1))) ^ k, (2 : ZMod h) ^ k) := by
      simp only [map_pow, map_ofNat]
      apply Prod.ext
      · rw [prod_fst_pow]; rfl
      · rw [prod_snd_pow]; rfl
    have h2ks_crt : ek1 ((2 : ZMod (2 ^ (k + 1) * h)) ^ (k + s)) =
        (0, (2 : ZMod h) ^ k) := by
      simp only [map_pow, map_ofNat]
      apply Prod.ext
      · simp only [prod_fst_pow, Prod.fst_ofNat]; exact hpow_big0 (k + s) (by omega)
      · simp only [prod_snd_pow, Prod.snd_ofNat]; exact hpow_add_s k
    dsimp [t1] at hfd0 hfd1
    cases hb_d : b d <;> cases hb_1 : b1
    · rw [hb_d, hb_1] at hfd0 hfd1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfd0 hfd1
      rw [h2k_add] at hfd1
      rw [ek1.injective (hfd0.trans h2k_crt.symm), ek1.injective (hfd1.trans h2ks_crt.symm)]
    · rw [hb_d, hb_1] at hfd0 hfd1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfd0 hfd1
      rw [h2k_add] at hfd0 hfd1
      rw [zero_add] at hfd1
      rw [ek1.injective (hfd0.trans h2ks_crt.symm), ek1.injective (hfd1.trans h2k_crt.symm),
        Finset.pair_comm]
    · rw [hb_d, hb_1] at hfd0 hfd1
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hfd0 hfd1
      rw [h2k_add] at hfd0 hfd1
      rw [zero_add] at hfd1
      rw [ek1.injective (hfd0.trans h2ks_crt.symm), ek1.injective (hfd1.trans h2k_crt.symm),
        Finset.pair_comm]
    · rw [hb_d, hb_1] at hfd0 hfd1
      simp only [↓reduceIte] at hfd0 hfd1
      rw [h2k_add, zero_add] at hfd0 hfd1
      rw [h2k_add] at hfd1
      rw [ek1.injective (hfd0.trans h2k_crt.symm), ek1.injective (hfd1.trans h2ks_crt.symm)]
  -- Conclude `L.image f = canonicalBinarySet s (k + 1)`!
  refine ⟨u, t, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hz
    rw [← hL_decomp] at hxL
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxL
    rcases hxL with hx1 | ⟨i, rfl⟩
    · rw [hx1]
      change f d₁ ∈ canonicalBinarySet s (k + 1)
      have hmem : f d₁ ∈ ({f d₀, f d₁} : Finset _) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [hf_d_pair] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · rw [h1]; exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, mem_univ _, rfl⟩
      · rw [h2]; exact Finset.mem_image.mpr ⟨⟨k + s, by omega⟩, mem_univ _, rfl⟩
    · by_cases hid : i = d
      · rw [hid]
        have hyd : y d = d₀ := by simp [y]
        rw [hyd]
        change f d₀ ∈ canonicalBinarySet s (k + 1)
        have hmem : f d₀ ∈ ({f d₀, f d₁} : Finset _) := Finset.mem_insert_self _ _
        rw [hf_d_pair] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · rw [h1]; exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, mem_univ _, rfl⟩
        · rw [h2]; exact Finset.mem_image.mpr ⟨⟨k + s, by omega⟩, mem_univ _, rfl⟩
      · change f (y i) ∈ canonicalBinarySet s (k + 1)
        rw [hf_y i hid]
        exact Finset.mem_image.mpr ⟨⟨i.val, by omega⟩, mem_univ _, rfl⟩
  · intro hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    by_cases hjk : j.val = k
    · rw [hjk]
      have hmem : (2 : ZMod (2 ^ (k + 1) * h)) ^ k ∈ ({f d₀, f d₁} : Finset _) := by
        rw [hf_d_pair]; exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact Finset.mem_image.mpr ⟨d₀, hd₀L, h1.symm⟩
      · exact Finset.mem_image.mpr ⟨d₁, hd₁L, h2.symm⟩
    · by_cases hjks : j.val = k + s
      · rw [hjks]
        have hmem : (2 : ZMod (2 ^ (k + 1) * h)) ^ (k + s) ∈ ({f d₀, f d₁} : Finset _) := by
          rw [hf_d_pair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact Finset.mem_image.mpr ⟨d₀, hd₀L, h1.symm⟩
        · exact Finset.mem_image.mpr ⟨d₁, hd₁L, h2.symm⟩
      · have hjlt : j.val < s + k := by omega
        let i : Fin (s + k) := ⟨j.val, hjlt⟩
        have hid : i ≠ d := by intro h'; have := congrArg Fin.val h'; dsimp [i] at this; omega
        exact Finset.mem_image.mpr ⟨y i, hyL i, hf_y i hid⟩

/-! ### Section 3: Step-0→1 Affine Equivalence and All-Depth Over-Folding Theorem -/

/-- Step `0 → 1` affine rigidity: every valid one-step lift of `canonicalBinarySet s 0` (`s ≥ 3`)
is affinely equivalent to `canonicalBinarySet s 1`. -/
theorem mersenne_step0_to_step1_affine {s : ℕ} (hs : 3 ≤ s)
    {L : Finset (ZMod (2 ^ 1 * mersenneMod s))}
    (hL_card : #L = s + 1) (hL_val : IsValidMod L)
    (hL_img : L.image (stepProj s 0) = canonicalBinarySet s 0) :
    AffineEquivSet L (canonicalBinarySet s 1) := by
  classical
  let hs2 : 2 ≤ s := by omega
  let h := mersenneMod s
  let e2 := ZMod.chineseRemainder (coprime_two_pow_mersenne hs2 1)
  have hL_img' : L.image (proj2 h) =
      Finset.univ.image (fun i : Fin s => (2 : ZMod h) ^ i.val) := by
    have hcompat : ∀ x : ZMod (2 ^ 1 * h),
        (ZMod.ringEquivCongr (one_mul h)) (stepProj s 0 x) = proj2 h x := by
      intro x
      have : NeZero (2 ^ 1 * h) := ⟨by have := mersenneMod_pos' hs2; omega⟩
      rw [← ZMod.natCast_zmod_val x, stepProj_natCast, map_natCast, map_natCast]
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    have hz := Finset.ext_iff.mp hL_img ((ZMod.ringEquivCongr (one_mul h)).symm z)
    simp only [Finset.mem_image, canonicalBinarySet, Nat.add_zero, Finset.mem_univ, true_and] at hz
    constructor
    · rintro ⟨x, hxL, rfl⟩
      have h1 : stepProj s 0 x = (ZMod.ringEquivCongr (one_mul h)).symm (proj2 h x) := by
        apply (ZMod.ringEquivCongr (one_mul h)).injective
        rw [RingEquiv.apply_symm_apply, hcompat]
      obtain ⟨i, hi⟩ := hz.mp ⟨x, hxL, h1⟩
      refine ⟨i, ?_⟩
      have hi' := congrArg (ZMod.ringEquivCongr (one_mul h)) hi
      rw [RingEquiv.apply_symm_apply, map_pow, map_ofNat] at hi'
      exact hi'
    · rintro ⟨i, rfl⟩
      have h1 : (2 : ZMod (2 ^ 0 * h)) ^ i.val =
          (ZMod.ringEquivCongr (one_mul h)).symm ((2 : ZMod h) ^ i.val) := by
        apply (ZMod.ringEquivCongr (one_mul h)).injective
        rw [RingEquiv.apply_symm_apply, map_pow, map_ofNat]
      obtain ⟨x, hxL, hx⟩ := hz.mpr ⟨i, h1⟩
      refine ⟨x, hxL, ?_⟩
      have hx' := congrArg (ZMod.ringEquivCongr (one_mul h)) hx
      rw [RingEquiv.apply_symm_apply] at hx'
      exact (hcompat x).symm.trans hx'
  have hL_card' : #L = s + 1 := hL_card
  obtain ⟨r, b, hb⟩ := mersenne_one_step_lift_rigid hs (L := L) hL_card' hL_val hL_img'
  -- Shift by `(b, 0)` and multiply by `(1, 2^(s - r))` in CRT `ZMod 2 × ZMod h`!
  have h2m : (2 : ZMod h) ^ s = 1 := by
    have h0 := ZMod.natCast_self h
    simp only [h, mersenneMod, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one, sub_eq_zero] at h0
    exact h0
  let u_elem : ZMod (2 ^ 1 * h) := e2.symm (1, (2 : ZMod h) ^ (s - r.val))
  let u_inv : ZMod (2 ^ 1 * h) := e2.symm (1, (2 : ZMod h) ^ r.val)
  have hu_mul : u_elem * u_inv = 1 := by
    apply e2.injective
    simp only [u_elem, u_inv, map_mul, map_one, RingEquiv.apply_symm_apply]
    apply Prod.ext
    · simp
    · simp only [Prod.snd_mul, Prod.snd_one, ← pow_add, show s - r.val + r.val = s by omega, h2m]
  let u : (ZMod (2 ^ 1 * h))ˣ := ⟨u_elem, u_inv, hu_mul, mul_comm u_elem u_inv ▸ hu_mul⟩
  let t : ZMod (2 ^ 1 * h) := e2.symm (b, 0)
  let f : ZMod (2 ^ 1 * h) → ZMod (2 ^ 1 * h) := fun x => (u : ZMod _) * x + t
  have hf_inj : Function.Injective f := fun x y hxy =>
    u.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  have he2_snd : ∀ x : ZMod (2 ^ 1 * h), (e2 x).2 = proj2 h x := by
    intro x
    have : NeZero (2 ^ 1 * h) := ⟨by have := mersenneMod_pos' hs2; omega⟩
    rw [← ZMod.natCast_zmod_val x]
    simp only [map_natCast, Prod.snd_natCast]
  have hf_sub : L.image f ⊆ canonicalBinarySet s 1 := by
    intro z hz
    obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hz
    have hx_mem : proj2 h x ∈ Finset.univ.image (fun i : Fin s => (2 : ZMod h) ^ i.val) := by
      rw [← hL_img']; exact Finset.mem_image_of_mem _ hxL
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx_mem
    have hfx_crt : e2 (f x) = ((e2 x).1 + b, (2 : ZMod h) ^ (s - r.val + i.val)) := by
      dsimp [f, u, u_elem, t]
      simp only [map_add, map_mul, RingEquiv.apply_symm_apply]
      apply Prod.ext
      · simp
      · simp only [Prod.snd_add, Prod.snd_mul, add_zero, he2_snd, ← hi, ← pow_add]
    by_cases hir : i = r
    · subst hir
      have hexp : s - i.val + i.val = s := by omega
      rw [hexp, h2m] at hfx_crt
      have h0or1 : (e2 x).1 + b = 0 ∨ (e2 x).1 + b = 1 := by
        have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact this _
      rcases h0or1 with h0 | h1
      · rw [h0] at hfx_crt
        have heq : f x = (2 : ZMod (2 ^ 1 * h)) ^ s := by
          apply e2.injective; rw [hfx_crt]
          simp only [e2, map_pow, map_ofNat]
          apply Prod.ext
          · simp only [prod_fst_pow, Prod.fst_ofNat]
            rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : s ≠ 0)]
          · simp only [prod_snd_pow, Prod.snd_ofNat, h2m]
        rw [heq]
        exact Finset.mem_image.mpr ⟨⟨s, by omega⟩, mem_univ _, rfl⟩
      · rw [h1] at hfx_crt
        have heq : f x = (2 : ZMod (2 ^ 1 * h)) ^ 0 := by
          apply e2.injective; rw [hfx_crt]; simp
        rw [heq]
        exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
    · have hne : proj2 h x ≠ (2 : ZMod h) ^ r.val := by
        rw [← hi]
        intro hEq
        have hpow_inj0 := canonical_pow_injective hs2 (Nat.zero_le s)
        have hEq' : (2 : ZMod (2 ^ 0 * h)) ^ i.val = (2 : ZMod (2 ^ 0 * h)) ^ r.val := by
          apply (ZMod.ringEquivCongr (one_mul h)).injective
          simp only [map_pow, map_ofNat]; exact hEq
        exact hir (Fin.ext (congrArg Fin.val (@hpow_inj0 ⟨i.val, by omega⟩ ⟨r.val, by omega⟩ hEq')))
      have hbx : (e2 x).1 = b := hb x hxL hne
      have hbb0 : b + b = 0 := by
        have : ∀ z : ZMod 2, z + z = 0 := by decide
        exact this b
      rw [hbx, hbb0] at hfx_crt
      -- Let `j = (s - r.val + i.val) % s`; since `i ≠ r`, `1 ≤ j < s`!
      let j : ℕ := (s - r.val + i.val) % s
      have hj_pos : 1 ≤ j := by
        dsimp [j]
        by_contra hj0
        have h0 : (s - r.val + i.val) % s = 0 := by omega
        by_cases hri : i.val < r.val
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · have : s - r.val + i.val = (i.val - r.val) + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
          exact hir (Fin.ext (by omega))
      have hj_lt : j < s := Nat.mod_lt _ (by omega)
      have heq : f x = (2 : ZMod (2 ^ 1 * h)) ^ j := by
        apply e2.injective; rw [hfx_crt]
        simp only [e2, map_pow, map_ofNat]
        apply Prod.ext
        · simp only [prod_fst_pow, Prod.fst_ofNat]
          rw [show (2 : ZMod 2) = 0 by decide, zero_pow (by omega : j ≠ 0)]
        · simp only [prod_snd_pow, Prod.snd_ofNat]
          conv_lhs => rw [← Nat.mod_add_div (s - r.val + i.val) s, pow_add, pow_mul, h2m, one_pow, mul_one]
      rw [heq]
      exact Finset.mem_image.mpr ⟨⟨j, by omega⟩, mem_univ _, rfl⟩
  refine ⟨u, t, Finset.eq_of_subset_of_card_le hf_sub ?_⟩
  rw [Finset.card_image_of_injective L hf_inj, hL_card, card_canonicalBinarySet hs2 (by omega)]

/-- Bridge: `canonicalBinarySet s k` is not valid when `1 ≤ k` and `s + k < 2^k`. -/
private lemma canonicalBinarySet_not_valid_of_lt_two_pow {s k : ℕ}
    (hs : 2 ≤ s) (hk : 1 ≤ k) (hks : k ≤ s) (hlt : s + k < 2 ^ k) :
    ¬ IsValidMod (canonicalBinarySet s k) := by
  intro hval
  have hcard : #(canonicalBinarySet s k) = s + k := card_canonicalBinarySet hs hks
  have heq_mod : 2 ^ k * mersenneMod s = 2 ^ (s + k) - 2 ^ k := by
    dsimp [mersenneMod]
    rw [Nat.mul_sub, Nat.mul_one, ← pow_add, add_comm]
  let e : ZMod (2 ^ k * mersenneMod s) ≃+* ZMod (2 ^ (s + k) - 2 ^ k) :=
    ZMod.ringEquivCongr heq_mod
  -- Convert `IsValidMod (canonicalBinarySet s k)` to `ValidTuple` on `fun i => 2^i` in `ZMod (2^(s+k) - 2^k)`.
  have hvt : ValidTuple (fun i : Fin (s + k) => (2 : ZMod (2 ^ (s + k) - 2 ^ k)) ^ i.val) := by
    intro m hm_cnt hm_sum
    have hpow_inj := canonical_pow_injective hs hks
    let mf : ZMod (2 ^ k * mersenneMod s) → ℕ := fun x =>
      if hx : ∃ i : Fin (s + k), (2 : ZMod (2 ^ k * mersenneMod s)) ^ i.val = x then
        m (Classical.choose hx)
      else 0
    have hmf_at : ∀ i : Fin (s + k), mf ((2 : ZMod (2 ^ k * mersenneMod s)) ^ i.val) = m i := by
      intro i
      have hex : ∃ j : Fin (s + k), (2 : ZMod (2 ^ k * mersenneMod s)) ^ j.val =
          (2 : ZMod (2 ^ k * mersenneMod s)) ^ i.val := ⟨i, rfl⟩
      dsimp [mf]; rw [dite_eq_left hex]; congr 1; exact hpow_inj (Classical.choose_spec hex)
    have hmf_sum : ∑ x ∈ canonicalBinarySet s k, mf x = #(canonicalBinarySet s k) := by
      rw [hcard, canonicalBinarySet, Finset.sum_image (fun _ _ _ _ h' => hpow_inj h')]
      simpa [hmf_at] using hm_cnt
    have hmf_val : ∑ x ∈ canonicalBinarySet s k, (mf x : ZMod (2 ^ k * mersenneMod s)) * x =
        ∑ x ∈ canonicalBinarySet s k, x := by
      rw [canonicalBinarySet, Finset.sum_image (fun _ _ _ _ h' => hpow_inj h'),
        Finset.sum_image (fun _ _ _ _ h' => hpow_inj h')]
      apply e.injective
      simp only [map_sum, map_mul, map_natCast, map_pow, map_ofNat]
      simpa [hmf_at, nsmul_eq_mul] using hm_sum
    intro i
    have hi := hval mf hmf_sum hmf_val ((2 : ZMod (2 ^ k * mersenneMod s)) ^ i.val)
      (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)
    rwa [hmf_at i] at hi
  exact canonical_binary_not_valid_of_lt_two_pow hk (by omega) hlt hvt

/-- **All-Depth Iterated Rigidity & Depth Bound for the Mersenne Family**:
For every `s ≥ 3` and every `k ≥ 0`, any `k`-step iterated valid lift `L` of the Mersenne
construction `{2^0, ..., 2^(s - 1)} ⊆ ZMod (2^s - 1)` is affinely equivalent to
`canonicalBinarySet s k` and satisfies `2^k ≤ s + k` (i.e. `k ≤ ⌊log₂ (s + k)⌋`). -/
theorem iterated_valid_lift_affine_canonical {s : ℕ} (hs : 3 ≤ s) :
    ∀ {k : ℕ} {L : Finset (ZMod (2 ^ k * mersenneMod s))},
      IteratedValidLift s k L →
      AffineEquivSet L (canonicalBinarySet s k) ∧ 2 ^ k ≤ s + k := by
  intro k
  induction k with
  | zero =>
    intro L hL
    cases hL with
    | base haff => exact ⟨haff, by omega⟩
  | succ k ih =>
    intro L hL
    cases hL with
    | step hA hL_card hL_val hL_img =>
      obtain ⟨hA_aff, hA_bound⟩ := ih hA
      obtain ⟨L', hLL', hL'_card, hL'_val, hL'_img⟩ :=
        lift_affine_equiv (by omega : 2 ≤ s) k hA_aff hL_card hL_val hL_img
      have hks : k ≤ s := by
        rcases k with _ | k'
        · omega
        · have := two_mul_le_two_pow (k' + 1) (by omega); omega
      rw [card_canonicalBinarySet (by omega : 2 ≤ s) hks] at hL'_card
      have hL'_aff : AffineEquivSet L' (canonicalBinarySet s (k + 1)) := by
        rcases k with _ | k'
        · exact mersenne_step0_to_step1_affine hs hL'_card hL'_val hL'_img
        · exact canonical_binary_step_rigid (by omega : 2 ≤ s) (by omega) hks hL'_card hL'_val hL'_img
      have hL_aff : AffineEquivSet L (canonicalBinarySet s (k + 1)) :=
        affineEquivSet_trans hLL' hL'_aff
      have hbound : 2 ^ (k + 1) ≤ s + (k + 1) := by
        by_contra hlt
        push Not at hlt
        have hk1_le_s : k + 1 ≤ s := by
          rcases k with _ | k'
          · omega
          · have h2k := two_mul_le_two_pow (k' + 1) (by omega)
            -- `k' + 1 ≤ s` and if `k' + 1 = s` then `2^(k'+1) ≤ 2*s` forces `s = 2`, contradicting `s ≥ 3`!
            have hstrict : 2 * (k' + 1) < 2 ^ (k' + 1) ∨ k' + 1 ≤ 2 := by
              by_cases h2 : k' + 1 ≤ 2
              · right; exact h2
              · left
                have hpow_gt : ∀ m : ℕ, 2 * (m + 3) < 2 ^ (m + 3) := by
                  intro m
                  induction m with
                  | zero => decide
                  | succ m ihm =>
                    rw [show m + 1 + 3 = (m + 3) + 1 by omega, pow_succ]; omega
                have hgt := hpow_gt (k' + 1 - 3)
                rw [show k' + 1 - 3 + 3 = k' + 1 by omega] at hgt
                exact hgt
            omega
        rcases hL_aff with ⟨u, t, hcan⟩
        have hcan_val : IsValidMod (canonicalBinarySet s (k + 1)) := by
          rw [← hcan]; exact isValidMod_affine hL_val u t
        exact canonicalBinarySet_not_valid_of_lt_two_pow (by omega : 2 ≤ s) (by omega) hk1_le_s hlt hcan_val
      exact ⟨hL_aff, hbound⟩

/-- **HEADLINE THEOREM (Mersenne Over-Folding Impossibility)**:
For every `s ≥ 3` and every `k ≥ 1` with `s + k < 2^k` (i.e. `k > ⌊log₂ n⌋`), the Mersenne
construction `{2^0, ..., 2^(s - 1)} ⊆ ZMod (2^s - 1)` admits NO `k`-step iterated valid lift. -/
theorem mersenne_no_overfold {s k : ℕ} (hs : 3 ≤ s) (hlt : s + k < 2 ^ k) :
    ¬ ∃ L : Finset (ZMod (2 ^ k * mersenneMod s)), IteratedValidLift s k L := by
  rintro ⟨L, hL⟩
  have hbound := (iterated_valid_lift_affine_canonical hs hL).2
  omega

end MinModulusGap.MersenneLift
