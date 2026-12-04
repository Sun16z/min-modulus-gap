import MinModulusGapReduction
import MinModulusGapMersenneLift

/-!
# Conjecture 1 from the A-type conjecture and rigidity of extremal A-type sets

* `fold_proj`: folding along a half-turn pair is literally reduction mod `N / 2`. A valid
  `(n + 1)`-subset of `ZMod (2K)` with a half-turn pair maps onto a valid `n`-subset of `ZMod K`
  under the canonical projection. (`cyclic_fold` only gave an abstract isomorphic copy.)
* `chain`: under the weak A-type conjecture, every valid `(s + k)`-subset of `ZMod (2^k (2^s − 1))`
  is a `k`-step iterated lift of its Mersenne endpoint in the sense of `IteratedValidLift`, or a
  half-turn-free set at `k = 1`; the latter cannot lift further by `even_construction_affine_no_lift`.
* `conjecture_of_typeA_and_rigidity`: the weak A-type conjecture plus two rigidity statements
  (valid `s`-sets mod `2^s − 1` are affinely binary for `s ≥ 5`, and half-turn-free valid
  `(m + 1)`-sets mod `2 (2^m − 1)` are affinely the even construction for `m ≥ 5`) imply
  Conjecture 1 for every `n`.

The rigidity statements are supported by exhaustive search: for `s = 5, 6, 7, 8` there is exactly
one affine class of half-turn-free valid `s`-set mod `2^s − 1`; mod `2^s − 2` there is exactly one
class for `s = 4, 6, 8` and none for `s = 5, 7`.
-/

open Finset

namespace MinModulusGap.Rigidity

open MinModulusGap.AH MinModulusGap.Fold MinModulusGap.FoldObs MinModulusGap.MersenneLift

section Kernel

variable {N K : ℕ}

/-- In `ZMod (2K)`, an element whose value is divisible by `K` is `0` or `K`. -/
lemma eq_zero_or_eq_half_of_dvd (hNK : N = 2 * K) (hK : 0 < K) (z : ZMod N)
    (hd : K ∣ z.val) : z = 0 ∨ z = (K : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  have hlt : z.val < N := ZMod.val_lt z
  obtain ⟨c, hc⟩ := hd
  have hc2 : c < 2 := by
    by_contra h
    push Not at h
    have : K * 2 ≤ K * c := Nat.mul_le_mul_left K h
    omega
  have hz : z = ((z.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val z).symm
  interval_cases c
  · left; rw [hz, hc]; simp
  · right; rw [hz, hc, mul_one]

/-- The projection `ZMod (2K) → ZMod K` kills exactly `0` and `K`. -/
lemma proj_eq_zero_iff (hNK : N = 2 * K) (hK : 0 < K) (hdvd : K ∣ N) (z : ZMod N) :
    ZMod.castHom hdvd (ZMod K) z = 0 ↔ z = 0 ∨ z = (K : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero K := ⟨by omega⟩
  constructor
  · intro h
    apply eq_zero_or_eq_half_of_dvd hNK hK
    rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h
    exact (ZMod.natCast_eq_zero_iff _ _).mp h
  · rintro (rfl | rfl)
    · simp
    · simp

lemma half_add_half (hNK : N = 2 * K) : (K : ZMod N) + (K : ZMod N) = 0 := by
  rw [← Nat.cast_add, show K + K = N by omega, ZMod.natCast_self]

/-- An order-two difference in `ZMod (2K)` is `K`. -/
lemma eq_half_of_two_smul (hNK : N = 2 * K) (hK : 0 < K) (z : ZMod N) (hz0 : z ≠ 0)
    (h2 : 2 • z = 0) : z = (K : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  have h2' : ((2 * z.val : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← h2]; simp [two_mul]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h2'
  have hd2 : 2 * K ∣ 2 * z.val := hNK ▸ hd
  rcases eq_zero_or_eq_half_of_dvd hNK hK z (Nat.dvd_of_mul_dvd_mul_left (by norm_num) hd2)
    with h | h
  · exact absurd h hz0
  · exact h

end Kernel

/-- A valid set has no "swap" `p + q = r + t` among four distinct elements. -/
lemma not_swap {N : ℕ} {A : Finset (ZMod N)} (hval : IsValidMod A) {p q r t : ZMod N}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (ht : t ∈ A)
    (hpq : p ≠ q) (hpr : p ≠ r) (hpt : p ≠ t) (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t)
    (hsum : p + q = r + t) : False := by
  classical
  let d : ZMod N → ZMod N → ℕ := fun c x => if x = c then 1 else 0
  let m : ZMod N → ℕ := fun x =>
    if x = p ∨ x = q then 2 else if x = r ∨ x = t then 0 else 1
  have hpt' : ∀ x, m x + d r x + d t x = 1 + d p x + d q x := by
    intro x
    by_cases h1 : x = p
    · subst h1; simp [m, d, hpr, hpt, hpq]
    by_cases h2 : x = q
    · subst h2; simp [m, d, hqr, hqt, h1]
    by_cases h3 : x = r
    · subst h3; simp [m, d, hrt, h1, h2]
    by_cases h4 : x = t
    · subst h4; simp [m, d, h1, h2, h3]
    simp [m, d, h1, h2, h3, h4]
  have hdsum : ∀ c ∈ A, ∑ x ∈ A, d c x = 1 := fun c hc => by simp [d, hc]
  have hdval : ∀ c ∈ A, ∑ x ∈ A, ((d c x : ℕ) : ZMod N) * x = c := fun c hc => by
    simp [d, hc]
  have hcount : ∑ x ∈ A, m x = #A := by
    have h := Finset.sum_congr rfl (fun x (_ : x ∈ A) => hpt' x)
    simp only [Finset.sum_add_distrib, hdsum r hr, hdsum t ht, hdsum p hp, hdsum q hq,
      Finset.sum_const, smul_eq_mul, mul_one] at h
    omega
  have hweight : ∑ x ∈ A, (m x : ZMod N) * x = ∑ x ∈ A, x := by
    have h : ∀ x ∈ A, (m x : ZMod N) * x + (d r x : ZMod N) * x + (d t x : ZMod N) * x =
        x + (d p x : ZMod N) * x + (d q x : ZMod N) * x := by
      intro x _
      have := congrArg (fun k : ℕ => (k : ZMod N) * x) (hpt' x)
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at this
      exact this
    have h2 := Finset.sum_congr rfl h
    simp only [Finset.sum_add_distrib, hdval r hr, hdval t ht, hdval p hp, hdval q hq] at h2
    calc ∑ x ∈ A, (m x : ZMod N) * x
        = (∑ x ∈ A, (m x : ZMod N) * x + r + t) - (r + t) := by abel
      _ = (∑ x ∈ A, x + p + q) - (r + t) := by rw [h2]
      _ = ∑ x ∈ A, x := by rw [add_assoc, hsum]; abel
  have := hval m hcount hweight p hp
  simp [m] at this

/-- **Fold as projection.** If a valid `(n + 1)`-subset of `ZMod (2K)` has a half-turn pair,
its reduction mod `K` is a valid `n`-subset of `ZMod K`. -/
theorem fold_proj {N K n : ℕ} (hNK : N = 2 * K) (hK : 0 < K) (hdvd : K ∣ N)
    {A : Finset (ZMod N)} (hA : #A = n + 1) (hval : IsValidMod A) {a b : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (h2 : 2 • (a - b) = 0) :
    #(A.image (ZMod.castHom hdvd (ZMod K))) = n ∧
      IsValidMod (A.image (ZMod.castHom hdvd (ZMod K))) := by
  classical
  have : NeZero N := ⟨by omega⟩
  set π := ZMod.castHom hdvd (ZMod K) with hπ
  set κ : ZMod N := (K : ZMod N) with hκ
  have hκκ : κ + κ = 0 := half_add_half hNK
  have hneg : -κ = κ := neg_eq_of_add_eq_zero_right hκκ
  have hπκ : π κ = 0 := (proj_eq_zero_iff hNK hK hdvd κ).mpr (Or.inr rfl)
  have hba : b = a + κ := by
    have h := eq_half_of_two_smul hNK hK (a - b) (sub_ne_zero.mpr hab) h2
    calc b = a - (a - b) := by abel
      _ = a - κ := by rw [h]
      _ = a + κ := by rw [sub_eq_add_neg, hneg]
  have hπab : π b = π a := by rw [hba, map_add, hπκ, add_zero]
  have hproj : ∀ x y : ZMod N, π x = π y → x = y ∨ y = x + κ := by
    intro x y hxy
    have h0 : π (y - x) = 0 := by rw [map_sub, hxy, sub_self]
    rcases (proj_eq_zero_iff hNK hK hdvd _).mp h0 with h | h
    · left; exact (sub_eq_zero.mp h).symm
    · right; rw [hκ, ← h]; abel
  set A' := A.erase b with hA'
  have haA' : a ∈ A' := mem_erase.mpr ⟨hab, ha⟩
  have himg : A.image π = A'.image π := by
    ext y; simp only [mem_image]; constructor
    · rintro ⟨x, hx, rfl⟩
      by_cases hxb : x = b
      · exact ⟨a, haA', by rw [hxb, hπab]⟩
      · exact ⟨x, mem_erase.mpr ⟨hxb, hx⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, mem_of_mem_erase hx, rfl⟩
  have hinj : Set.InjOn π A' := by
    intro x hx y hy hxy
    by_contra hne
    rcases hproj x y hxy with h | h
    · exact hne h
    have hx' := mem_erase.mp hx
    have hy' := mem_erase.mp hy
    have hxa : x ≠ a := by rintro rfl; exact hy'.1 (by rw [h, hba])
    have hya : y ≠ a := by
      rintro rfl
      apply hx'.1; rw [hba]
      calc x = x + κ + κ := by rw [add_assoc, hκκ, add_zero]
        _ = y + κ := by rw [← h]
    -- `a + y = b + x`: two disjoint half-turn pairs contradict validity
    exact not_swap hval ha hy'.2 hb hx'.2 (Ne.symm hya) hab (Ne.symm hxa) (by
      intro hyb; exact hy'.1 hyb) (Ne.symm hne) (fun hbx => hx'.1 hbx.symm)
      (by rw [hba, h]; abel)
  have hA'card : #A' = n := by rw [hA', card_erase_of_mem hb, hA]; rfl
  refine ⟨by rw [himg, card_image_of_injOn hinj, hA'card], ?_⟩
  rw [himg]
  intro m hmsum hmval y hy
  obtain ⟨z0, hz0, rfl⟩ := mem_image.mp hy
  have hz0b : z0 ≠ b := (mem_erase.mp hz0).1
  have hS1 : ∑ x ∈ A', m (π x) = #A' := by
    rw [← Finset.sum_image (f := m) (fun x hx y hy h => hinj hx hy h), hmsum,
      card_image_of_injOn hinj]
  have hS2 : π (∑ x ∈ A', (m (π x) : ZMod N) * x) = π (∑ x ∈ A', x) := by
    rw [map_sum, map_sum]
    simp only [map_mul, map_natCast]
    rw [← Finset.sum_image (f := fun y => (m y : ZMod K) * y)
      (fun x hx y hy h => hinj hx hy h), hmval]
    exact Finset.sum_image (f := fun y => y) (fun x hx y hy h => hinj hx hy h)
  set T := ∑ x ∈ A', (m (π x) : ZMod N) * x with hT
  have hsumA : ∑ x ∈ A, x = b + ∑ x ∈ A', x := by
    have h := Finset.add_sum_erase A (fun x : ZMod N => x) hb
    exact h.symm
  let w : ZMod N → ℕ := fun x => if x = b then 0 else m (π x)
  have hw1 : ∑ x ∈ A, w x = ∑ x ∈ A', m (π x) := by
    rw [← Finset.add_sum_erase A w hb]
    simp only [w, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
  have hw2 : ∑ x ∈ A, (w x : ZMod N) * x = T := by
    rw [← Finset.add_sum_erase A (fun x => (w x : ZMod N) * x) hb]
    simp only [w, ↓reduceIte, Nat.cast_zero, zero_mul, zero_add]
    exact Finset.sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
  have hAcard : #A = #A' + 1 := by rw [hA'card, hA]
  rcases hproj _ _ hS2.symm with hT0 | hT1
  · -- `T = Σ A'`: put the missing unit on `b`
    let m1 : ZMod N → ℕ := fun x => w x + if x = b then 1 else 0
    have h1 : ∑ x ∈ A, m1 x = #A := by
      simp only [m1, Finset.sum_add_distrib, hw1, hS1, Finset.sum_ite_eq', hb, ite_true]
      omega
    have h2' : ∑ x ∈ A, (m1 x : ZMod N) * x = ∑ x ∈ A, x := by
      simp only [m1, Nat.cast_add, add_mul, Finset.sum_add_distrib, hw2]
      rw [hsumA, ← hT0]
      simp [hb, add_comm]
    have := hval m1 h1 h2' z0 (mem_of_mem_erase hz0)
    simpa [m1, w, hz0b] using this
  · -- `T = Σ A' + K`: putting the unit on `a` instead gives a non-trivial representation
    exfalso
    let m2 : ZMod N → ℕ := fun x => w x + if x = a then 1 else 0
    have h1 : ∑ x ∈ A, m2 x = #A := by
      simp only [m2, Finset.sum_add_distrib, hw1, hS1, Finset.sum_ite_eq', ha, ite_true]
      omega
    have h2' : ∑ x ∈ A, (m2 x : ZMod N) * x = ∑ x ∈ A, x := by
      simp only [m2, Nat.cast_add, add_mul, Finset.sum_add_distrib, hw2]
      rw [hsumA, hT1, hba]
      simp [ha]
      abel
    have := hval m2 h1 h2' b hb
    simp [m2, w, Ne.symm hab] at this


/-- Weak A-type hypothesis, as used throughout. -/
def WeakTypeA : Prop :=
  ∀ (s M : ℕ) (E : Finset (ZMod M)), 0 < M → #E = s → IsValidMod E → HalfTurnFree E →
    2 ^ s ≤ M + 2

/-- **Forced descent chain.** Under the weak A-type conjecture, the Mersenne rigidity at size `s`
and the even rigidity at size `s + 1`, every valid `(s + k)`-subset of `ZMod (2^k (2^s − 1))`
is a `k`-step iterated lift of the binary set, except possibly a half-turn-free set at `k = 1`. -/
theorem chain {s : ℕ} (hs : 3 ≤ s) (hA : WeakTypeA)
    (hR1 : ∀ A : Finset (ZMod (2 ^ 0 * mersenneMod s)), #A = s → IsValidMod A →
      AffineEquivSet A (canonicalBinarySet s 0))
    (hR2 : ∀ B : Finset (ZMod (2 * mersenneMod s)), #B = s + 1 → IsValidMod B →
      HalfTurnFree B → ∃ (u : (ZMod (2 * mersenneMod s))ˣ) (t : ZMod (2 * mersenneMod s)),
        (Finset.univ.image (evenCandidate s)).image (fun x => (u : ZMod _) * x + t) = B) :
    ∀ (k : ℕ) (A : Finset (ZMod (2 ^ k * mersenneMod s))), #A = s + k → IsValidMod A →
      IteratedValidLift s k A ∨ (k = 1 ∧ HalfTurnFree A) := by
  have hM : 0 < mersenneMod s := by
    have := Nat.one_lt_two_pow (n := s) (by omega)
    simp only [mersenneMod]; omega
  intro k
  induction k with
  | zero =>
    intro A hcard hval
    exact Or.inl (IteratedValidLift.base (hR1 A hcard hval))
  | succ k ih =>
    intro A hcard hval
    have hpos : 0 < 2 ^ (k + 1) * mersenneMod s := Nat.mul_pos (by positivity) hM
    by_cases hH : HalfTurnFree A
    · rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk; exact Or.inr ⟨rfl, hH⟩
      · exfalso
        have hb := hA _ _ A hpos hcard hval hH
        have hP : 4 ≤ 2 ^ (k + 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hQ : 1 ≤ 2 ^ s := Nat.one_le_two_pow
        have hsplit : 2 ^ (s + (k + 1)) = 2 ^ (k + 1) * 2 ^ s := by
          rw [pow_add, mul_comm]
        have hsub : 2 ^ (k + 1) * mersenneMod s = 2 ^ (k + 1) * 2 ^ s - 2 ^ (k + 1) := by
          simp only [mersenneMod]; rw [Nat.mul_sub_one]
        have hle : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ s := Nat.le_mul_of_pos_right _ (by omega)
        omega
    · simp only [HalfTurnFree, not_forall, not_not] at hH
      obtain ⟨a, ha, b, hb, hab, h2⟩ := hH
      have hNK : 2 ^ (k + 1) * mersenneMod s = 2 * (2 ^ k * mersenneMod s) := by ring
      have hK : 0 < 2 ^ k * mersenneMod s := Nat.mul_pos (by positivity) hM
      obtain ⟨hBc, hBv⟩ := fold_proj (n := s + k) hNK hK
        (show 2 ^ k * mersenneMod s ∣ 2 ^ (k + 1) * mersenneMod s from ⟨2, by ring⟩)
        hcard hval ha hb hab h2
      set B := A.image (stepProj s k) with hBdef
      have hBc' : #B = s + k := hBc
      have hBv' : IsValidMod B := hBv
      rcases ih B hBc' hBv' with hL | ⟨hk1, hHB⟩
      · exact Or.inl (IteratedValidLift.step hL (by rw [hBc', hcard]; ring) hval rfl)
      · exfalso
        subst hk1
        obtain ⟨u, t, hut⟩ := hR2 B hBc' hBv' hHB
        apply even_construction_affine_no_lift (m := s) hs u t
        refine ⟨A, ?_, hval, ?_⟩
        · rw [hut, hBc', hcard]
        · rw [hut]; rfl

lemma lt_two_pow_sub_five : ∀ n, 9 ≤ n → n < 2 ^ (n - 5) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [show n + 1 - 5 = (n - 5) + 1 by omega, pow_succ]
    omega

/-- **Conjecture 1 from the A-type conjecture and rigidity of the extremal A-type sets.**

Assume
* the weak A-type conjecture: a half-turn-free valid `s`-subset of `ZMod M` has `2^s ≤ M + 2`;
* Mersenne rigidity: for `s ≥ 5`, every valid `s`-subset of `ZMod (2^s − 1)` is an affine image
  of the binary set `{1, 2, 4, …, 2^(s−1)}`;
* even rigidity: for `m ≥ 5`, every half-turn-free valid `(m + 1)`-subset of
  `ZMod (2 (2^m − 1))` is an affine image of the even construction `evenCandidate m`.

Then Conjecture 1 holds for every `n`: `2^n ≤ N + 2^⌊log₂ n⌋`.

The proof reduces to the critical modulus (`conjecture_of_typeA_and_critical`). For `n ≤ 8` the
critical modulus is ruled out by the exact values `N_min(n)`. For `n ≥ 9` the forced descent
`chain` shows a critical set would be an iterated lift of the binary set (an even endpoint is
excluded by `even_construction_affine_no_lift`), which `mersenne_no_overfold` forbids. -/
theorem conjecture_of_typeA_and_rigidity (hA : WeakTypeA)
    (hR1 : ∀ s, 5 ≤ s → ∀ A : Finset (ZMod (2 ^ s - 1)), #A = s → IsValidMod A →
      ∃ (u : (ZMod (2 ^ s - 1))ˣ) (t : ZMod (2 ^ s - 1)),
        A.image (fun x => (u : ZMod (2 ^ s - 1)) * x + t) =
          Finset.univ.image (fun i : Fin s => (2 : ZMod (2 ^ s - 1)) ^ i.val))
    (hR2 : ∀ m, 5 ≤ m → ∀ B : Finset (ZMod (2 * (2 ^ m - 1))), #B = m + 1 → IsValidMod B →
      HalfTurnFree B → ∃ (u : (ZMod (2 * (2 ^ m - 1)))ˣ) (t : ZMod (2 * (2 ^ m - 1))),
        (Finset.univ.image (evenCandidate m)).image (fun x => (u : ZMod _) * x + t) = B) :
    ∀ (n N : ℕ) (A : Finset (ZMod N)), 0 < N → #A = n → IsValidMod A →
      2 ^ n ≤ N + 2 ^ Nat.log 2 n := by
  apply Reduction.conjecture_of_typeA_and_critical hA
  intro n N A hN hcard hval hcrit hlog
  rcases Nat.lt_or_ge n 9 with hn | hn
  · -- small `n`: the critical modulus lies below the proved minimum
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · interval_cases n
      · simp at hcrit
      · simp at hcrit; omega
    have hL1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hL2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hLle : Nat.log 2 n ≤ 3 := by
      by_contra h
      have : 2 ^ 4 ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 n = L := ⟨_, rfl⟩
    rw [hL] at hL1 hL2 hLle hcrit hlog
    have h7 : Nat.log 2 7 = 2 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
    interval_cases L <;> norm_num at hL1 hL2 hcrit <;> interval_cases n <;> norm_num at hcrit <;>
      first
      | omega
      | (have := cyclic_min_modulus_three N hN A hcard hval; omega)
      | (have := cyclic_min_modulus_four N hN A hcard hval; omega)
      | (have := cyclic_min_modulus_five N hN A hcard hval; omega)
      | (have := cyclic_min_modulus_six N hN A hcard hval; omega)
      | (have := cyclic_min_modulus_seven N hN A hcard hval; omega)
      | (norm_num [h7] at hlog)
  · -- `n ≥ 9`: forced descent to the binary endpoint, then no over-folding
    obtain ⟨L, hL⟩ : ∃ L, Nat.log 2 n = L := ⟨_, rfl⟩
    have hL2 : n < 2 ^ (L + 1) := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) n
    have hLsmall : L + 6 ≤ n := by
      have : L < n - 5 := hL ▸ Nat.log_lt_of_lt_pow (by omega) (lt_two_pow_sub_five n hn)
      omega
    rw [hL] at hcrit
    obtain ⟨s, hs⟩ : ∃ s, n = s + (L + 1) := ⟨n - (L + 1), by omega⟩
    have hs5 : 5 ≤ s := by omega
    have hNform : N = 2 ^ (L + 1) * mersenneMod s := by
      have h2n : 2 ^ n = 2 ^ (L + 1) * 2 ^ s := by rw [hs, pow_add, mul_comm]
      have hle : 2 ^ (L + 1) ≤ 2 ^ (L + 1) * 2 ^ s :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)
      simp only [mersenneMod]; rw [Nat.mul_sub_one]; omega
    subst hNform
    have hR1' : ∀ A : Finset (ZMod (2 ^ 0 * mersenneMod s)), #A = s → IsValidMod A →
        AffineEquivSet A (canonicalBinarySet s 0) := by
      have key : ∀ M, M = 2 ^ s - 1 → ∀ A : Finset (ZMod M), #A = s → IsValidMod A →
          ∃ (u : (ZMod M)ˣ) (t : ZMod M), A.image (fun x => (u : ZMod M) * x + t) =
            Finset.univ.image (fun i : Fin s => (2 : ZMod M) ^ i.val) := by
        intro M hM; subst hM; exact hR1 s hs5
      intro A hcA hvA
      exact key (2 ^ 0 * mersenneMod s) (by simp [mersenneMod]) A hcA hvA
    rcases chain (s := s) (by omega) hA hR1' (hR2 s hs5) (L + 1) A (by omega) hval with
      hlift | ⟨hk, _⟩
    · exact mersenne_no_overfold (by omega : 3 ≤ s) (by omega : s + (L + 1) < 2 ^ (L + 1))
        ⟨A, hlift⟩
    · have hL0 : L = 0 := by omega
      subst hL0
      norm_num at hL2
      omega

end MinModulusGap.Rigidity
