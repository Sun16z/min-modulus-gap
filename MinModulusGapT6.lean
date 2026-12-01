import MinModulusGap
import MinModulusGapN6
import MinModulusGapHighMult
import MinModulusGapUpper
import MinModulusGapT6Core
import MinModulusGapT6Cert

/-!
# Sharp `t = 6` No-Order-2-Difference Bound (`|G| ≥ 48`), Infinite-Family `(3/2)·2^(n-1)` Upgrade (`t ≤ 6`), and Exact `n = 6` Non-Elementary-2 Group Order

This module proves:
1. **`no_two_torsion_diff_six_ge_48`**: every finite abelian group `G` carrying a valid 6-tuple
   with no order-2 differences satisfies `48 ≤ |G|`.
   - `no_two_torsion_diff_linear_gap 6` gives `42 ≤ |G|`.
   - Elementary finite abelian group classification shows every abelian group of order in
     `[42, 47]` is isomorphic to `ZMod N` (`42 ≤ N ≤ 47`, ruled out by `cyclic_min_modulus_six`),
     `G44 = ZMod 2 × ZMod 2 × ZMod 11` (ruled out by `T6Cert.not_valid_G44`), or
     `G45 = ZMod 3 × ZMod 3 × ZMod 5` (ruled out by `T6Cert.not_valid_G45`).
2. **`two_torsion_reduced_three_halves_gap_le_six`**: upgrades the infinite-family constant-factor
   `(3/2)·2^(n-1)` theorem from `t ≤ 5` to **`1 ≤ t ≤ 6`** (for all `n ≥ 2`).
3. **`exact_non_elem2_min_order_six`**: proves `48` is the **exact** minimum order (`IsLeast`) of
   a non-elementary-2 finite abelian group carrying a valid 6-tuple (attained by
   `ZMod 3 × (Fin 4 → ZMod 2)`).

All proofs are 100% pure Lean 4 kernel-verified (`decide +kernel`, zero `native_decide`, zero
`sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

open Finset

namespace MinModulusGap

section GroupClassification

/-- Converting a `ValidTuple g : Fin n → ZMod N` into `IsValidMod (univ.image g)` of card `n`. -/
private lemma validTuple_to_isValidMod {N n : ℕ} {g : Fin n → ZMod N} (hg : ValidTuple g) :
    #(Finset.univ.image g) = n ∧ IsValidMod (Finset.univ.image g) := by
  classical
  have hinj : Function.Injective g := validTuple_injective g hg
  have hcard : #(Finset.univ.image g) = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  intro m hm_sum hm_val a ha
  let k : Fin n → ℕ := fun i => m (g i)
  have hk_sum : ∑ i : Fin n, k i = n := by
    calc ∑ i : Fin n, k i = ∑ x ∈ Finset.univ.image g, m x :=
          (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
      _ = #(Finset.univ.image g) := hm_sum
      _ = n := hcard
  have hk_val : ∑ i : Fin n, k i • g i = ∑ i : Fin n, g i := by
    have h1 : ∑ i : Fin n, k i • g i = ∑ x ∈ Finset.univ.image g, (m x : ZMod N) * x := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun i _ => by simp [k, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, g i = ∑ x ∈ Finset.univ.image g, x :=
      (Finset.sum_image (f := id) (fun _ _ _ _ h => hinj h)).symm
    rw [h1, h2, hm_val]
  have hall := hg k hk_sum hk_val
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact hall i

private lemma not_validTuple_zmod_six {N : ℕ} (hN : 0 < N) (hNlt : N < 60)
    (g : Fin 6 → ZMod N) (hg : ValidTuple g) : False := by
  have ⟨hcard, hval⟩ := validTuple_to_isValidMod hg
  have h60 := cyclic_min_modulus_six N hN (Finset.univ.image g) hcard hval
  omega

/-- If `|G| = N > 0` and `G` has an element of order `N`, then `G ≃+ ZMod N`. -/
private lemma addEquiv_zmod_of_addOrderOf_eq_card {G : Type*} [AddCommGroup G] [Fintype G]
    {N : ℕ} (hN : 0 < N) (hcard : Fintype.card G = N) {x : G} (hx : addOrderOf x = N) :
    Nonempty (G ≃+ ZMod N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hx0 : N • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero (x := x)
  let φ : ZMod N →+ G :=
    { toFun := fun k => k.val • x
      map_zero' := by simp
      map_add' := fun a b => by
        rw [ZMod.val_add, ← add_nsmul]
        have hmod : ((a.val + b.val) % N) • x = (a.val + b.val) • x := by
          have hq := Nat.div_add_mod (a.val + b.val) N
          conv_rhs => rw [← hq, add_nsmul, mul_nsmul, hx0, smul_zero, zero_add]
        exact hmod }
  have hinj : Function.Injective φ := by
    intro a b hab
    have hsub : ((a - b).val) • x = 0 := by
      change φ (a - b) = 0
      rw [map_sub, hab, sub_self]
    have hdvd : N ∣ (a - b).val := by
      have h1 := addOrderOf_dvd_of_nsmul_eq_zero hsub
      rwa [hx] at h1
    have hlt : (a - b).val < N := ZMod.val_lt _
    have hv0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hv0)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by rw [ZMod.card, hcard]⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Every finite abelian group of prime order `p` is isomorphic to `ZMod p`. -/
private lemma addEquiv_zmod_of_prime_card {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : Nat.Prime p) (hcard : Fintype.card G = p) :
    Nonempty (G ≃+ ZMod p) := by
  have hgt1 : 1 < Fintype.card G := by rw [hcard]; exact hp.one_lt
  obtain ⟨x, hx0⟩ := Fintype.exists_ne_of_one_lt_card hgt1 0
  have hdvd : addOrderOf x ∣ p := by rw [← hcard]; exact addOrderOf_dvd_card
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
  · exfalso; apply hx0
    have h10 : 1 • x = 0 := by rw [← h1, addOrderOf_nsmul_eq_zero]
    simpa using h10
  · exact addEquiv_zmod_of_addOrderOf_eq_card hp.pos hcard hp'

/-- Coprime primary splitting: if `|G| = a * b` with `Nat.Coprime a b`, then
`G ≃+ H × K` with `|H| = a` and `|K| = b`. -/
private lemma coprime_prod_equiv {G : Type*} [AddCommGroup G] [Fintype G]
    {a b : ℕ} (hcop : Nat.Coprime a b) (hcard : Fintype.card G = a * b) :
    ∃ (H K : AddSubgroup G) (_ : Fintype H) (_ : Fintype K),
      Fintype.card H = a ∧ Fintype.card K = b ∧ Nonempty (G ≃+ H × K) := by
  classical
  let H : AddSubgroup G :=
    { carrier := {x : G | a • x = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by change a • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by change a • (-x) = 0; rw [smul_neg, hx, neg_zero] }
  let K : AddSubgroup G :=
    { carrier := {x : G | b • x = 0}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by change b • (x + y) = 0; rw [smul_add, hx, hy, add_zero]
      neg_mem' := fun {x} hx => by change b • (-x) = 0; rw [smul_neg, hx, neg_zero] }
  let φ : H × K →+ G :=
    { toFun := fun p => p.1.val + p.2.val
      map_zero' := by simp
      map_add' := fun p q => by simp; abel }
  have hinj : Function.Injective φ := by
    rintro ⟨⟨h1, hh1⟩, ⟨k1, hk1⟩⟩ ⟨⟨h2, hh2⟩, ⟨k2, hk2⟩⟩ heq
    have hdiff : h1 - h2 = -(k1 - k2) := eq_neg_of_add_eq_zero_left (by
      have : h1 + k1 = h2 + k2 := heq
      calc (h1 - h2) + (k1 - k2) = (h1 + k1) - (h2 + k2) := by abel
        _ = 0 := sub_eq_zero.mpr this)
    have ha0 : a • (h1 - h2) = 0 := by rw [smul_sub, hh1, hh2, sub_self]
    have hb0 : b • (h1 - h2) = 0 := by rw [hdiff, smul_neg, smul_sub, hk1, hk2, sub_self, neg_zero]
    have hd1 : addOrderOf (h1 - h2) ∣ a := addOrderOf_dvd_of_nsmul_eq_zero ha0
    have hd2 : addOrderOf (h1 - h2) ∣ b := addOrderOf_dvd_of_nsmul_eq_zero hb0
    have hd_gcd : addOrderOf (h1 - h2) ∣ Nat.gcd a b := Nat.dvd_gcd hd1 hd2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hd_gcd
    have hh_eq : h1 = h2 := by
      have h10 : 1 • (h1 - h2) = 0 := by rw [← hd_gcd]; exact addOrderOf_nsmul_eq_zero (x := h1 - h2)
      exact sub_eq_zero.mp (by simpa using h10)
    have hk_eq : k1 = k2 := by
      have : h1 + k1 = h2 + k2 := heq
      rw [hh_eq] at this
      exact add_left_cancel this
    exact Prod.ext (Subtype.ext hh_eq) (Subtype.ext hk_eq)
  have hsurj : Function.Surjective φ := by
    intro x
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have := Nat.gcd_eq_gcd_ab a b
      rw [hcop.gcd_eq_one] at this
      simpa using this
    have hG0 : (a * b) • x = 0 := by
      rw [← hcard]
      obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := x)
      rw [hq, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    let hval : G := ((b : ℤ) * Nat.gcdB a b) • x
    let kval : G := ((a : ℤ) * Nat.gcdA a b) • x
    have hh_mem : hval ∈ H := by
      change a • hval = 0
      rw [← natCast_zsmul, smul_smul]
      have : (a : ℤ) * ((b : ℤ) * Nat.gcdB a b) = Nat.gcdB a b * ((a * b : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, mul_zsmul, natCast_zsmul, hG0, smul_zero]
    have hk_mem : kval ∈ K := by
      change b • kval = 0
      rw [← natCast_zsmul, smul_smul]
      have : (b : ℤ) * ((a : ℤ) * Nat.gcdA a b) = Nat.gcdA a b * ((a * b : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, mul_zsmul, natCast_zsmul, hG0, smul_zero]
    refine ⟨(⟨hval, hh_mem⟩, ⟨kval, hk_mem⟩), ?_⟩
    change hval + kval = x
    dsimp [hval, kval]
    rw [← add_zsmul, add_comm, ← hbez, one_zsmul]
  let e : G ≃+ H × K := (AddEquiv.ofBijective φ ⟨hinj, hsurj⟩).symm
  have hprod_card : Fintype.card H * Fintype.card K = a * b := by
    rw [← Fintype.card_prod, ← Fintype.card_congr e.toEquiv, hcard]
  have hcopHb : Nat.Coprime (Fintype.card H) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpH : p ∣ Fintype.card H := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ b := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨⟨x, hxH⟩, hxord⟩ := exists_prime_addOrderOf_dvd_card p hpH
    have hpa : p ∣ a := by
      rw [← hxord]
      exact addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hxH)
    have hp1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hp1
    exact hp.ne_one hp1
  have hcopKa : Nat.Coprime (Fintype.card K) a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpK : p ∣ Fintype.card K := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpa : p ∣ a := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨⟨x, hxK⟩, hxord⟩ := exists_prime_addOrderOf_dvd_card p hpK
    have hpb : p ∣ b := by
      rw [← hxord]
      exact addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext hxK)
    have hp1 : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hp1
    exact hp.ne_one hp1
  have hH_dvd_a : Fintype.card H ∣ a :=
    hcopHb.dvd_of_dvd_mul_right ⟨Fintype.card K, hprod_card.symm⟩
  have ha_dvd_H : a ∣ Fintype.card H :=
    hcopKa.symm.dvd_of_dvd_mul_right ⟨b, hprod_card⟩
  have hH_eq : Fintype.card H = a := Nat.dvd_antisymm hH_dvd_a ha_dvd_H
  have hK_eq : Fintype.card K = b := by
    rw [hH_eq] at hprod_card
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_mul] at hcard
      exact (Fintype.card_pos (α := G)).ne' hcard
    exact Nat.eq_of_mul_eq_mul_left ha_pos hprod_card
  exact ⟨H, K, inferInstance, inferInstance, hH_eq, hK_eq, ⟨e⟩⟩

/-- Product of `ZMod a` and `ZMod b` with `Coprime a b` is isomorphic to `ZMod (a * b)`. -/
private lemma zmod_prod_equiv_zmod_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) : Nonempty (ZMod a × ZMod b ≃+ ZMod (a * b)) := by
  have : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have hcard : Fintype.card (ZMod a × ZMod b) = a * b := by simp
  have hord : addOrderOf ((1 : ZMod a), (1 : ZMod b)) = a * b := by
    refine Nat.dvd_antisymm ?_ ?_
    · rw [← hcard]; exact addOrderOf_dvd_card
    · have h0 := addOrderOf_nsmul_eq_zero (x := ((1 : ZMod a), (1 : ZMod b)))
      have ha_dvd : a ∣ addOrderOf ((1 : ZMod a), (1 : ZMod b)) := by
        have h1 : (addOrderOf ((1 : ZMod a), (1 : ZMod b)) : ZMod a) = 0 := by
          simpa using congrArg Prod.fst h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp h1
      have hb_dvd : b ∣ addOrderOf ((1 : ZMod a), (1 : ZMod b)) := by
        have h2 : (addOrderOf ((1 : ZMod a), (1 : ZMod b)) : ZMod b) = 0 := by
          simpa using congrArg Prod.snd h0
        exact (ZMod.natCast_eq_zero_iff _ _).mp h2
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  exact addEquiv_zmod_of_addOrderOf_eq_card (Nat.mul_pos ha hb) hcard hord

/-- Every finite abelian group of order 4 is isomorphic to `ZMod 4` or `ZMod 2 × ZMod 2`. -/
private lemma equiv_zmod4_or_zmod2_sq {H : Type*} [AddCommGroup H] [Fintype H]
    (hcard : Fintype.card H = 4) :
    Nonempty (H ≃+ ZMod 4) ∨ Nonempty (H ≃+ ZMod 2 × ZMod 2) := by
  classical
  by_cases h4 : ∃ x : H, addOrderOf x = 4
  · obtain ⟨x, hx⟩ := h4
    exact Or.inl (addEquiv_zmod_of_addOrderOf_eq_card (by decide) hcard hx)
  · right
    push Not at h4
    have hexp2 : ∀ x : H, 2 • x = 0 := by
      intro x
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hdvd : addOrderOf x ∣ 4 := by rw [← hcard]; exact addOrderOf_dvd_card
        have hne1 : addOrderOf x ≠ 1 := by
          intro h; apply hx0
          have h10 : 1 • x = 0 := by rw [← h]; exact addOrderOf_nsmul_eq_zero (x := x)
          simpa using h10
        have hle4 : addOrderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        have hord2 : addOrderOf x = 2 := by
          have := h4 x
          interval_cases (addOrderOf x) <;> simp_all
        rw [← hord2, addOrderOf_nsmul_eq_zero]
    obtain ⟨x, hx0⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card H) (0 : H)
    have hnot_sub : ¬ (Finset.univ : Finset H) ⊆ ({0, x} : Finset H) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hle2 : ({0, x} : Finset H).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, hcard] at hle
      omega
    obtain ⟨y, _, hy_not⟩ := Finset.not_subset.mp hnot_sub
    have hy0 : y ≠ 0 := fun h => hy_not (by simp [h])
    have hyx : y ≠ x := fun h => hy_not (by simp [h])
    let φ : ZMod 2 × ZMod 2 →+ H :=
      { toFun := fun p => p.1.val • x + p.2.val • y
        map_zero' := by simp
        map_add' := fun a b => by
          have hmod2 : ∀ (n : ℕ) (z : H), (n % 2) • z = n • z := by
            intro n z
            conv_rhs => rw [← Nat.div_add_mod n 2, add_nsmul, mul_nsmul, hexp2 z,
              smul_zero, zero_add]
          dsimp
          rw [ZMod.val_add, ZMod.val_add, hmod2, hmod2, add_nsmul, add_nsmul]
          abel }
    have hker : ∀ p : ZMod 2 × ZMod 2, φ p = 0 → p = 0 := by
      rintro ⟨a, b⟩ hp
      dsimp [φ] at hp
      have ha_lt : a.val < 2 := a.val_lt
      have hb_lt : b.val < 2 := b.val_lt
      interval_cases ha : a.val <;> interval_cases hb : b.val
      · exact Prod.ext ((ZMod.val_eq_zero _).mp ha) ((ZMod.val_eq_zero _).mp hb)
      · exfalso; simp only [zero_smul, one_smul, zero_add] at hp; exact hy0 hp
      · exfalso; simp only [zero_smul, one_smul, add_zero] at hp; exact hx0 hp
      · exfalso; simp only [one_smul] at hp
        apply hyx
        calc y = x + (x + y) := by rw [← add_assoc, ← two_smul ℕ, hexp2, zero_add]
          _ = x := by rw [hp, add_zero]
    have hinj : Function.Injective φ := by
      intro a b hab
      exact sub_eq_zero.mp (hker (a - b) (by rw [map_sub, hab, sub_self]))
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [hcard]⟩
    exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Every finite abelian group of order 9 is isomorphic to `ZMod 9` or `ZMod 3 × ZMod 3`. -/
private lemma equiv_zmod9_or_zmod3_sq {H : Type*} [AddCommGroup H] [Fintype H]
    (hcard : Fintype.card H = 9) :
    Nonempty (H ≃+ ZMod 9) ∨ Nonempty (H ≃+ ZMod 3 × ZMod 3) := by
  classical
  by_cases h9 : ∃ x : H, addOrderOf x = 9
  · obtain ⟨x, hx⟩ := h9
    exact Or.inl (addEquiv_zmod_of_addOrderOf_eq_card (by decide) hcard hx)
  · right
    push Not at h9
    have hexp3 : ∀ x : H, 3 • x = 0 := by
      intro x
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hdvd : addOrderOf x ∣ 9 := by rw [← hcard]; exact addOrderOf_dvd_card
        have hne1 : addOrderOf x ≠ 1 := by
          intro h; apply hx0
          have h10 : 1 • x = 0 := by rw [← h]; exact addOrderOf_nsmul_eq_zero (x := x)
          simpa using h10
        have hle9 : addOrderOf x ≤ 9 := Nat.le_of_dvd (by decide) hdvd
        have hord3 : addOrderOf x = 3 := by
          have := h9 x
          interval_cases (addOrderOf x) <;> simp_all
        rw [← hord3, addOrderOf_nsmul_eq_zero]
    obtain ⟨x, hx0⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card H) (0 : H)
    have hnot_sub : ¬ (Finset.univ : Finset H) ⊆ ({0, x, 2 • x} : Finset H) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      have hle3 : ({0, x, 2 • x} : Finset H).card ≤ 3 := by
        calc ({0, x, 2 • x} : Finset H).card ≤ ({x, 2 • x} : Finset H).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      rw [Finset.card_univ, hcard] at hle
      omega
    obtain ⟨y, _, hy_not⟩ := Finset.not_subset.mp hnot_sub
    have hy0 : y ≠ 0 := fun h => hy_not (by simp [h])
    have hyx : y ≠ x := fun h => hy_not (by simp [h])
    have hy2x : y ≠ 2 • x := fun h => hy_not (by simp [h])
    let φ : ZMod 3 × ZMod 3 →+ H :=
      { toFun := fun p => p.1.val • x + p.2.val • y
        map_zero' := by simp
        map_add' := fun a b => by
          have hmod3 : ∀ (n : ℕ) (z : H), (n % 3) • z = n • z := by
            intro n z
            conv_rhs => rw [← Nat.div_add_mod n 3, add_nsmul, mul_nsmul, hexp3 z,
              smul_zero, zero_add]
          dsimp
          rw [ZMod.val_add, ZMod.val_add, hmod3, hmod3, add_nsmul, add_nsmul]
          abel }
    have hker : ∀ p : ZMod 3 × ZMod 3, φ p = 0 → p = 0 := by
      rintro ⟨a, b⟩ hp
      dsimp [φ] at hp
      have hsub_eq : ∀ (k : ℕ), k < 3 → k • x ≠ 0 ∨ k = 0 := by
        intro k hk
        interval_cases k
        · right; rfl
        · left; simpa using hx0
        · left
          intro h2
          apply hx0
          have h3 := hexp3 x
          rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, h2, zero_add] at h3
          exact h3
      have hb_lt : b.val < 3 := b.val_lt
      interval_cases hb : b.val
      · simp only [zero_smul, add_zero] at hp
        rcases hsub_eq a.val a.val_lt with hne | h0
        · exact absurd hp hne
        · exact Prod.ext ((ZMod.val_eq_zero _).mp h0) ((ZMod.val_eq_zero _).mp hb)
      · exfalso
        simp only [one_smul] at hp
        have hy_eq : y = (3 - a.val) • x := by
          have h3 := hexp3 x
          have hsplit : a.val + (3 - a.val) = 3 := by have := a.val_lt; omega
          rw [← hsplit, add_nsmul] at h3
          calc y = (3 - a.val) • x + (a.val • x + y) := by rw [← add_assoc, add_comm ((3 - a.val) • x), h3, zero_add]
            _ = (3 - a.val) • x := by rw [hp, add_zero]
        have ha_lt : a.val < 3 := a.val_lt
        interval_cases a.val
        · simp [hexp3] at hy_eq; exact hy0 hy_eq
        · exact hy2x hy_eq
        · simp at hy_eq; exact hyx hy_eq
      · exfalso
        have hp2 : 2 • (a.val • x + 2 • y) = 0 := by rw [hp, smul_zero]
        rw [smul_add, smul_smul, smul_smul] at hp2
        have h4y : 4 • y = y := by
          rw [show (4 : ℕ) = 3 + 1 by decide, add_nsmul, hexp3, one_nsmul, zero_add]
        rw [show 2 * 2 = 4 by decide, h4y] at hp2
        have hmod3 : ((2 * a.val) % 3) • x = (2 * a.val) • x := by
          conv_rhs => rw [← Nat.div_add_mod (2 * a.val) 3, add_nsmul, mul_nsmul,
            hexp3 x, smul_zero, zero_add]
        rw [← hmod3] at hp2
        set c := (2 * a.val) % 3
        have hc_lt : c < 3 := Nat.mod_lt _ (by decide)
        have hy_eq : y = (3 - c) • x := by
          have h3 := hexp3 x
          have hsplit : c + (3 - c) = 3 := by omega
          rw [← hsplit, add_nsmul] at h3
          calc y = (3 - c) • x + (c • x + y) := by rw [← add_assoc, add_comm ((3 - c) • x), h3, zero_add]
            _ = (3 - c) • x := by rw [hp2, add_zero]
        interval_cases c
        · simp [hexp3] at hy_eq; exact hy0 hy_eq
        · exact hy2x hy_eq
        · simp at hy_eq; exact hyx hy_eq
    have hinj : Function.Injective φ := by
      intro a b hab
      have h0 : φ (a - b) = 0 := by rw [map_sub, hab, sub_self]
      exact sub_eq_zero.mp (hker (a - b) h0)
    have hbij : Function.Bijective φ :=
      (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [hcard]⟩
    exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

/-- Every finite abelian group of order `N ∈ [42, 47]` is isomorphic to `ZMod N`, `G44`, or `G45`. -/
private lemma classify_abelian_42_to_47 {G : Type*} [AddCommGroup G] [Fintype G]
    (hlo : 42 ≤ Fintype.card G) (hhi : Fintype.card G ≤ 47) :
    (∃ N : ℕ, 42 ≤ N ∧ N ≤ 47 ∧ Nonempty (G ≃+ ZMod N)) ∨
    Nonempty (G ≃+ T6Core.G44) ∨
    Nonempty (G ≃+ T6Core.G45) := by
  classical
  have hN : Fintype.card G = 42 ∨ Fintype.card G = 43 ∨ Fintype.card G = 44 ∨
      Fintype.card G = 45 ∨ Fintype.card G = 46 ∨ Fintype.card G = 47 := by omega
  rcases hN with h42 | h43 | h44 | h45 | h46 | h47
  · obtain ⟨H, K, _, _, hH, hK, ⟨e1⟩⟩ := coprime_prod_equiv (a := 6) (b := 7) (by decide) h42
    obtain ⟨H1, H2, _, _, hH1, hH2, ⟨eH⟩⟩ := coprime_prod_equiv (a := 2) (b := 3) (by decide) hH
    obtain ⟨e2⟩ := addEquiv_zmod_of_prime_card (p := 2) (by decide) hH1
    obtain ⟨e3⟩ := addEquiv_zmod_of_prime_card (p := 3) (by decide) hH2
    obtain ⟨e7⟩ := addEquiv_zmod_of_prime_card (p := 7) (by decide) hK
    obtain ⟨e6⟩ := zmod_prod_equiv_zmod_mul (a := 2) (b := 3) (by decide) (by decide) (by decide)
    obtain ⟨e42⟩ := zmod_prod_equiv_zmod_mul (a := 6) (b := 7) (by decide) (by decide) (by decide)
    exact Or.inl ⟨42, by decide, by decide,
      ⟨(e1.trans ((eH.trans (e2.prodCongr e3) |>.trans e6).prodCongr e7)).trans e42⟩⟩
  · exact Or.inl ⟨43, by decide, by decide, addEquiv_zmod_of_prime_card (p := 43) (by decide) h43⟩
  · obtain ⟨H, K, _, _, hH, hK, ⟨e1⟩⟩ := coprime_prod_equiv (a := 4) (b := 11) (by decide) h44
    obtain ⟨e11⟩ := addEquiv_zmod_of_prime_card (p := 11) (by decide) hK
    rcases equiv_zmod4_or_zmod2_sq hH with h4 | h22
    · obtain ⟨e4⟩ := h4
      obtain ⟨e44⟩ := zmod_prod_equiv_zmod_mul (a := 4) (b := 11) (by decide) (by decide) (by decide)
      exact Or.inl ⟨44, by decide, by decide, ⟨(e1.trans (e4.prodCongr e11)).trans e44⟩⟩
    · obtain ⟨e22⟩ := h22
      exact Or.inr (Or.inl ⟨(e1.trans (e22.prodCongr e11)).trans AddEquiv.prodAssoc⟩)
  · obtain ⟨H, K, _, _, hH, hK, ⟨e1⟩⟩ := coprime_prod_equiv (a := 9) (b := 5) (by decide) h45
    obtain ⟨e5⟩ := addEquiv_zmod_of_prime_card (p := 5) (by decide) hK
    rcases equiv_zmod9_or_zmod3_sq hH with h9 | h33
    · obtain ⟨e9⟩ := h9
      obtain ⟨e45⟩ := zmod_prod_equiv_zmod_mul (a := 9) (b := 5) (by decide) (by decide) (by decide)
      exact Or.inl ⟨45, by decide, by decide, ⟨(e1.trans (e9.prodCongr e5)).trans e45⟩⟩
    · obtain ⟨e33⟩ := h33
      exact Or.inr (Or.inr ⟨(e1.trans (e33.prodCongr e5)).trans AddEquiv.prodAssoc⟩)
  · obtain ⟨H, K, _, _, hH, hK, ⟨e1⟩⟩ := coprime_prod_equiv (a := 2) (b := 23) (by decide) h46
    obtain ⟨e2⟩ := addEquiv_zmod_of_prime_card (p := 2) (by decide) hH
    obtain ⟨e23⟩ := addEquiv_zmod_of_prime_card (p := 23) (by decide) hK
    obtain ⟨e46⟩ := zmod_prod_equiv_zmod_mul (a := 2) (b := 23) (by decide) (by decide) (by decide)
    exact Or.inl ⟨46, by decide, by decide, ⟨(e1.trans (e2.prodCongr e23)).trans e46⟩⟩
  · exact Or.inl ⟨47, by decide, by decide, addEquiv_zmod_of_prime_card (p := 47) (by decide) h47⟩

end GroupClassification

/-! ### Headline Theorems: `t = 6` Sharp Bound, `t ≤ 6` Infinite-Family `(3/2)·2^(n-1)`, and Exact `n = 6` Non-Elementary-2 Minimum Order -/

/-- **HEADLINE THEOREM (`t = 6` Sharp No-Order-2-Difference Bound)**:
For every finite abelian group `G` carrying a valid 6-tuple `g : Fin 6 → G` with no order-2
differences (`∀ i ≠ j, 2 • (g i - g j) ≠ 0`), **`48 ≤ |G|`** (`= (3/2) · 2^5`). -/
theorem no_two_torsion_diff_six_ge_48 {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin 6 → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin 6, i ≠ j → 2 • (g i - g j) ≠ 0) :
    48 ≤ Fintype.card G := by
  have h42 : 42 ≤ Fintype.card G := by
    simpa using no_two_torsion_diff_linear_gap 6 (by decide) g hg hno2
  by_contra hlt
  push Not at hlt
  rcases classify_abelian_42_to_47 h42 (by omega) with
    ⟨N, hN42, hN47, ⟨e⟩⟩ | h44 | h45
  · exact not_validTuple_zmod_six (by omega) (by omega) (fun i => e (g i))
      (validTuple_comp_addEquiv e hg)
  · obtain ⟨e⟩ := h44
    refine T6Cert.not_valid_G44 (fun i => e (g i)) (validTuple_comp_addEquiv e hg) ?_
    intro i j hij h0
    apply hno2 i j hij
    apply e.injective
    simpa [map_nsmul, map_sub, map_zero] using h0
  · obtain ⟨e⟩ := h45
    exact T6Cert.not_valid_G45 (fun i => e (g i)) (validTuple_comp_addEquiv e hg)

/-- **HEADLINE THEOREM (Upgraded Infinite-Family Constant-Factor `(3/2)·2^(n-1)` Theorem for `1 ≤ t ≤ 6`)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
if `G` admits a 2-torsion quotient reduction `(V, h)` of length `1 ≤ t ≤ 6` with `|V| = 2^(n - t)`
and no order-2 differences in `G ⧸ V` (for instance, every valid tuple with at least `n - 6`
independent order-2 differences, or any `n ≤ 6`), then either `|G| = 2^(n - 1)` with
`∀ x : G, 2 • x = 0`, or **`3 * 2 ^ (n - 2) ≤ |G|`** (`|G| ≥ (3/2) · 2^(n - 1)`). -/
theorem two_torsion_reduced_three_halves_gap_le_six {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    {t : ℕ} (ht1 : 1 ≤ t) (ht6 : t ≤ 6) (htn : t ≤ n)
    (V : AddSubgroup G) (h : Fin t → G ⧸ V)
    (hV_card : Nat.card V = 2 ^ (n - t))
    (hh_val : ValidTuple h)
    (hh_no2 : ∀ i j : Fin t, i ≠ j → 2 • (h i - h j) ≠ 0) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      3 * 2 ^ (n - 2) ≤ Fintype.card G := by
  classical
  by_cases ht5 : t ≤ 5
  · exact two_torsion_reduced_three_halves_gap hn g hg ht1 ht5 htn V h hV_card hh_val hh_no2
  · have ht_eq : t = 6 := by omega
    subst ht_eq
    right
    have : Fintype (G ⧸ V) := Fintype.ofFinite (G ⧸ V)
    have hLag : Fintype.card G = Fintype.card (G ⧸ V) * 2 ^ (n - 6) := by
      have h1 : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
        simpa [AddSubgroup.index_eq_card] using V.index_mul_card
      rw [hV_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact h1.symm
    have hq48 : 48 ≤ Fintype.card (G ⧸ V) := no_two_torsion_diff_six_ge_48 h hh_val hh_no2
    have hpow : 2 ^ (n - 2) = 16 * 2 ^ (n - 6) := by
      have : n - 2 = (n - 6) + 4 := by omega
      rw [this, pow_add]; ring
    rw [hLag, hpow]
    nlinarith

/-- **HEADLINE THEOREM (Exact Minimum Non-Elementary-2 Finite Abelian Group Order at `n = 6`)**:
For `n = 6`, the exact minimum order of a non-elementary-2 finite abelian group carrying a
valid 6-tuple is **`48`** (`= 3 * 2^4`, attained by `ZMod 3 × (Fin 4 → ZMod 2)`). -/
theorem exact_non_elem2_min_order_six :
    IsLeast {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      (∃ x : G, 2 • x ≠ 0) ∧ (∃ g : Fin 6 → G, ValidTuple g) ∧ Fintype.card G = N} 48 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hcard, hne2, hval⟩ := sharp_three_halves_non_elem2 6 (by decide)
    exact ⟨ZMod 3 × (Fin 4 → ZMod 2), inferInstance, inferInstance, hne2,
      ⟨threeHalvesTuple 6 (by decide), hval⟩, by simp⟩
  · rintro N ⟨G, _, _, ⟨x0, hx0⟩, ⟨g, hg⟩, rfl⟩
    obtain ⟨t, ht1, ht6, V, h, hV_card, hh_val, hh_no2⟩ :=
      iterated_two_torsion_reduction 6 (by decide) g hg
    rcases two_torsion_reduced_three_halves_gap_le_six (by decide) g hg ht1 ht6 ht6
      V h hV_card hh_val hh_no2 with ⟨_, hexp2⟩ | h48
    · exact absurd (hexp2 x0) hx0
    · exact h48

end MinModulusGap
