import MinModulusGap
import MinModulusGapTwentyThreeSixteenths
import MinModulusGapSubgroupPacking
import MinModulusGapHighMult
import MinModulusGapT6
import MinModulusGapT7Core
import MinModulusGapT7Cert92
import MinModulusGapT7Cert93
import MinModulusGapT7Cert94
import MinModulusGapT7Cert95
import MinModulusGapT7CertG92

/-!
# Sharp `t = 7` No-Order-2-Difference Bound (`|G| ≥ 96`), Infinite-Family `(3/2)·2^(n-1)` Upgrade (`t ≤ 7`), and Exact `n = 7` Non-Elementary-2 Group Order

This module proves:
1. **`no_two_torsion_diff_seven_ge_96`**: every finite abelian group `G` carrying a valid 7-tuple
   with no order-2 differences satisfies `96 ≤ |G|` (`= (3/2) · 2^6`).
   - `no_two_torsion_diff_twentythree_sixteenths_gap 7` immediately gives `92 ≤ |G|` (`23/16 · 64 = 92`).
   - Elementary finite abelian group classification shows every abelian group of order in `[92, 95]`
     is isomorphic to one of **5 groups**: `ZMod 92`, `G92 = ZMod 2 × ZMod 2 × ZMod 23`,
     `ZMod 93`, `ZMod 94`, or `ZMod 95`.
   - `order_three_diff_three_halves_gap`, `order_four_diff_three_halves_gap`, and
     `order_five_diff_fifteen_eighths_gap` force every pairwise difference `g r - g s` to have
     order `≥ 6` whenever `|G| < 96`.
   - All 5 groups are refuted by pure Lean 4 kernel certificates (`decide +kernel`, zero `native_decide`).
2. **`two_torsion_reduced_three_halves_gap_le_seven`**: upgrades the infinite-family constant-factor
   `(3/2)·2^(n-1)` theorem from `t ≤ 6` to **`1 ≤ t ≤ 7`** (for all `n ≥ 2`).
3. **`exact_non_elem2_min_order_seven`**: proves `96` (`= 3 * 2^5`) is the **exact** minimum order
   (`IsLeast`) of a non-elementary-2 finite abelian group carrying a valid 7-tuple (attained by
   `ZMod 3 × (Fin 5 → ZMod 2)`).

All proofs are 100% pure Lean 4 kernel-verified (`decide +kernel`, zero `native_decide`, zero
`sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

open Finset

namespace MinModulusGap

section GroupClassification92To95

/-- An element of order `|G|` makes `G` cyclic, hence `≃+ ZMod |G|`. -/
private lemma addEquiv_zmod_of_addOrderOf_eq_card7 {G : Type*} [AddCommGroup G] [Fintype G]
    {N : ℕ} (hcard : Fintype.card G = N) (x : G) (hx : addOrderOf x = N) :
    Nonempty (G ≃+ ZMod N) := by
  have hNat : Nat.card G = N := by rw [Nat.card_eq_fintype_card, hcard]
  have hcyc : IsAddCyclic G := isAddCyclic_of_addOrderOf_eq_card x (by rw [hx, hNat])
  exact ⟨(zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hNat).toAddEquiv⟩

/-- `|G| = p * q` with `p, q` distinct primes: `G ≃+ ZMod (p * q)`. -/
private lemma addEquiv_zmod_of_card_prime_mul7 {G : Type*} [AddCommGroup G] [Fintype G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hcard : Fintype.card G = p * q) :
    Nonempty (G ≃+ ZMod (p * q)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p (by rw [hcard]; exact dvd_mul_right p q)
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card q (by rw [hcard]; exact dvd_mul_left q p)
  have hcop : (addOrderOf x).Coprime (addOrderOf y) := by
    rw [hx, hy]; exact (Nat.coprime_primes hp hq).mpr hpq
  have hxy : addOrderOf (x + y) = p * q := by
    rw [(AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime hcop, hx, hy]
  exact addEquiv_zmod_of_addOrderOf_eq_card7 hcard (x + y) hxy

/-- `|G| = a * b` with `a, b` coprime: `G ≃+ H × K` with `|H| = a`, `|K| = b`. -/
private lemma coprime_prod_equiv7 {G : Type*} [AddCommGroup G] [Fintype G]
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
    have heq' : h1 + k1 = h2 + k2 := heq
    have hdiff : h1 - h2 = -(k1 - k2) := eq_neg_of_add_eq_zero_left (by
      calc (h1 - h2) + (k1 - k2) = (h1 + k1) - (h2 + k2) := by abel
        _ = 0 := sub_eq_zero.mpr heq')
    have ha0 : a • (h1 - h2) = 0 := by
      change a • h1 = 0 at hh1; change a • h2 = 0 at hh2; rw [smul_sub, hh1, hh2, sub_self]
    have hb0 : b • (h1 - h2) = 0 := by
      change b • k1 = 0 at hk1; change b • k2 = 0 at hk2
      rw [hdiff, smul_neg, smul_sub, hk1, hk2, sub_self, neg_zero]
    have hd_gcd : addOrderOf (h1 - h2) ∣ Nat.gcd a b :=
      Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero ha0) (addOrderOf_dvd_of_nsmul_eq_zero hb0)
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hd_gcd
    have hz : h1 - h2 = 0 := by
      have h1s := addOrderOf_nsmul_eq_zero (h1 - h2)
      rwa [hd_gcd, one_nsmul] at h1s
    have hh_eq : h1 = h2 := sub_eq_zero.mp hz
    have hk_eq : k1 = k2 := by rw [hh_eq] at heq'; exact add_left_cancel heq'
    subst hh_eq; subst hk_eq; rfl
  have hsurj : Function.Surjective φ := by
    intro x
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
      have := Nat.gcd_eq_gcd_ab a b; rw [hcop.gcd_eq_one] at this; simpa using this
    have hG0 : (a * b) • x = 0 := by
      rw [← hcard]; exact card_nsmul_eq_zero
    have hG0z : ((a * b : ℕ) : ℤ) • x = 0 := by rw [natCast_zsmul]; exact hG0
    let u : G := ((b : ℤ) * Nat.gcdB a b) • x
    let v : G := ((a : ℤ) * Nat.gcdA a b) • x
    have hu : u ∈ H := by
      change a • (((b : ℤ) * Nat.gcdB a b) • x) = 0
      rw [← natCast_zsmul, ← mul_zsmul,
        show (a : ℤ) * (b * Nat.gcdB a b) = Nat.gcdB a b * ((a * b : ℕ) : ℤ) by push_cast; ring,
        mul_zsmul, hG0z, zsmul_zero]
    have hv : v ∈ K := by
      change b • (((a : ℤ) * Nat.gcdA a b) • x) = 0
      rw [← natCast_zsmul, ← mul_zsmul,
        show (b : ℤ) * (a * Nat.gcdA a b) = Nat.gcdA a b * ((a * b : ℕ) : ℤ) by push_cast; ring,
        mul_zsmul, hG0z, zsmul_zero]
    refine ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, ?_⟩
    change ((b : ℤ) * Nat.gcdB a b) • x + ((a : ℤ) * Nat.gcdA a b) • x = x
    rw [← add_zsmul, add_comm, ← hbez, one_zsmul]
  let e : H × K ≃+ G := AddEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have hprod : Fintype.card H * Fintype.card K = a * b := by
    rw [← Fintype.card_prod, Fintype.card_congr e.toEquiv, hcard]
  have hH_cop : Nat.Coprime (Fintype.card H) b := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpH : p ∣ Fintype.card H := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    have hpb : p ∣ b := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpH
    have hx_a : a • (x : G) = 0 := x.property
    have hp_a : p ∣ a := by
      rw [← hx, ← AddSubgroup.addOrderOf_coe]; exact addOrderOf_dvd_of_nsmul_eq_zero hx_a
    have : p ∣ Nat.gcd a b := Nat.dvd_gcd hp_a hpb
    rw [hcop.gcd_eq_one] at this; exact hp.not_dvd_one this
  have hK_cop : Nat.Coprime (Fintype.card K) a := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpK : p ∣ Fintype.card K := dvd_trans hdvd (Nat.gcd_dvd_left _ _)
    have hpa : p ∣ a := dvd_trans hdvd (Nat.gcd_dvd_right _ _)
    have : Fact (Nat.Prime p) := ⟨hp⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hpK
    have hx_b : b • (x : G) = 0 := x.property
    have hp_b : p ∣ b := by
      rw [← hx, ← AddSubgroup.addOrderOf_coe]; exact addOrderOf_dvd_of_nsmul_eq_zero hx_b
    have : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hp_b
    rw [hcop.gcd_eq_one] at this; exact hp.not_dvd_one this
  have hH_eq : Fintype.card H = a :=
    Nat.dvd_antisymm (hH_cop.dvd_of_dvd_mul_right ⟨Fintype.card K, hprod.symm⟩)
      (hK_cop.symm.dvd_of_dvd_mul_right ⟨b, by linarith⟩)
  have hK_eq : Fintype.card K = b := by
    have ha_pos : 0 < a := Nat.pos_of_ne_zero (fun h => by
      rw [h, zero_mul] at hprod; exact absurd hprod (by positivity))
    rw [hH_eq] at hprod
    exact Nat.eq_of_mul_eq_mul_left ha_pos hprod
  exact ⟨H, K, inferInstance, inferInstance, hH_eq, hK_eq, ⟨e.symm⟩⟩

/-- A group of order 4 is `ZMod 4` or `ZMod 2 × ZMod 2`. -/
private lemma equiv_zmod4_or_zmod2_sq7 {H : Type*} [AddCommGroup H] [Fintype H]
    (hcard : Fintype.card H = 4) :
    Nonempty (H ≃+ ZMod 4) ∨ Nonempty (H ≃+ ZMod 2 × ZMod 2) := by
  classical
  by_cases hex : ∃ x : H, addOrderOf x = 4
  · obtain ⟨x, hx⟩ := hex
    exact Or.inl (addEquiv_zmod_of_addOrderOf_eq_card7 hcard x hx)
  · right
    simp only [not_exists] at hex
    have hexp2 : ∀ x : H, 2 • x = 0 := by
      intro x
      have hdvd : addOrderOf x ∣ 4 := hcard ▸ addOrderOf_dvd_card
      have hpos : 0 < addOrderOf x := (isOfFinAddOrder_of_finite x).addOrderOf_pos
      have hle : addOrderOf x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      have h2 : addOrderOf x ∣ 2 := by
        have hne := hex x
        interval_cases h : addOrderOf x
        · exact one_dvd 2
        · exact dvd_refl 2
        · norm_num at hdvd
        · exact absurd rfl hne
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp h2
    obtain ⟨x, hx0⟩ := Fintype.exists_ne_of_one_lt_card (by rw [hcard]; norm_num) (0 : H)
    have hlt : ({0, x} : Finset H).card < (Finset.univ : Finset H).card := by
      rw [Finset.card_univ, hcard]
      exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp)
    obtain ⟨y, -, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    obtain ⟨hy0, hyx⟩ := hy
    have hmod2 : ∀ (n : ℕ) (z : H), (n % 2) • z = n • z := fun n z => by
      conv_rhs => rw [← Nat.div_add_mod n 2, add_nsmul, mul_nsmul, hexp2 z, smul_zero, zero_add]
    let φ : ZMod 2 × ZMod 2 →+ H :=
      { toFun := fun p => p.1.val • x + p.2.val • y
        map_zero' := by simp
        map_add' := fun p q => by
          simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add, hmod2, add_nsmul]
          abel }
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨u, v⟩ h0
      change u.val • x + v.val • y = 0 at h0
      fin_cases u <;> fin_cases v
      · rfl
      · exfalso; apply hy0
        change (0 : ℕ) • x + (1 : ℕ) • y = 0 at h0
        simpa using h0
      · exfalso; apply hx0
        change (1 : ℕ) • x + (0 : ℕ) • y = 0 at h0
        simpa using h0
      · exfalso; apply hyx
        change (1 : ℕ) • x + (1 : ℕ) • y = 0 at h0
        have h0' : x + y = 0 := by simpa using h0
        calc y = x + (x + y) := by rw [← add_assoc, ← two_nsmul, hexp2 x, zero_add]
          _ = x := by rw [h0', add_zero]
    exact ⟨(AddEquiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by simp [hcard]⟩)).symm⟩

private lemma classify_abelian_92_to_95 {G : Type*} [AddCommGroup G] [Fintype G]
    (hlo : 92 ≤ Fintype.card G) (hhi : Fintype.card G ≤ 95) :
    Nonempty (G ≃+ ZMod 92) ∨ Nonempty (G ≃+ T7Core.G92) ∨
    Nonempty (G ≃+ ZMod 93) ∨ Nonempty (G ≃+ ZMod 94) ∨ Nonempty (G ≃+ ZMod 95) := by
  classical
  have hN : Fintype.card G = 92 ∨ Fintype.card G = 93 ∨ Fintype.card G = 94 ∨
      Fintype.card G = 95 := by omega
  rcases hN with h92 | h93 | h94 | h95
  · obtain ⟨H, K, _, _, hH, hK, ⟨e1⟩⟩ :=
      coprime_prod_equiv7 (a := 4) (b := 23) (by norm_num) (by rw [h92])
    have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
    obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card 23 (by rw [hK] : 23 ∣ Fintype.card K)
    obtain ⟨e23⟩ := addEquiv_zmod_of_addOrderOf_eq_card7 hK z hz
    rcases equiv_zmod4_or_zmod2_sq7 hH with he | he
    · obtain ⟨e4⟩ := he
      exact Or.inl ⟨e1.trans ((e4.prodCongr e23).trans
          (((ZMod.chineseRemainder (by norm_num : Nat.Coprime 4 23)).symm.toAddEquiv).trans
            (ZMod.ringEquivCongr (by norm_num : 4 * 23 = 92)).toAddEquiv))⟩
    · obtain ⟨e22⟩ := he
      exact Or.inr (Or.inl ⟨e1.trans ((e22.prodCongr e23).trans AddEquiv.prodAssoc)⟩)
  · exact Or.inr (Or.inr (Or.inl
      (addEquiv_zmod_of_card_prime_mul7 (p := 3) (q := 31) (by norm_num) (by norm_num) (by norm_num) h93)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (addEquiv_zmod_of_card_prime_mul7 (p := 2) (q := 47) (by norm_num) (by norm_num) (by norm_num) h94))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      (addEquiv_zmod_of_card_prime_mul7 (p := 5) (q := 19) (by norm_num) (by norm_num) (by norm_num) h95))))

end GroupClassification92To95

/-! ### Headline Theorems: `t = 7` Sharp Bound, `t ≤ 7` Infinite-Family `(3/2)·2^(n-1)`, and Exact `n = 7` Non-Elementary-2 Minimum Order -/

/-- **HEADLINE THEOREM (`t = 7` Sharp No-Order-2-Difference Bound)**:
For every finite abelian group `G` carrying a valid 7-tuple `g : Fin 7 → G` with no order-2
differences (`∀ i ≠ j, 2 • (g i - g j) ≠ 0`), **`96 ≤ |G|`** (`= (3/2) · 2^6`). -/
theorem no_two_torsion_diff_seven_ge_96 {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin 7 → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin 7, i ≠ j → 2 • (g i - g j) ≠ 0) :
    96 ≤ Fintype.card G := by
  classical
  have h92 : 92 ≤ Fintype.card G := by
    have h := no_two_torsion_diff_twentythree_sixteenths_gap 7 (by decide) g hg hno2
    omega
  by_contra hlt
  push Not at hlt
  have hinj : Function.Injective g := validTuple_injective g hg
  have hord : ∀ r s : Fin 7, r ≠ s →
      2 • (g r - g s) ≠ 0 ∧ 3 • (g r - g s) ≠ 0 ∧ 4 • (g r - g s) ≠ 0 ∧ 5 • (g r - g s) ≠ 0 := by
    intro r s hrs
    have hd0 : g r - g s ≠ 0 := sub_ne_zero.mpr (fun h => hrs (hinj h))
    have hne1 : addOrderOf (g r - g s) ≠ 1 := fun h1 => hd0 (by
      have h := addOrderOf_nsmul_eq_zero (g r - g s); rwa [h1, one_nsmul] at h)
    refine ⟨hno2 r s hrs, ?_, ?_, ?_⟩
    · intro h3
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h3
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp hdvd with h | h
      · exact hne1 h
      · have := order_three_diff_three_halves_gap (by norm_num) g hg r s h
        norm_num at this; omega
    · intro h4
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h4
      have hpos : 0 < addOrderOf (g r - g s) := (isOfFinAddOrder_of_finite _).addOrderOf_pos
      have hle : addOrderOf (g r - g s) ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
      interval_cases h : addOrderOf (g r - g s)
      · exact hne1 rfl
      · exact hno2 r s hrs (by rw [← h]; exact addOrderOf_nsmul_eq_zero _)
      · norm_num at hdvd
      · have := order_four_diff_three_halves_gap (by norm_num) g hg r s h
        norm_num at this; omega
    · intro h5
      have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h5
      rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp hdvd with h | h
      · exact hne1 h
      · have := order_five_diff_fifteen_eighths_gap (by norm_num) g hg r s h
        norm_num at this; omega
  have hord_map : ∀ {H : Type} [AddCommGroup H] (e : G ≃+ H),
      ∀ r s : Fin 7, r ≠ s →
        2 • (e (g r) - e (g s)) ≠ 0 ∧ 3 • (e (g r) - e (g s)) ≠ 0 ∧
        4 • (e (g r) - e (g s)) ≠ 0 ∧ 5 • (e (g r) - e (g s)) ≠ 0 := by
    intro H _ e r s hrs
    have hkill : ∀ k : ℕ, k • (g r - g s) ≠ 0 → k • (e (g r) - e (g s)) ≠ 0 := fun k hk h0 =>
      hk (e.injective (by simpa [map_nsmul, map_sub, map_zero] using h0))
    exact ⟨hkill 2 (hord r s hrs).1, hkill 3 (hord r s hrs).2.1,
      hkill 4 (hord r s hrs).2.2.1, hkill 5 (hord r s hrs).2.2.2⟩
  rcases classify_abelian_92_to_95 h92 (by omega) with he | he | he | he | he
  · obtain ⟨e⟩ := he
    exact T7Cert92.not_valid_ZMod92 (fun i => e (g i)) (validTuple_comp_addEquiv e hg) (hord_map e)
  · obtain ⟨e⟩ := he
    exact T7CertG92.not_valid_G92 (fun i => e (g i)) (validTuple_comp_addEquiv e hg)
      (fun r s hrs => (hord_map e r s hrs).1)
  · obtain ⟨e⟩ := he
    exact T7Cert93.not_valid_ZMod93 (fun i => e (g i)) (validTuple_comp_addEquiv e hg) (hord_map e)
  · obtain ⟨e⟩ := he
    exact T7Cert94.not_valid_ZMod94 (fun i => e (g i)) (validTuple_comp_addEquiv e hg) (hord_map e)
  · obtain ⟨e⟩ := he
    exact T7Cert95.not_valid_ZMod95 (fun i => e (g i)) (validTuple_comp_addEquiv e hg) (hord_map e)

/-- **HEADLINE THEOREM (Upgraded Infinite-Family Constant-Factor `(3/2)·2^(n-1)` Theorem for `1 ≤ t ≤ 7`)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
if `G` admits a 2-torsion quotient reduction `(V, h)` of length `1 ≤ t ≤ 7` with `|V| = 2^(n - t)`
and no order-2 differences in `G ⧸ V` (for instance, every valid tuple with at least `n - 7`
independent order-2 differences, or any `n ≤ 7`), then either `|G| = 2^(n - 1)` with
`∀ x : G, 2 • x = 0`, or **`3 * 2 ^ (n - 2) ≤ |G|`** (`|G| ≥ (3/2) · 2^(n - 1)`). -/
theorem two_torsion_reduced_three_halves_gap_le_seven {G : Type*} [AddCommGroup G] [Fintype G]
    {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    {t : ℕ} (ht1 : 1 ≤ t) (ht7 : t ≤ 7) (htn : t ≤ n)
    (V : AddSubgroup G) (h : Fin t → G ⧸ V)
    (hV_card : Nat.card V = 2 ^ (n - t))
    (hh_val : ValidTuple h)
    (hh_no2 : ∀ i j : Fin t, i ≠ j → 2 • (h i - h j) ≠ 0) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      3 * 2 ^ (n - 2) ≤ Fintype.card G := by
  classical
  by_cases ht6 : t ≤ 6
  · exact two_torsion_reduced_three_halves_gap_le_six hn g hg ht1 ht6 htn V h hV_card hh_val hh_no2
  · have ht_eq : t = 7 := by omega
    subst ht_eq
    right
    have : Fintype (G ⧸ V) := Fintype.ofFinite (G ⧸ V)
    have hLag : Fintype.card G = Fintype.card (G ⧸ V) * 2 ^ (n - 7) := by
      have h1 : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
        simpa [AddSubgroup.index_eq_card] using V.index_mul_card
      rw [hV_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact h1.symm
    have hq96 : 96 ≤ Fintype.card (G ⧸ V) := no_two_torsion_diff_seven_ge_96 h hh_val hh_no2
    have hpow : 2 ^ (n - 2) = 32 * 2 ^ (n - 7) := by
      have : n - 2 = (n - 7) + 5 := by omega
      rw [this, pow_add]; ring
    rw [hLag, hpow]
    nlinarith

/-- **HEADLINE THEOREM (Exact Minimum Non-Elementary-2 Finite Abelian Group Order at `n = 7`)**:
For `n = 7`, the exact minimum order of a non-elementary-2 finite abelian group carrying a
valid 7-tuple is **`96`** (`= 3 * 2^5`, attained by `ZMod 3 × (Fin 5 → ZMod 2)`). -/
theorem exact_non_elem2_min_order_seven :
    IsLeast {N : ℕ | ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      (∃ x : G, 2 • x ≠ 0) ∧ (∃ g : Fin 7 → G, ValidTuple g) ∧ Fintype.card G = N} 96 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨hcard, hne2, hval⟩ := sharp_three_halves_non_elem2 7 (by decide)
    exact ⟨ZMod 3 × (Fin 5 → ZMod 2), inferInstance, inferInstance, hne2,
      ⟨threeHalvesTuple 7 (by decide), hval⟩, by simp⟩
  · rintro N ⟨G, _, _, ⟨x0, hx0⟩, ⟨g, hg⟩, rfl⟩
    obtain ⟨t, ht1, ht7, V, h, hV_card, hh_val, hh_no2⟩ :=
      iterated_two_torsion_reduction 7 (by decide) g hg
    rcases two_torsion_reduced_three_halves_gap_le_seven (by decide) g hg ht1 ht7 ht7
      V h hV_card hh_val hh_no2 with ⟨_, hexp2⟩ | h96
    · exact absurd (hexp2 x0) hx0
    · exact h96

end MinModulusGap
