import MinModulusGapElevenEighths

/-!
# Unconditional `(45/32) · 2^(n-1)` (`1.40625`) Constant-Factor Lower Bound

This module pushes the universal constant-factor exponential-gap lower bound past `1.4`, from
`(11/8) · 2^(n-1) = 1.375 · 2^(n-1)` (v5.0.0) to:

$$|G| \ge \frac{45}{32} \cdot 2^{n-1} = 1.40625 \cdot 2^{n-1}$$

(capturing **81.25%** of the gap from `1` to the sharp general-abelian ceiling `3/2 · 2^(n-1)`),
across **all** non-elementary-2 finite abelian groups (`n ≥ 2`), **all** odd-order finite abelian
groups (`n ≥ 2`), and **all** cyclic groups `ℤ/Nℤ` (`n ≥ 3`), with **zero direction switching**,
**zero new `Fin 6` casework**, **zero `sorry`**, and **zero `native_decide`**.

## Key Upgrades over `MinModulusGapElevenEighths.lean`

1. **Case 4d (`(1, 1)` pair `2a_i + a_u = a_v`) Upgraded from `11/8` to `23/16 = 1.4375`**
   (`case_two_smul_one_one_twentythree_sixteenths`):
   - On `Q_00` (`L ≥ 2`), using the full reduced `2 × 2` block `{(2, 0), (2, 1), (3, 0)}` on
     `U_3 = Fin m \ {i, u, v}` (with the single exception `4a_i = a_u` closed directly via
     `L = 2, Δ = 1 ⇒ L + Δ = 3`) upgrades `∑_{Q_00} (L + Δ)` from `5/8 · h` to **`6/8 · h`**.
   - Symmetrically on `Q_11` (`Δ ≥ 2`), using the reduced block `{(0, 2), (1, 2), (0, 3)}` on `U_3`
     (with `3a_i + a_u = 0` impossible and `3a_i + a_v = 0` closed directly via `L = 1, Δ = 2 ⇒
     L + Δ = 3`) upgrades `∑_{Q_11} (L + Δ)` from `5/8 · h` to **`6/8 · h`**.
   - Combined with `∑_{Q_01} (L + Δ) ≥ 2/8 · h`, this yields `2|E|/h ≥ 14/8 = 7/4`, i.e.,
     **`23 * 2^m ≤ 16 * |G|`** (`23/16 = 1.4375`) with zero direction switching!

2. **Case 4e (No `|A| + |B| ≤ 2` pairs in `B(0, 0)`) Upgraded from `11/8` to `45/32 = 1.40625`**
   (`case_no_small_b00_fortyfive_thirtyseconds`):
   - Reusing `card_cd1Pairs22_le_three` from `MinModulusGapFiveFourths.lean`, at most `3` pairs in
     `GridPairs g i 0 0` have type `(2, 2)`, while every remaining pair has `|A| + |B| ≥ 6`
     (ratio `≤ 5/16`).
   - Thus `c(0, 0) ≤ (5/16) · h · w(0, 0) + (1/32) · h`.
   - Applying the exact 5-block integer dual certificate
     `160 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) ≤ 288`
     yields total penalty `≤ 304 · h`, hence `208 · h ≤ 256 · |E|`, i.e.,
     **`45 * 2^m ≤ 32 * |G|`** (`45/32 = 1.40625`)!
-/

namespace MinModulusGap

open scoped BigOperators

section Helpers

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma card_halfSubsets_subcube_118 (i : Fin m) (A B : Finset (Fin m))
    (hA : A ⊆ Finset.univ.erase i) (hB : B ⊆ Finset.univ.erase i) (hdisj : Disjoint A B) :
    ((HalfSubsets i).filter fun S => A ⊆ S ∧ Disjoint S B).card =
      2 ^ (m - 1 - A.card - B.card) := by
  let R := (Finset.univ.erase i) \ (A ∪ B)
  have hR_card : R.card = m - 1 - A.card - B.card := by
    have hAB_sub : A ∪ B ⊆ Finset.univ.erase i := Finset.union_subset hA hB
    rw [Finset.card_sdiff_of_subset hAB_sub, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  rw [← hR_card, ← Finset.card_powerset R]
  refine Finset.card_bij (fun S _ => S \ A) ?_ ?_ ?_
  · intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have ⟨_, hSB⟩ := (Finset.mem_filter.mp hS).2
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    refine Finset.mem_powerset.mpr fun x hx => ?_
    have ⟨hxS, hxA⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hxS), Finset.mem_univ x⟩, ?_⟩
    rw [Finset.mem_union]; rintro (h | h)
    · exact hxA h
    · exact Finset.disjoint_left.mp hSB hxS h
  · intro S₁ hS₁ S₂ hS₂ heq
    have hA₁ := (Finset.mem_filter.mp hS₁).2.1
    have hA₂ := (Finset.mem_filter.mp hS₂).2.1
    rw [← Finset.sdiff_union_of_subset hA₁, ← Finset.sdiff_union_of_subset hA₂, heq]
  · intro T hT
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.subset_union_right, ?_⟩, ?_⟩
    · rw [Finset.mem_union]; rintro (hiT | hiA)
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTR hiT)).1).1 rfl
      · exact (Finset.mem_erase.mp (hA hiA)).1 rfl
    · refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x hxT hxB => ?_, hdisj⟩
      exact (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_right _ hxB)
    · have hTA : Disjoint T A := Finset.disjoint_left.mpr fun x hxT hxA =>
        (Finset.mem_sdiff.mp (hTR hxT)).2 (Finset.mem_union_left _ hxA)
      exact Finset.union_sdiff_cancel_right hTA

private lemma ssum_inter_pair_eq (g : Fin (m + 1) → G) {u v : Fin m} {X Y : Finset (Fin m)}
    (hXY : (X.erase u).erase v = (Y.erase u).erase v) :
    ssum g X - ssum g Y = ssum g (X ∩ {u, v}) - ssum g (Y ∩ {u, v}) := by
  have hsplit : ∀ Z : Finset (Fin m), ssum g Z = ssum g ((Z.erase u).erase v) + ssum g (Z ∩ {u, v}) := by
    intro Z
    have hdisj : Disjoint ((Z.erase u).erase v) (Z ∩ {u, v}) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
      have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx1).2).1
      have hxin := (Finset.mem_inter.mp hx2).2
      rw [Finset.mem_insert, Finset.mem_singleton] at hxin
      rcases hxin with rfl | rfl <;> contradiction
    have hunion : ((Z.erase u).erase v) ∪ (Z ∩ {u, v}) = Z := by
      ext x
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton]
      by_cases hxu : x = u <;> by_cases hxv : x = v <;> tauto
    unfold ssum
    rw [← Finset.sum_union hdisj, hunion]
  rw [hsplit X, hsplit Y, hXY]
  abel

private lemma choose_even_ge6_le_five_sixteenths :
    ∀ k : ℕ, 3 ≤ k → 16 * Nat.choose (2 * k) k ≤ 5 * 2 ^ (2 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
      have h1 : (t + 1) * Nat.choose (2 * t + 2) (t + 1) = (2 * t + 2) * Nat.choose (2 * t + 1) t := by
        have h := Nat.add_one_mul_choose_eq (2 * t + 1) t
        rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, mul_comm _ (t + 1)] at h
        exact h.symm
      have h2 : (t + 1) * Nat.choose (2 * t + 1) t = (2 * t + 1) * Nat.choose (2 * t) t := by
        have hsym : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
          rw [← Nat.choose_symm (by omega : t ≤ 2 * t + 1)]; congr 1; omega
        rw [hsym]
        have h := Nat.add_one_mul_choose_eq (2 * t) t
        rw [mul_comm _ (t + 1)] at h
        exact h.symm
      have hstep : (t + 1) * Nat.choose (2 * (t + 1)) (t + 1) = 2 * (2 * t + 1) * Nat.choose (2 * t) t := by
        have hmul : (t + 1) * ((t + 1) * Nat.choose (2 * (t + 1)) (t + 1)) =
            (t + 1) * (2 * (2 * t + 1) * Nat.choose (2 * t) t) := by
          calc (t + 1) * ((t + 1) * Nat.choose (2 * (t + 1)) (t + 1))
              = (t + 1) * ((2 * t + 2) * Nat.choose (2 * t + 1) t) := by
                  rw [show 2 * (t + 1) = 2 * t + 2 by omega, h1]
            _ = (2 * t + 2) * ((t + 1) * Nat.choose (2 * t + 1) t) := by ring
            _ = (2 * t + 2) * ((2 * t + 1) * Nat.choose (2 * t) t) := by rw [h2]
            _ = (t + 1) * (2 * (2 * t + 1) * Nat.choose (2 * t) t) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t + 1) hmul
      have hpow : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
        rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
      rw [hpow]
      have hmul : (t + 1) * (16 * Nat.choose (2 * (t + 1)) (t + 1)) ≤
          (t + 1) * (5 * (4 * 2 ^ (2 * t))) := by
        calc (t + 1) * (16 * Nat.choose (2 * (t + 1)) (t + 1))
            = 16 * ((t + 1) * Nat.choose (2 * (t + 1)) (t + 1)) := by ring
          _ = 2 * (2 * t + 1) * (16 * Nat.choose (2 * t) t) := by rw [hstep]; ring
          _ ≤ 2 * (2 * t + 1) * (5 * 2 ^ (2 * t)) := Nat.mul_le_mul_left _ ih
          _ ≤ 4 * (t + 1) * (5 * 2 ^ (2 * t)) := Nat.mul_le_mul_right _ (by omega)
          _ = (t + 1) * (5 * (4 * 2 ^ (2 * t))) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < t + 1)

end Helpers

section Case4dTwentyThreeSixteenths

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Case 4d Upgraded (`(1, 1)` pair `2a_i + a_u = a_v`) ⇒ `23/16 = 1.4375`**:
With `ord(a_i) ≥ 6` and `NoTwoTorsionDiff`, reduced `2 × 2` Bollobás blocks on `Q_00`, `Q_11`, and
`Q_01` yield `23 * 2^m ≤ 16 * |G|` with **zero direction switching**! -/
theorem case_two_smul_one_one_twentythree_sixteenths (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i u v : Fin m) (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h2a : 2 • diff g i ≠ 0) (h4a : 4 • diff g i ≠ 0) (h5a : 5 • diff g i ≠ 0)
    (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v)
    (h11 : 2 • diff g i + diff g u = diff g v) :
    23 * 2 ^ m ≤ 16 * Fintype.card G := by
  let Q00 := (HalfSubsets i).filter fun S => u ∉ S ∧ v ∉ S
  let Q11 := (HalfSubsets i).filter fun S => u ∈ S ∧ v ∈ S
  let Q01 := (HalfSubsets i).filter fun S => u ∉ S ∧ v ∈ S
  let U3 := ((Finset.univ.erase i).erase u).erase v
  have hU3_card : U3.card = m - 3 := by
    simp only [U3]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  -- 1. Every `S ∈ Q00` has `L(S) ≥ 2`!
  have hQ00_L2 : ∀ S ∈ Q00, 2 ≤ holeLen g i h2a S := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have ⟨huS, hvS⟩ := (Finset.mem_filter.mp hS).2
    have hp_cd1 : ({u}, ({v} : Finset (Fin m))) ∈ CD1Pairs g i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩)),
         Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩))⟩,
        Finset.disjoint_singleton.mpr huv, by simp, by simp, by simp, by simp [ssum, h11]⟩
    have hage2 := super_age2_mem g hg i hp_cd1 hShalf (by simp [hvS]) (by simp [huS])
    have h2E : 2 • diff g i + ssum g S ∉ SigmaSet g := (Finset.mem_filter.mp hage2).2.1
    have h3E : 3 • diff g i + ssum g S ∉ SigmaSet g := (Finset.mem_filter.mp hage2).2.2
    by_contra hlt
    rcases (by omega : holeLen g i h2a S = 0 ∨ holeLen g i h2a S = 1) with h0 | h1
    · have hsp := holeLen_spec g i h2a S; rw [h0, zero_add] at hsp; exact h2E hsp
    · have hsp := holeLen_spec g i h2a S; rw [h1] at hsp; exact h3E hsp
  -- 2. Every `S ∈ Q11` has `Δ(S) ≥ 2`!
  have hQ11_D2 : ∀ S ∈ Q11, 2 ≤ defect g i h2a S := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have ⟨huS, hvS⟩ := (Finset.mem_filter.mp hS).2
    let S'' := (S.erase u).erase v
    have hvS'' : v ∉ S'' := Finset.notMem_erase v _
    have hcardS'' : S''.card + 2 = S.card := by
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem huS]
      have h2le : 2 ≤ S.card := by
        have hsub : ({u, v} : Finset (Fin m)) ⊆ S := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact huS
          · rw [Finset.mem_singleton.mp hx']; exact hvS
        have := Finset.card_le_card hsub; rw [Finset.card_pair huv] at this; exact this
      omega
    have hsumS : 2 • diff g i + ssum g S = 2 • diff g v + ssum g S'' := by
      have h1 : ssum g S = diff g u + ssum g (S.erase u) := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ huS]
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      have h2 : ssum g (S.erase u) = diff g v + ssum g S'' := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ hv_er]
      rw [h1, h2, ← add_assoc, h11, ← add_assoc, two_nsmul]
    set L := holeLen g i h2a S
    let T := retSubset g i h2a S
    have hTeq : L • diff g i + 2 • diff g v + ssum g S'' = ssum g T := by
      have h := retSubset_eq g i h2a S
      rw [add_nsmul, add_assoc, hsumS, ← add_assoc] at h
      exact h
    by_contra hlt
    have hTle := retSubset_card_le g hg i h2a hShalf
    have hTge : S''.card + L + 1 ≤ T.card := by dsimp only [defect, L, T] at hlt ⊢; omega
    let d : Fin m → ℤ := fun j =>
      (if j = i then (L : ℤ) else 0) + (if j = v then 2 else 0) +
      (if j ∈ S'' then 1 else 0) - (if j ∈ T then 1 else 0)
    have hd_ge : ∀ j, -1 ≤ d j := by intro j; dsimp only [d]; split_ifs <;> omega
    have hd_sum_le : ∑ j : Fin m, d j ≤ 1 := by
      have hcalc : ∑ j : Fin m, d j = (L : ℤ) + 2 + (S''.card : ℤ) - (T.card : ℤ) := by
        simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      omega
    have hd_val : ∑ j : Fin m, d j • diff g j = 0 := by
      have hcalc : ∑ j : Fin m, d j • diff g j =
          (L : ℤ) • diff g i + (2 : ℤ) • diff g v + ssum g S'' - ssum g T := by
        simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      rw [hcalc, natCast_zsmul, show (2 : ℤ) • diff g v = 2 • diff g v from natCast_zsmul _ 2,
        hTeq, sub_self]
    have hdv := no_valid_relation g hg d hd_ge hd_sum_le hd_val v
    simp only [d, hvi, hvS'', ↓reduceIte] at hdv
    split_ifs at hdv <;> omega
  -- Helper: subcube sum ≤ `(1/2) * 2^(m - 3) * w(P)` on `U3`!
  have hsub_le_half_w : ∀ (P : Finset (Finset (Fin m) × Finset (Fin m)))
      (red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m)),
      (∀ p ∈ P, (red p).1 ⊆ U3 ∧ (red p).2 ⊆ U3 ∧ Disjoint (red p).1 (red p).2) →
      (∀ p ∈ P, 1 ≤ (red p).1.card + (red p).2.card) →
      (∑ p ∈ P, (2 ^ (m - 3 - (red p).1.card - (red p).2.card) : ℝ)) ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) *
          ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) := by
    intro P red hsubU hne0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsu := hsubU p hp
    have hle : (red p).1.card + (red p).2.card ≤ m - 3 := by
      have hc := Finset.card_le_card (Finset.union_subset hsu.1 hsu.2.1)
      rw [Finset.card_union_of_disjoint hsu.2.2, hU3_card] at hc; exact hc
    have hch_pos : (0 : ℝ) < (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    have hpow : (2 : ℝ) ^ (m - 3 - (red p).1.card - (red p).2.card) *
        (2 : ℝ) ^ ((red p).1.card + (red p).2.card) = (2 : ℝ) ^ (m - 3) := by
      rw [← pow_add]; congr 1; omega
    have hchR : (2 : ℝ) * (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) ≤
        (2 : ℝ) ^ ((red p).1.card + (red p).2.card) := by
      exact_mod_cast choose_le_half_pow (red p).1.card (red p).2.card (hne0 p hp)
    rw [mul_one_div, le_div_iff₀ hch_pos]
    calc (2 : ℝ) ^ (m - 3 - (red p).1.card - (red p).2.card) *
          (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ)
        ≤ (2 : ℝ) ^ (m - 3 - (red p).1.card - (red p).2.card) *
          ((1 / 2 : ℝ) * (2 : ℝ) ^ ((red p).1.card + (red p).2.card)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (1 / 2 : ℝ) * ((2 : ℝ) ^ (m - 3 - (red p).1.card - (red p).2.card) *
          (2 : ℝ) ^ ((red p).1.card + (red p).2.card)) := by ring
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) := by rw [hpow]
  -- Quadrant cardinalities (`2^(m - 3)` each):
  have hQ00_c : Q00.card = 2 ^ (m - 3) := by
    have h := card_halfSubsets_subcube_118 i ∅ {u, v} (Finset.empty_subset _)
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
          · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩)
      (Finset.disjoint_empty_left _)
    have heq : Q00 = (HalfSubsets i).filter fun S => ∅ ⊆ S ∧ Disjoint S {u, v} := by
      ext S; simp [Q00]
    rw [heq, h, Finset.card_empty, Finset.card_pair huv]; exact congrArg (2 ^ ·) (by omega)
  have hQ11_c : Q11.card = 2 ^ (m - 3) := by
    have h := card_halfSubsets_subcube_118 i {u, v} ∅
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
          · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩)
      (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    have heq : Q11 = (HalfSubsets i).filter fun S => {u, v} ⊆ S ∧ Disjoint S ∅ := by
      ext S; simp [Q11, Finset.insert_subset_iff]
    rw [heq, h, Finset.card_empty, Finset.card_pair huv]; exact congrArg (2 ^ ·) (by omega)
  have hQ01_c : Q01.card = 2 ^ (m - 3) := by
    have h := card_halfSubsets_subcube_118 i {v} {u}
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩))
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩))
      (Finset.disjoint_singleton.mpr huv.symm)
    have heq : Q01 = (HalfSubsets i).filter fun S => {v} ⊆ S ∧ Disjoint S {u} := by
      ext S; simp [Q01, and_comm]
    rw [heq, h, Finset.card_singleton, Finset.card_singleton]; exact congrArg (2 ^ ·) (by omega)
  -- 3. Upgraded `Q_00` bound: `3 * Q00.card ≤ ∑ S ∈ Q00, (L + Δ)`!
  have hsum_Q00 : 3 * Q00.card ≤ ∑ S ∈ Q00, (holeLen g i h2a S + defect g i h2a S) := by
    by_cases h4u : 4 • diff g i = diff g u
    · -- Exception `4a_i = a_u`: every `S ∈ Q00` has `L = 2`, `T = insert u S`, `Δ = 1` ⇒ `L + Δ = 3`!
      calc 3 * Q00.card = ∑ _S ∈ Q00, 3 := by simp [mul_comm]
        _ ≤ ∑ S ∈ Q00, (holeLen g i h2a S + defect g i h2a S) := Finset.sum_le_sum fun S hS => by
            have hShalf := (Finset.mem_filter.mp hS).1
            have ⟨huS, _⟩ := (Finset.mem_filter.mp hS).2
            have hLge2 := hQ00_L2 S hS
            have h4S : (2 + 2) • diff g i + ssum g S = ssum g (insert u S) := by
              unfold ssum; rw [Finset.sum_insert huS, show (2 + 2 : ℕ) = 4 by rfl, h4u]
            have hLle2 : holeLen g i h2a S ≤ 2 :=
              holeLen_le_of_mem g i h2a S (by rw [h4S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hLeq2 : holeLen g i h2a S = 2 := by omega
            have hTeq : retSubset g i h2a S = insert u S := by
              have h := retSubset_eq g i h2a S; rw [hLeq2] at h
              exact ssum_injective g hg (h.symm.trans h4S)
            have hD1 : defect g i h2a S = 1 := by
              unfold defect; rw [hLeq2, hTeq, Finset.card_insert_of_notMem huS]; omega
            omega
    · -- Generic case `4a_i ≠ a_u`: reduced `{(2, 0), (2, 1), (3, 0)}` Bollobás on `U3`!
      let red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) :=
        fun p => (p.1, (p.2.erase u).erase v)
      let P20 := (GridPairs g i 2 0).filter fun p => u ∉ p.1 ∧ v ∉ p.1
      let P21 := (GridPairs g i 2 1).filter fun p => u ∉ p.1 ∧ v ∉ p.1
      let P30 := (GridPairs g i 3 0).filter fun p => u ∉ p.1 ∧ v ∉ p.1
      let P := (P20 ∪ P21) ∪ P30
      have hd20_21 : Disjoint P20 P21 :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
            (gridPairs_disjoint_of_ne_D g i 2 0 1 (by decide)))
      have hd2_3 : Disjoint (P20 ∪ P21) P30 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
              (gridPairs_disjoint_of_L_succ g i h2a 2 0 0)),
           Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
              (gridPairs_disjoint_of_L_succ g i h2a 2 1 0))⟩
      have hmem_LD : ∀ {p}, p ∈ P →
          (∃ L D, (L = 2 ∧ D = 0 ∨ L = 2 ∧ D = 1 ∨ L = 3 ∧ D = 0) ∧
            p ∈ GridPairs g i L D) ∧ u ∉ p.1 ∧ v ∉ p.1 := by
        intro p hp
        simp only [P, Finset.mem_union] at hp
        rcases hp with (h | h) | h
        · exact ⟨⟨2, 0, Or.inl ⟨rfl, rfl⟩, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
        · exact ⟨⟨2, 1, Or.inr (Or.inl ⟨rfl, rfl⟩), (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
        · exact ⟨⟨3, 0, Or.inr (Or.inr ⟨rfl, rfl⟩), (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
      have hinj : Set.InjOn red P := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only [red] at heq
        have hA : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
        have hBer : (p₁.2.erase u).erase v = (p₂.2.erase u).erase v := (Prod.mk.inj heq).2
        obtain ⟨⟨L₁, D₁, hLD₁, hgp₁⟩, _, _⟩ := hmem_LD hp₁
        obtain ⟨⟨L₂, D₂, hLD₂, hgp₂⟩, _, _⟩ := hmem_LD hp₂
        have heq₁ := (Finset.mem_filter.mp hgp₁).2.2.2
        have heq₂ := (Finset.mem_filter.mp hgp₂).2.2.2
        by_cases hL : L₁ = L₂
        · subst hL
          exact Prod.ext hA (ssum_injective g hg (heq₁.symm.trans (hA ▸ heq₂)))
        · exfalso
          have hsub_eq := ssum_inter_pair_eq (g := g) hBer
          have haux : ∀ (X Y : Finset (Fin m)),
              X ⊆ {u, v} → Y ⊆ {u, v} → ssum g X - ssum g Y = diff g i → False := by
            intro X Y hX hY hdiff
            have hiY : i ∉ Y := fun hi => by
              have := hY hi; rw [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h; exact hui h.symm; exact hvi h.symm
            have hins : ssum g (insert i Y) = ssum g X := by
              unfold ssum at hdiff ⊢; rw [Finset.sum_insert hiY]
              exact eq_of_sub_eq_zero (by rw [← hdiff]; abel)
            have hiX : i ∈ X := (ssum_injective g hg hins) ▸ Finset.mem_insert_self i Y
            have := hX hiX; rw [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h; exact hui h.symm; exact hvi h.symm
          rcases hLD₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hLD₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals try exact hL rfl
          · refine haux (p₂.2 ∩ {u, v}) (p₁.2 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₂.2 - ssum g p₁.2 = diff g i := by
              rw [← heq₁, ← heq₂, hA, show (3 + 2 : ℕ) = 1 + (2 + 2) by rfl, add_nsmul, one_nsmul]; abel
            have h2 := ssum_inter_pair_eq (g := g) hBer.symm
            rw [← h2, h1]
          · refine haux (p₂.2 ∩ {u, v}) (p₁.2 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₂.2 - ssum g p₁.2 = diff g i := by
              rw [← heq₁, ← heq₂, hA, show (3 + 2 : ℕ) = 1 + (2 + 2) by rfl, add_nsmul, one_nsmul]; abel
            have h2 := ssum_inter_pair_eq (g := g) hBer.symm
            rw [← h2, h1]
          · refine haux (p₁.2 ∩ {u, v}) (p₂.2 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₁.2 - ssum g p₂.2 = diff g i := by
              rw [← heq₁, ← heq₂, hA, show (3 + 2 : ℕ) = 1 + (2 + 2) by rfl, add_nsmul, one_nsmul]; abel
            rw [← hsub_eq, h1]
          · refine haux (p₁.2 ∩ {u, v}) (p₂.2 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₁.2 - ssum g p₂.2 = diff g i := by
              rw [← heq₁, ← heq₂, hA, show (3 + 2 : ℕ) = 1 + (2 + 2) by rfl, add_nsmul, one_nsmul]; abel
            rw [← hsub_eq, h1]
      have hsubU : ∀ p ∈ P, (red p).1 ⊆ U3 ∧ (red p).2 ⊆ U3 ∧ Disjoint (red p).1 (red p).2 := by
        intro p hp
        obtain ⟨⟨_, _, _, hgp⟩, hup1, hvp1⟩ := hmem_LD hp
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hgp).1
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hvp1 (h ▸ hx),
            Finset.mem_erase.mpr ⟨fun h => hup1 (h ▸ hx), Finset.mem_powerset.mp hmem.1 hx⟩⟩,
          fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
              Finset.mem_powerset.mp hmem.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))⟩⟩,
          Finset.disjoint_of_subset_right
            (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (Finset.mem_filter.mp hgp).2.1⟩
      have hne0 : ∀ p ∈ P, 1 ≤ (red p).1.card + (red p).2.card := by
        intro p hp
        by_contra h0
        dsimp only [red] at h0
        have hA0 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hBsub : p.2 ⊆ {u, v} := by
          intro x hx; by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hx' : x ∈ (p.2.erase u).erase v := Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
          exact Finset.notMem_empty x (Finset.card_eq_zero.mp (by omega : ((p.2.erase u).erase v).card = 0) ▸ hx')
        obtain ⟨⟨L, D, hLD, hgp⟩, _, _⟩ := hmem_LD hp
        have hdiff := (Finset.mem_filter.mp hgp).2.2.1
        have heq := (Finset.mem_filter.mp hgp).2.2.2
        have hAc : p.1.card = 0 := by rw [hA0]; rfl
        rcases hLD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hBeq : p.2 = {u, v} := Finset.eq_of_subset_of_card_le hBsub (by rw [Finset.card_pair huv]; omega)
          rw [hA0, hBeq, ssum, ssum, Finset.sum_empty, add_zero, Finset.sum_pair huv] at heq
          have h2eq : 2 • (g i.succ - g u.succ) = 0 := by
            have hsub : g i.succ - g u.succ = diff g i - diff g u := by simp [diff]
            rw [hsub, two_nsmul]
            have h4 : 4 • diff g i = 2 • diff g i + 2 • diff g i := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]
            have h2d : 2 • diff g i = diff g i + diff g i := two_nsmul _
            have h1 : diff g u + (2 • diff g i + diff g u) = 2 • diff g i + 2 • diff g i := by
              rw [h11, ← heq, h4]
            have h2 : 2 • diff g i = diff g u + diff g u := (add_left_cancel
              (show 2 • diff g i + (diff g u + diff g u) = 2 • diff g i + 2 • diff g i by
                calc 2 • diff g i + (diff g u + diff g u) = diff g u + (2 • diff g i + diff g u) := by abel
                  _ = 2 • diff g i + 2 • diff g i := h1)).symm
            have h2i : diff g i + diff g i = diff g u + diff g u := h2d.symm.trans h2
            calc (diff g i - diff g u) + (diff g i - diff g u)
                = (diff g i + diff g i) - (diff g u + diff g u) := by abel
              _ = 0 := by rw [h2i, sub_self]
          exact hno2 i.succ u.succ (fun h => hui.symm (Fin.succ_injective _ h)) h2eq
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : p.2.card = 1)
          have hxin : x ∈ ({u, v} : Finset (Fin m)) := hBsub (hx ▸ Finset.mem_singleton_self x)
          rw [Finset.mem_insert, Finset.mem_singleton] at hxin
          simp only [hA0, hx, ssum, Finset.sum_empty, add_zero, Finset.sum_singleton] at heq
          rcases hxin with rfl | rfl
          · exact h4u heq
          · have h2u : 2 • diff g i + ssum g ∅ = ssum g {u} := by
              simp only [ssum, Finset.sum_empty, add_zero, Finset.sum_singleton]
              exact add_left_cancel (show 2 • diff g i + 2 • diff g i = 2 • diff g i + diff g u by
                rw [← add_nsmul, h11]; exact heq)
            have hld := level_drop g hg i (Finset.notMem_empty i) (by simp [hui.symm]) h2u
            simp at hld
        · have hle2 := Finset.card_le_card hBsub; rw [Finset.card_pair huv] at hle2; omega
      have hbol : ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) ≤ 1 := by
        have hsum_img : ∑ q ∈ P.image red, (1 : ℝ) / (Nat.choose (q.1.card + q.2.card) q.1.card : ℝ) =
            ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) :=
          Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
        rw [← hsum_img]
        refine bollobas_two_families U3.card U3 rfl (P.image red)
          (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hsubU p hp)
          (fun q₁ hq₁ q₂ hq₂ hne => by
            rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
            rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
            obtain ⟨⟨L₁, D₁, hLD₁, hgp₁⟩, hup₁, hvp₁⟩ := hmem_LD hp₁
            obtain ⟨⟨L₂, D₂, hLD₂, hgp₂⟩, _, _⟩ := hmem_LD hp₂
            have hne_p : L₂ ≠ L₁ ∨ p₂ ≠ p₁ := by
              right; intro h; exact hne (by rw [h])
            have hcr := gridBlock_cross_nonempty g hg i hgp₂ hgp₁
              (by rcases hLD₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases hLD₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
              (by rcases hLD₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases hLD₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
              hne_p
            obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hcr
            exact Finset.not_disjoint_iff.mpr ⟨x, hx1,
              Finset.mem_erase.mpr ⟨fun h => hvp₁ (h ▸ hx1),
                Finset.mem_erase.mpr ⟨fun h => hup₁ (h ▸ hx1), hx2⟩⟩⟩)
      have hcov_cell : ∀ (L D : ℕ) (Pcell : Finset (Finset (Fin m) × Finset (Fin m))),
          Pcell = (GridPairs g i L D).filter (fun p => u ∉ p.1 ∧ v ∉ p.1) →
          (Q00 ∩ GridClass g i h2a L D).card ≤ ∑ p ∈ Pcell, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
        intro L D Pcell hPeq
        subst hPeq
        have hsub : Q00 ∩ GridClass g i h2a L D ⊆
            ((GridPairs g i L D).filter fun p => u ∉ p.1 ∧ v ∉ p.1).biUnion
              fun p => Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
          intro S hS
          have hSQ := (Finset.mem_inter.mp hS).1
          have hSG := (Finset.mem_inter.mp hS).2
          have hShalf := (Finset.mem_filter.mp hSQ).1
          have ⟨huS, hvS⟩ := (Finset.mem_filter.mp hSQ).2
          have ⟨hSL, hSD⟩ := (Finset.mem_filter.mp hSG).2
          have hgp := pair_mem_gridPairs g hg i h2a hShalf
          rw [hSL, hSD] at hgp
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hgp, fun h => huS (Finset.mem_sdiff.mp h).1,
            fun h => hvS (Finset.mem_sdiff.mp h).1⟩, Finset.mem_filter.mpr ⟨hSQ, Finset.sdiff_subset,
            Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp hx).2⟩⟩
        calc (Q00 ∩ GridClass g i h2a L D).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ p ∈ (GridPairs g i L D).filter (fun p => u ∉ p.1 ∧ v ∉ p.1),
                (Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ (GridPairs g i L D).filter (fun p => u ∉ p.1 ∧ v ∉ p.1),
                2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpG := (Finset.mem_filter.mp hp).1
              have ⟨hup1, hvp1⟩ := (Finset.mem_filter.mp hp).2
              have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpG).1
              let B' := insert u (insert v (red p).2)
              have hsub_f : (Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2) ⊆
                  (HalfSubsets i).filter fun S => (red p).1 ⊆ S ∧ Disjoint S B' := by
                intro S hS
                have hSQ := (Finset.mem_filter.mp hS).1
                have ⟨hA, hB⟩ := (Finset.mem_filter.mp hS).2
                refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSQ).1, hA, Finset.disjoint_right.mpr fun x hx => ?_⟩
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact (Finset.mem_filter.mp hSQ).2.1
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact (Finset.mem_filter.mp hSQ).2.2
                  · exact Finset.disjoint_right.mp hB (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
              have hcard_B' : B'.card = (red p).2.card + 2 := by
                have hu_r : u ∉ (red p).2 := fun h => (Finset.notMem_erase u p.2) (Finset.mem_of_mem_erase h)
                have hv_r : v ∉ (red p).2 := Finset.notMem_erase v _
                rw [Finset.card_insert_of_notMem (by simp [huv, hu_r]), Finset.card_insert_of_notMem hv_r]
              have hdisj_r : Disjoint (red p).1 B' := Finset.disjoint_right.mpr fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact hup1
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact hvp1
                  · exact Finset.disjoint_right.mp (Finset.mem_filter.mp hpG).2.1
                      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
              have hB'_sub : B' ⊆ Finset.univ.erase i := fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩
                  · exact Finset.mem_powerset.mp hmem.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
              calc (Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card
                  ≤ ((HalfSubsets i).filter fun S => (red p).1 ⊆ S ∧ Disjoint S B').card := Finset.card_le_card hsub_f
                _ = 2 ^ (m - 1 - (red p).1.card - B'.card) :=
                      card_halfSubsets_subcube_118 i (red p).1 B' (Finset.mem_powerset.mp hmem.1) hB'_sub hdisj_r
                _ = 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by rw [hcard_B']; congr 1; omega
      have hpen_le : 2 * (Q00 ∩ GridClass g i h2a 2 0).card +
          (Q00 ∩ GridClass g i h2a 2 1).card + (Q00 ∩ GridClass g i h2a 3 0).card ≤ 2 ^ (m - 3) := by
        let w : Finset (Finset (Fin m) × Finset (Fin m)) → ℝ := fun S =>
          ∑ p ∈ S, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ)
        have hP20_le : ((Q00 ∩ GridClass g i h2a 2 0).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * w P20 :=
          le_trans (by exact_mod_cast hcov_cell 2 0 P20 rfl)
            (hsub_le_half_w P20 red (fun p hp => hsubU p (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
              (fun p hp => hne0 p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))))
        have hP21_le : ((Q00 ∩ GridClass g i h2a 2 1).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * w P21 :=
          le_trans (by exact_mod_cast hcov_cell 2 1 P21 rfl)
            (hsub_le_half_w P21 red (fun p hp => hsubU p (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
              (fun p hp => hne0 p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))))
        have hP30_le : ((Q00 ∩ GridClass g i h2a 3 0).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * w P30 :=
          le_trans (by exact_mod_cast hcov_cell 3 0 P30 rfl)
            (hsub_le_half_w P30 red (fun p hp => hsubU p (Finset.mem_union_right _ hp))
              (fun p hp => hne0 p (Finset.mem_union_right _ hp)))
        have hw_sum : w P20 + w P21 + w P30 ≤ 1 := by
          dsimp only [w]
          rw [← Finset.sum_union hd20_21, ← Finset.sum_union hd2_3]
          exact hbol
        have hw_nn : 0 ≤ w P21 ∧ 0 ≤ w P30 :=
          ⟨Finset.sum_nonneg fun _ _ => by positivity, Finset.sum_nonneg fun _ _ => by positivity⟩
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 3) := by positivity
        have hR : ((2 * (Q00 ∩ GridClass g i h2a 2 0).card +
            (Q00 ∩ GridClass g i h2a 2 1).card + (Q00 ∩ GridClass g i h2a 3 0).card : ℕ) : ℝ) ≤
            ((2 ^ (m - 3) : ℕ) : ℝ) := by
          push_cast
          have h1 : (2 : ℝ) ^ (m - 3) * (w P20 + (1 / 2 : ℝ) * w P21 + (1 / 2 : ℝ) * w P30) ≤
              (2 : ℝ) ^ (m - 3) * 1 := mul_le_mul_of_nonneg_left (by linarith) hpow_nn
          linarith
        exact_mod_cast hR
      have hpt : ∀ S ∈ Q00, 4 ≤ (holeLen g i h2a S + defect g i h2a S) +
          ((if S ∈ GridClass g i h2a 2 0 then 2 else 0) +
           (if S ∈ GridClass g i h2a 2 1 then 1 else 0) +
           (if S ∈ GridClass g i h2a 3 0 then 1 else 0)) := by
        intro S hS
        have hL2 := hQ00_L2 S hS
        have hShalf := (Finset.mem_filter.mp hS).1
        by_cases h4 : 4 ≤ holeLen g i h2a S + defect g i h2a S
        · omega
        · have hLle : holeLen g i h2a S = 2 ∨ holeLen g i h2a S = 3 := by omega
          rcases hLle with hL2' | hL3'
          · rcases (by omega : defect g i h2a S = 0 ∨ defect g i h2a S = 1) with hD0 | hD1
            · have hm : S ∈ GridClass g i h2a 2 0 := Finset.mem_filter.mpr ⟨hShalf, hL2', hD0⟩
              simp [hm]; omega
            · have hm : S ∈ GridClass g i h2a 2 1 := Finset.mem_filter.mpr ⟨hShalf, hL2', hD1⟩
              simp [hm]; omega
          · have hD0 : defect g i h2a S = 0 := by omega
            have hm : S ∈ GridClass g i h2a 3 0 := Finset.mem_filter.mpr ⟨hShalf, hL3', hD0⟩
            simp [hm]; omega
      have hsum_pt := Finset.sum_le_sum hpt
      have hite_card : ∀ (L D k : ℕ), ∑ S ∈ Q00, (if S ∈ GridClass g i h2a L D then k else 0) =
          k * (Q00 ∩ GridClass g i h2a L D).card := by
        intro L D k
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
          Finset.filter_mem_eq_inter]
      simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, hite_card, one_mul] at hsum_pt
      rw [← Finset.sum_add_distrib] at hsum_pt
      omega
  -- 4. Upgraded `Q_11` bound: `3 * Q11.card ≤ ∑ S ∈ Q11, (L + Δ)`!
  have hsum_Q11 : 3 * Q11.card ≤ ∑ S ∈ Q11, (holeLen g i h2a S + defect g i h2a S) := by
    by_cases h3v : 3 • diff g i + diff g v = 0
    · -- Exception `3a_i + a_v = 0`: every `S ∈ Q11` has `L = 1`, `T = S.erase v`, `Δ = 2` ⇒ `L + Δ = 3`!
      calc 3 * Q11.card = ∑ _S ∈ Q11, 3 := by simp [mul_comm]
        _ ≤ ∑ S ∈ Q11, (holeLen g i h2a S + defect g i h2a S) := Finset.sum_le_sum fun S hS => by
            have hShalf := (Finset.mem_filter.mp hS).1
            have ⟨_, hvS⟩ := (Finset.mem_filter.mp hS).2
            have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
            have h3S : (1 + 2) • diff g i + ssum g S = ssum g (S.erase v) := by
              have hsp : ssum g S = diff g v + ssum g (S.erase v) := by
                unfold ssum; rw [← Finset.add_sum_erase _ _ hvS]
              rw [hsp, ← add_assoc, show (1 + 2 : ℕ) = 3 by rfl, h3v, zero_add]
            have hLle1 : holeLen g i h2a S ≤ 1 :=
              holeLen_le_of_mem g i h2a S (by rw [h3S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hLne0 : holeLen g i h2a S ≠ 0 := by
              intro h0
              have hThalf := retSubset_mem_half g hg i h2a hShalf
              have hiT : i ∉ retSubset g i h2a S := (Finset.mem_filter.mp hThalf).2
              have heq := retSubset_eq g i h2a S; rw [h0, zero_add] at heq
              have hadd : diff g i + ssum g (retSubset g i h2a S) = ssum g (S.erase v) := by
                rw [← heq, ← add_assoc, show diff g i + 2 • diff g i = (1 + 2) • diff g i by
                  rw [add_nsmul, one_nsmul], h3S]
              have hins : ssum g (insert i (retSubset g i h2a S)) = ssum g (S.erase v) := by
                unfold ssum; rw [Finset.sum_insert hiT]; exact hadd
              have hi_in : i ∈ S.erase v := (ssum_injective g hg hins) ▸ Finset.mem_insert_self i _
              exact hiS (Finset.mem_of_mem_erase hi_in)
            have hLeq1 : holeLen g i h2a S = 1 := by omega
            have hTeq : retSubset g i h2a S = S.erase v := by
              have h := retSubset_eq g i h2a S; rw [hLeq1] at h
              exact ssum_injective g hg (h.symm.trans h3S)
            have hD2 : defect g i h2a S = 2 := by
              have h1le : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
              unfold defect; rw [hLeq1, hTeq, Finset.card_erase_of_mem hvS]; omega
            omega
    · -- Generic case `3a_i + a_v ≠ 0`: reduced `{(0, 2), (1, 2), (0, 3)}` Bollobás on `U3`!
      let red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) :=
        fun p => ((p.1.erase u).erase v, p.2)
      let P02 := (GridPairs g i 0 2).filter fun p => u ∉ p.2 ∧ v ∉ p.2
      let P12 := (GridPairs g i 1 2).filter fun p => u ∉ p.2 ∧ v ∉ p.2
      let P03 := (GridPairs g i 0 3).filter fun p => u ∉ p.2 ∧ v ∉ p.2
      let P := (P02 ∪ P12) ∪ P03
      have hd02_12 : Disjoint P02 P12 :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
            (gridPairs_disjoint_of_L_succ g i h2a 0 2 2))
      have hd2_3 : Disjoint (P02 ∪ P12) P03 :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
              (gridPairs_disjoint_of_ne_D g i 0 2 3 (by decide))),
           Finset.disjoint_of_subset_left (Finset.filter_subset _ _)
            (Finset.disjoint_of_subset_right (Finset.filter_subset _ _)
              (Disjoint.symm (gridPairs_disjoint_of_L_succ g i h2a 0 3 2)))⟩
      have hmem_LD : ∀ {p}, p ∈ P →
          (∃ L D, (L = 0 ∧ D = 2 ∨ L = 1 ∧ D = 2 ∨ L = 0 ∧ D = 3) ∧
            p ∈ GridPairs g i L D) ∧ u ∉ p.2 ∧ v ∉ p.2 := by
        intro p hp
        simp only [P, Finset.mem_union] at hp
        rcases hp with (h | h) | h
        · exact ⟨⟨0, 2, Or.inl ⟨rfl, rfl⟩, (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
        · exact ⟨⟨1, 2, Or.inr (Or.inl ⟨rfl, rfl⟩), (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
        · exact ⟨⟨0, 3, Or.inr (Or.inr ⟨rfl, rfl⟩), (Finset.mem_filter.mp h).1⟩, (Finset.mem_filter.mp h).2⟩
      have hinj : Set.InjOn red P := by
        intro p₁ hp₁ p₂ hp₂ heq
        dsimp only [red] at heq
        have hAer : (p₁.1.erase u).erase v = (p₂.1.erase u).erase v := (Prod.mk.inj heq).1
        have hB : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
        obtain ⟨⟨L₁, D₁, hLD₁, hgp₁⟩, _, _⟩ := hmem_LD hp₁
        obtain ⟨⟨L₂, D₂, hLD₂, hgp₂⟩, _, _⟩ := hmem_LD hp₂
        have heq₁ := (Finset.mem_filter.mp hgp₁).2.2.2
        have heq₂ := (Finset.mem_filter.mp hgp₂).2.2.2
        by_cases hL : L₁ = L₂
        · subst hL
          exact Prod.ext (ssum_injective g hg (add_left_cancel (heq₁.trans (hB ▸ heq₂.symm)))) hB
        · exfalso
          have hsub_eq := ssum_inter_pair_eq (g := g) hAer
          have haux : ∀ (X Y : Finset (Fin m)),
              X ⊆ {u, v} → Y ⊆ {u, v} → ssum g X - ssum g Y = diff g i → False := by
            intro X Y hX hY hdiff
            have hiY : i ∉ Y := fun hi => by
              have := hY hi; rw [Finset.mem_insert, Finset.mem_singleton] at this
              rcases this with h | h; exact hui h.symm; exact hvi h.symm
            have hins : ssum g (insert i Y) = ssum g X := by
              unfold ssum at hdiff ⊢; rw [Finset.sum_insert hiY]
              exact eq_of_sub_eq_zero (by rw [← hdiff]; abel)
            have hiX : i ∈ X := (ssum_injective g hg hins) ▸ Finset.mem_insert_self i Y
            have := hX hiX; rw [Finset.mem_insert, Finset.mem_singleton] at this
            rcases this with h | h; exact hui h.symm; exact hvi h.symm
          have h3eq : (1 + 2 : ℕ) • diff g i = diff g i + (0 + 2) • diff g i := by
            rw [show (1 + 2 : ℕ) = 1 + (0 + 2) by rfl, add_nsmul, one_nsmul]
          rcases hLD₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases hLD₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals try exact hL rfl
          · refine haux (p₁.1 ∩ {u, v}) (p₂.1 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₁.1 - ssum g p₂.1 = diff g i := by
              have hc : (0 + 2) • diff g i + ssum g p₁.1 = (1 + 2) • diff g i + ssum g p₂.1 :=
                heq₁.trans (hB ▸ heq₂.symm)
              rw [h3eq] at hc
              exact eq_of_sub_eq_zero (by
                calc ssum g p₁.1 - ssum g p₂.1 - diff g i
                    = ((0 + 2) • diff g i + ssum g p₁.1) - (diff g i + (0 + 2) • diff g i + ssum g p₂.1) := by abel
                  _ = 0 := by rw [hc, sub_self])
            rw [← hsub_eq, h1]
          · refine haux (p₂.1 ∩ {u, v}) (p₁.1 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₂.1 - ssum g p₁.1 = diff g i := by
              have hc : (0 + 2) • diff g i + ssum g p₂.1 = (1 + 2) • diff g i + ssum g p₁.1 :=
                heq₂.trans (hB.symm ▸ heq₁.symm)
              rw [h3eq] at hc
              exact eq_of_sub_eq_zero (by
                calc ssum g p₂.1 - ssum g p₁.1 - diff g i
                    = ((0 + 2) • diff g i + ssum g p₂.1) - (diff g i + (0 + 2) • diff g i + ssum g p₁.1) := by abel
                  _ = 0 := by rw [hc, sub_self])
            have h2 := ssum_inter_pair_eq (g := g) hAer.symm
            rw [← h2, h1]
          · refine haux (p₂.1 ∩ {u, v}) (p₁.1 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₂.1 - ssum g p₁.1 = diff g i := by
              have hc : (0 + 2) • diff g i + ssum g p₂.1 = (1 + 2) • diff g i + ssum g p₁.1 :=
                heq₂.trans (hB.symm ▸ heq₁.symm)
              rw [h3eq] at hc
              exact eq_of_sub_eq_zero (by
                calc ssum g p₂.1 - ssum g p₁.1 - diff g i
                    = ((0 + 2) • diff g i + ssum g p₂.1) - (diff g i + (0 + 2) • diff g i + ssum g p₁.1) := by abel
                  _ = 0 := by rw [hc, sub_self])
            have h2 := ssum_inter_pair_eq (g := g) hAer.symm
            rw [← h2, h1]
          · refine haux (p₁.1 ∩ {u, v}) (p₂.1 ∩ {u, v}) Finset.inter_subset_right Finset.inter_subset_right ?_
            have h1 : ssum g p₁.1 - ssum g p₂.1 = diff g i := by
              have hc : (0 + 2) • diff g i + ssum g p₁.1 = (1 + 2) • diff g i + ssum g p₂.1 :=
                heq₁.trans (hB ▸ heq₂.symm)
              rw [h3eq] at hc
              exact eq_of_sub_eq_zero (by
                calc ssum g p₁.1 - ssum g p₂.1 - diff g i
                    = ((0 + 2) • diff g i + ssum g p₁.1) - (diff g i + (0 + 2) • diff g i + ssum g p₂.1) := by abel
                  _ = 0 := by rw [hc, sub_self])
            rw [← hsub_eq, h1]
      have hsubU : ∀ p ∈ P, (red p).1 ⊆ U3 ∧ (red p).2 ⊆ U3 ∧ Disjoint (red p).1 (red p).2 := by
        intro p hp
        obtain ⟨⟨_, _, _, hgp⟩, hup2, hvp2⟩ := hmem_LD hp
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hgp).1
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
              Finset.mem_powerset.mp hmem.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))⟩⟩,
          fun x hx => Finset.mem_erase.mpr ⟨fun h => hvp2 (h ▸ hx),
            Finset.mem_erase.mpr ⟨fun h => hup2 (h ▸ hx), Finset.mem_powerset.mp hmem.2 hx⟩⟩,
          Finset.disjoint_of_subset_left
            (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
            (Finset.mem_filter.mp hgp).2.1⟩
      have hne0 : ∀ p ∈ P, 1 ≤ (red p).1.card + (red p).2.card := by
        intro p hp
        by_contra h0
        dsimp only [red] at h0
        have hB0 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hAsub : p.1 ⊆ {u, v} := by
          intro x hx; by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hx' : x ∈ (p.1.erase u).erase v := Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
          exact Finset.notMem_empty x (Finset.card_eq_zero.mp (by omega : ((p.1.erase u).erase v).card = 0) ▸ hx')
        obtain ⟨⟨L, D, hLD, hgp⟩, _, _⟩ := hmem_LD hp
        have hdiff := (Finset.mem_filter.mp hgp).2.2.1
        have heq := (Finset.mem_filter.mp hgp).2.2.2
        have hBc : p.2.card = 0 := by rw [hB0]; rfl
        rcases hLD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hAeq : p.1 = {u, v} := Finset.eq_of_subset_of_card_le hAsub (by rw [Finset.card_pair huv]; omega)
          rw [hAeq, hB0, ssum, ssum, Finset.sum_empty, Finset.sum_pair huv, zero_add] at heq
          have h2v : 2 • (g v.succ - g 0) = 0 := by
            have h1 : 2 • diff g i + diff g u + diff g v = 0 := by rw [add_assoc]; exact heq
            rw [h11, ← two_nsmul] at h1; exact h1
          exact hno2 v.succ 0 (Fin.succ_ne_zero v) h2v
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : p.1.card = 1)
          have hxin : x ∈ ({u, v} : Finset (Fin m)) := hAsub (hx ▸ Finset.mem_singleton_self x)
          rw [Finset.mem_insert, Finset.mem_singleton] at hxin
          simp only [hx, hB0, ssum, Finset.sum_empty, Finset.sum_singleton] at heq
          rcases hxin with rfl | rfl
          · have hiv : ssum g {i, v} = ssum g ∅ := by
              rw [ssum, ssum, Finset.sum_pair hvi.symm, Finset.sum_empty]
              rw [← h11, ← add_assoc, show diff g i + 2 • diff g i = 3 • diff g i by
                rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]]
              exact heq
            exact Finset.notMem_empty i ((ssum_injective g hg hiv) ▸ Finset.mem_insert_self i _)
          · exact h3v heq
        · have hle2 := Finset.card_le_card hAsub; rw [Finset.card_pair huv] at hle2; omega
      have hbol : ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) ≤ 1 := by
        have hsum_img : ∑ q ∈ P.image red, (1 : ℝ) / (Nat.choose (q.1.card + q.2.card) q.1.card : ℝ) =
            ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) :=
          Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
        rw [← hsum_img]
        refine bollobas_two_families U3.card U3 rfl (P.image red)
          (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hsubU p hp)
          (fun q₁ hq₁ q₂ hq₂ hne => by
            rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
            rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
            obtain ⟨⟨L₁, D₁, hLD₁, hgp₁⟩, _, _⟩ := hmem_LD hp₁
            obtain ⟨⟨L₂, D₂, hLD₂, hgp₂⟩, hup₂, hvp₂⟩ := hmem_LD hp₂
            have hne_p : L₂ ≠ L₁ ∨ p₂ ≠ p₁ := Or.inr fun h => hne (by rw [h])
            have hcr := gridBlock_cross_nonempty g hg i hgp₂ hgp₁
              (by rcases hLD₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases hLD₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
              (by rcases hLD₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    rcases hLD₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega)
              hne_p
            obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hcr
            exact Finset.not_disjoint_iff.mpr ⟨x,
              Finset.mem_erase.mpr ⟨fun h => hvp₂ (h ▸ hx2),
                Finset.mem_erase.mpr ⟨fun h => hup₂ (h ▸ hx2), hx1⟩⟩, hx2⟩)
      have hcov_cell : ∀ (L D : ℕ) (Pcell : Finset (Finset (Fin m) × Finset (Fin m))),
          Pcell = (GridPairs g i L D).filter (fun p => u ∉ p.2 ∧ v ∉ p.2) →
          (Q11 ∩ GridClass g i h2a L D).card ≤ ∑ p ∈ Pcell, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
        intro L D Pcell hPeq
        subst hPeq
        have hsub : Q11 ∩ GridClass g i h2a L D ⊆
            ((GridPairs g i L D).filter fun p => u ∉ p.2 ∧ v ∉ p.2).biUnion
              fun p => Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
          intro S hS
          have hSQ := (Finset.mem_inter.mp hS).1
          have hSG := (Finset.mem_inter.mp hS).2
          have hShalf := (Finset.mem_filter.mp hSQ).1
          have ⟨huS, hvS⟩ := (Finset.mem_filter.mp hSQ).2
          have ⟨hSL, hSD⟩ := (Finset.mem_filter.mp hSG).2
          have hgp := pair_mem_gridPairs g hg i h2a hShalf
          rw [hSL, hSD] at hgp
          exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hgp, fun h => (Finset.mem_sdiff.mp h).2 huS,
            fun h => (Finset.mem_sdiff.mp h).2 hvS⟩, Finset.mem_filter.mpr ⟨hSQ, Finset.sdiff_subset,
            Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp hx).2⟩⟩
        calc (Q11 ∩ GridClass g i h2a L D).card
            ≤ _ := Finset.card_le_card hsub
          _ ≤ ∑ p ∈ (GridPairs g i L D).filter (fun p => u ∉ p.2 ∧ v ∉ p.2),
                (Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ (GridPairs g i L D).filter (fun p => u ∉ p.2 ∧ v ∉ p.2),
                2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
              refine Finset.sum_le_sum fun p hp => ?_
              have hpG := (Finset.mem_filter.mp hp).1
              have ⟨hup2, hvp2⟩ := (Finset.mem_filter.mp hp).2
              have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpG).1
              let A' := insert u (insert v (red p).1)
              have hsub_f : (Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2) ⊆
                  (HalfSubsets i).filter fun S => A' ⊆ S ∧ Disjoint S (red p).2 := by
                intro S hS
                have hSQ := (Finset.mem_filter.mp hS).1
                have ⟨hA, hB⟩ := (Finset.mem_filter.mp hS).2
                refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSQ).1, fun x hx => ?_, hB⟩
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact (Finset.mem_filter.mp hSQ).2.1
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact (Finset.mem_filter.mp hSQ).2.2
                  · exact hA (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
              have hcard_A' : A'.card = (red p).1.card + 2 := by
                have hu_r : u ∉ (red p).1 := fun h => (Finset.notMem_erase u p.1) (Finset.mem_of_mem_erase h)
                have hv_r : v ∉ (red p).1 := Finset.notMem_erase v _
                rw [Finset.card_insert_of_notMem (by simp [huv, hu_r]), Finset.card_insert_of_notMem hv_r]
              have hdisj_r : Disjoint A' (red p).2 := Finset.disjoint_left.mpr fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact hup2
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact hvp2
                  · exact Finset.disjoint_left.mp (Finset.mem_filter.mp hpG).2.1
                      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
              have hA'_sub : A' ⊆ Finset.univ.erase i := fun x hx => by
                rcases Finset.mem_insert.mp hx with rfl | hx1
                · exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
                · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                  · exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩
                  · exact Finset.mem_powerset.mp hmem.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx2))
              calc (Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card
                  ≤ ((HalfSubsets i).filter fun S => A' ⊆ S ∧ Disjoint S (red p).2).card := Finset.card_le_card hsub_f
                _ = 2 ^ (m - 1 - A'.card - (red p).2.card) :=
                      card_halfSubsets_subcube_118 i A' (red p).2 hA'_sub (Finset.mem_powerset.mp hmem.2) hdisj_r
                _ = 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by rw [hcard_A']; congr 1; omega
      have hpen_le : 2 * (Q11 ∩ GridClass g i h2a 0 2).card +
          (Q11 ∩ GridClass g i h2a 1 2).card + (Q11 ∩ GridClass g i h2a 0 3).card ≤ 2 ^ (m - 3) := by
        let w : Finset (Finset (Fin m) × Finset (Fin m)) → ℝ := fun S =>
          ∑ p ∈ S, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ)
        have hP02_le : ((Q11 ∩ GridClass g i h2a 0 2).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * w P02 :=
          le_trans (by exact_mod_cast hcov_cell 0 2 P02 rfl)
            (hsub_le_half_w P02 red (fun p hp => hsubU p (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
              (fun p hp => hne0 p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))))
        have hP12_le : ((Q11 ∩ GridClass g i h2a 1 2).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * w P12 :=
          le_trans (by exact_mod_cast hcov_cell 1 2 P12 rfl)
            (hsub_le_half_w P12 red (fun p hp => hsubU p (Finset.mem_union_left _ (Finset.mem_union_right _ hp)))
              (fun p hp => hne0 p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))))
        have hP03_le : ((Q11 ∩ GridClass g i h2a 0 3).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * w P03 :=
          le_trans (by exact_mod_cast hcov_cell 0 3 P03 rfl)
            (hsub_le_half_w P03 red (fun p hp => hsubU p (Finset.mem_union_right _ hp))
              (fun p hp => hne0 p (Finset.mem_union_right _ hp)))
        have hw_sum : w P02 + w P12 + w P03 ≤ 1 := by
          dsimp only [w]
          rw [← Finset.sum_union hd02_12, ← Finset.sum_union hd2_3]
          exact hbol
        have hw_nn : 0 ≤ w P12 ∧ 0 ≤ w P03 :=
          ⟨Finset.sum_nonneg fun _ _ => by positivity, Finset.sum_nonneg fun _ _ => by positivity⟩
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 3) := by positivity
        have hR : ((2 * (Q11 ∩ GridClass g i h2a 0 2).card +
            (Q11 ∩ GridClass g i h2a 1 2).card + (Q11 ∩ GridClass g i h2a 0 3).card : ℕ) : ℝ) ≤
            ((2 ^ (m - 3) : ℕ) : ℝ) := by
          push_cast
          have h1 : (2 : ℝ) ^ (m - 3) * (w P02 + (1 / 2 : ℝ) * w P12 + (1 / 2 : ℝ) * w P03) ≤
              (2 : ℝ) ^ (m - 3) * 1 := mul_le_mul_of_nonneg_left (by linarith) hpow_nn
          linarith
        exact_mod_cast hR
      have hpt : ∀ S ∈ Q11, 4 ≤ (holeLen g i h2a S + defect g i h2a S) +
          ((if S ∈ GridClass g i h2a 0 2 then 2 else 0) +
           (if S ∈ GridClass g i h2a 1 2 then 1 else 0) +
           (if S ∈ GridClass g i h2a 0 3 then 1 else 0)) := by
        intro S hS
        have hD2 := hQ11_D2 S hS
        have hShalf := (Finset.mem_filter.mp hS).1
        by_cases h4 : 4 ≤ holeLen g i h2a S + defect g i h2a S
        · omega
        · have hDle : defect g i h2a S = 2 ∨ defect g i h2a S = 3 := by omega
          rcases hDle with hD2' | hD3'
          · rcases (by omega : holeLen g i h2a S = 0 ∨ holeLen g i h2a S = 1) with hL0 | hL1
            · have hm : S ∈ GridClass g i h2a 0 2 := Finset.mem_filter.mpr ⟨hShalf, hL0, hD2'⟩
              simp [hm]; omega
            · have hm : S ∈ GridClass g i h2a 1 2 := Finset.mem_filter.mpr ⟨hShalf, hL1, hD2'⟩
              simp [hm]; omega
          · have hL0 : holeLen g i h2a S = 0 := by omega
            have hm : S ∈ GridClass g i h2a 0 3 := Finset.mem_filter.mpr ⟨hShalf, hL0, hD3'⟩
            simp [hm]; omega
      have hsum_pt := Finset.sum_le_sum hpt
      have hite_card : ∀ (L D k : ℕ), ∑ S ∈ Q11, (if S ∈ GridClass g i h2a L D then k else 0) =
          k * (Q11 ∩ GridClass g i h2a L D).card := by
        intro L D k
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
          Finset.filter_mem_eq_inter]
      simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, hite_card, one_mul] at hsum_pt
      rw [← Finset.sum_add_distrib] at hsum_pt
      omega
  -- 5. `Q_01` bound: `Q01.card ≤ ∑ S ∈ Q01, (L + Δ)` (same reduced `B(0, 0)` Bollobás on `U3`)!
  let Q01_B00 := Q01.filter fun S => holeLen g i h2a S ≤ 1 ∧ defect g i h2a S ≤ 1
  have hQ01_B00_le : 2 * Q01_B00.card ≤ 2 ^ (m - 3) := by
    have h11_mem : ({u}, ({v} : Finset (Fin m))) ∈ GridPairs g i 0 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩)),
         Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩))⟩,
        Finset.disjoint_singleton.mpr huv, by simp, by simp [ssum, h11]⟩
    let P := (GridBlock g i 0 0).filter fun p => v ∈ p.1 ∧ u ∈ p.2
    let red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) :=
      fun p => (p.1.erase v, p.2.erase u)
    have hmem_LD : ∀ {p}, p ∈ GridBlock g i 0 0 →
        ∃ L D, (L = 0 ∨ L = 1) ∧ (D = 0 ∨ D = 1) ∧ p ∈ GridPairs g i L D := by
      intro p hp; simp only [GridBlock, Finset.mem_union] at hp
      rcases hp with (h | h) | (h | h)
      · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, h⟩
      · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, h⟩
      · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, h⟩
      · exact ⟨1, 1, Or.inr rfl, Or.inr rfl, h⟩
    have hinj : Set.InjOn red P := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only [red] at heq
      exact Prod.ext
        (by rw [← Finset.insert_erase (Finset.mem_filter.mp hp₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hp₂).2.1, (Prod.mk.inj heq).1])
        (by rw [← Finset.insert_erase (Finset.mem_filter.mp hp₁).2.2,
          ← Finset.insert_erase (Finset.mem_filter.mp hp₂).2.2, (Prod.mk.inj heq).2])
    have hsubU : ∀ p ∈ P, (red p).1 ⊆ U3 ∧ (red p).2 ⊆ U3 ∧ Disjoint (red p).1 (red p).2 := by
      intro p hp
      obtain ⟨_, _, _, _, hgp⟩ := hmem_LD (Finset.mem_filter.mp hp).1
      have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hgp).1
      have hdisj := (Finset.mem_filter.mp hgp).2.1
      have ⟨hvp1, hup2⟩ := (Finset.mem_filter.mp hp).2
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
          Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp hdisj (Finset.mem_of_mem_erase hx) (h ▸ hup2),
            Finset.mem_powerset.mp hpr.1 (Finset.mem_of_mem_erase hx)⟩⟩,
        fun x hx => Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_right.mp hdisj (Finset.mem_of_mem_erase hx) (h ▸ hvp1),
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
            Finset.mem_powerset.mp hpr.2 (Finset.mem_of_mem_erase hx)⟩⟩,
        Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
          (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hdisj)⟩
    have hne0 : ∀ p ∈ P, 1 ≤ (red p).1.card + (red p).2.card := by
      intro p hp; by_contra h0; dsimp only [red] at h0
      have hv1 := (Finset.mem_filter.mp hp).2.1
      have hu1 := (Finset.mem_filter.mp hp).2.2
      have hAeq : p.1 = {v} := by
        rw [← Finset.insert_erase hv1, Finset.card_eq_zero.mp (by omega : (p.1.erase v).card = 0)]; rfl
      have hBeq : p.2 = {u} := by
        rw [← Finset.insert_erase hu1, Finset.card_eq_zero.mp (by omega : (p.2.erase u).card = 0)]; rfl
      have hB := (Finset.mem_filter.mp hp).1; simp only [GridBlock, Finset.mem_union] at hB
      rcases hB with (h | h) | (h | h)
      · have heq := (Finset.mem_filter.mp h).2.2.2
        rw [hAeq, hBeq, ssum, ssum, Finset.sum_singleton, Finset.sum_singleton, zero_add] at heq
        apply h4a
        rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]
        exact add_right_cancel (show (2 • diff g i + 2 • diff g i) + (diff g u + diff g v) =
          0 + (diff g u + diff g v) by
          calc (2 • diff g i + 2 • diff g i) + (diff g u + diff g v)
              = (2 • diff g i + diff g u) + (2 • diff g i + diff g v) := by abel
            _ = diff g v + diff g u := by rw [h11, heq]
            _ = 0 + (diff g u + diff g v) := by abel)
      · have hc := (Finset.mem_filter.mp h).2.2.1; rw [hAeq, hBeq] at hc; simp at hc
      · have hc := (Finset.mem_filter.mp h).2.2.1; rw [hAeq, hBeq] at hc; simp at hc
      · have heq := (Finset.mem_filter.mp h).2.2.2
        rw [hAeq, hBeq, ssum, ssum, Finset.sum_singleton, Finset.sum_singleton] at heq
        have heq3 : 3 • diff g i + diff g v = diff g u := by
          simpa [show (0 + 1 + 2 : ℕ) = 3 by rfl] using heq
        apply h5a
        rw [show (5 : ℕ) = 2 + 3 by rfl, add_nsmul]
        exact add_right_cancel (show (2 • diff g i + 3 • diff g i) + (diff g u + diff g v) =
          0 + (diff g u + diff g v) by
          calc (2 • diff g i + 3 • diff g i) + (diff g u + diff g v)
              = (2 • diff g i + diff g u) + (3 • diff g i + diff g v) := by abel
            _ = diff g v + diff g u := by rw [h11, heq3]
            _ = 0 + (diff g u + diff g v) := by abel)
    have hbol : ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) ≤ 1 := by
      have hsum_img : ∑ q ∈ P.image red, (1 : ℝ) / (Nat.choose (q.1.card + q.2.card) q.1.card : ℝ) =
          ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) :=
        Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)
      rw [← hsum_img]
      refine bollobas_two_families U3.card U3 rfl (P.image red)
        (fun q hq => by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact hsubU p hp)
        (fun q₁ hq₁ q₂ hq₂ hne => by
          rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
          rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
          obtain ⟨L₁, D₁, hL₁, hD₁, hgp1⟩ := hmem_LD (Finset.mem_filter.mp hp₁).1
          obtain ⟨L₂, D₂, hL₂, hD₂, hgp2⟩ := hmem_LD (Finset.mem_filter.mp hp₂).1
          have hcr := gridBlock_cross_nonempty g hg i hgp2 hgp1
            (by rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl <;> omega)
            (by rcases hD₁ with rfl | rfl <;> rcases hD₂ with rfl | rfl <;> omega)
            (Or.inr fun h => hne (by rw [h]))
          obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hcr
          have hxv : x ≠ v := fun h =>
            Finset.disjoint_left.mp (Finset.mem_filter.mp hgp2).2.1 (Finset.mem_filter.mp hp₂).2.1 (h ▸ hx2)
          have hxu : x ≠ u := fun h =>
            Finset.disjoint_right.mp (Finset.mem_filter.mp hgp1).2.1 (Finset.mem_filter.mp hp₁).2.2 (h ▸ hx1)
          exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_erase.mpr ⟨hxv, hx1⟩, Finset.mem_erase.mpr ⟨hxu, hx2⟩⟩)
    have hcov : Q01_B00.card ≤ ∑ p ∈ P, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
      have hsub : Q01_B00 ⊆ P.biUnion fun p => Q01.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
        intro S hS
        have hSQ := (Finset.mem_filter.mp hS).1
        have ⟨hL1, hD1⟩ := (Finset.mem_filter.mp hS).2
        have hShalf := (Finset.mem_filter.mp hSQ).1
        have ⟨huS, _⟩ := (Finset.mem_filter.mp hSQ).2
        set L := holeLen g i h2a S
        set D := defect g i h2a S
        have hAB_gp := pair_mem_gridPairs g hg i h2a hShalf
        have hne : (0 : ℕ) ≠ L ∨ (({u}, ({v} : Finset (Fin m))) : Finset (Fin m) × Finset (Fin m)) ≠
            (S \ retSubset g i h2a S, retSubset g i h2a S \ S) := by
          right; intro hEq
          have huA : u ∈ S \ retSubset g i h2a S := by
            have h1 : ({u} : Finset (Fin m)) = S \ retSubset g i h2a S := congrArg Prod.fst hEq
            rw [← h1]; exact Finset.mem_singleton_self u
          exact huS (Finset.mem_sdiff.mp huA).1
        have hvA : v ∈ S \ retSubset g i h2a S := by
          have hcr := gridBlock_cross_nonempty g hg i h11_mem hAB_gp (by omega) (by omega) hne
          obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hcr
          rwa [← Finset.mem_singleton.mp hx1]
        have huB : u ∈ retSubset g i h2a S \ S := by
          have hcr := gridBlock_cross_nonempty g hg i hAB_gp h11_mem (by omega) (by omega)
            (by rcases hne with h | h; exact Or.inl h.symm; exact Or.inr h.symm)
          obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hcr
          rwa [← Finset.mem_singleton.mp hx2]
        have hAB_blk : (S \ retSubset g i h2a S, retSubset g i h2a S \ S) ∈ GridBlock g i 0 0 := by
          change _ ∈ GridPairs g i L D at hAB_gp
          simp only [GridBlock, Finset.mem_union]
          rcases (by omega : L = 0 ∨ L = 1) with hL0 | hL1' <;>
            rcases (by omega : D = 0 ∨ D = 1) with hD0 | hD1'
          · rw [hL0, hD0] at hAB_gp; exact Or.inl (Or.inl hAB_gp)
          · rw [hL0, hD1'] at hAB_gp; exact Or.inl (Or.inr hAB_gp)
          · rw [hL1', hD0] at hAB_gp; exact Or.inr (Or.inl hAB_gp)
          · rw [hL1', hD1'] at hAB_gp; exact Or.inr (Or.inr hAB_gp)
        exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨hAB_blk, hvA, huB⟩,
          Finset.mem_filter.mpr ⟨hSQ, Finset.sdiff_subset,
            Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp hx).2⟩⟩
      calc Q01_B00.card
          ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P, (Q01.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨_, _, _, _, hgp⟩ := hmem_LD (Finset.mem_filter.mp hp).1
            have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hgp).1
            have ⟨hvp1, hup2⟩ := (Finset.mem_filter.mp hp).2
            have hsub_f : (Q01.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2) ⊆
                (HalfSubsets i).filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 :=
              fun S hS => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).1,
                (Finset.mem_filter.mp hS).2⟩
            calc (Q01.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card
                ≤ ((HalfSubsets i).filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_le_card hsub_f
              _ = 2 ^ (m - 1 - p.1.card - p.2.card) :=
                    card_halfSubsets_subcube_118 i p.1 p.2
                      (Finset.mem_powerset.mp hpr.1) (Finset.mem_powerset.mp hpr.2) (Finset.mem_filter.mp hgp).2.1
              _ = 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
                    dsimp only [red]
                    rw [Finset.card_erase_of_mem hvp1, Finset.card_erase_of_mem hup2]
                    have hc1 : 1 ≤ p.1.card := Finset.card_pos.mpr ⟨v, hvp1⟩
                    have hc2 : 1 ≤ p.2.card := Finset.card_pos.mpr ⟨u, hup2⟩
                    congr 1; omega
    have hR : (Q01_B00.card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) := by
      calc (Q01_B00.card : ℝ)
          ≤ ∑ p ∈ P, (2 ^ (m - 3 - (red p).1.card - (red p).2.card) : ℝ) := by exact_mod_cast hcov
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) *
              ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) :=
              hsub_le_half_w P red hsubU hne0
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * 1 := mul_le_mul_of_nonneg_left hbol (by positivity)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) := mul_one _
    have hR2 : ((2 * Q01_B00.card : ℕ) : ℝ) ≤ ((2 ^ (m - 3) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR2
  have hsum_Q01 : 2 * (Q01.card - Q01_B00.card) ≤
      ∑ S ∈ Q01, (holeLen g i h2a S + defect g i h2a S) := by
    let B := Q01 \ Q01_B00
    have hBcard : B.card = Q01.card - Q01_B00.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    calc 2 * (Q01.card - Q01_B00.card)
        = ∑ _S ∈ B, 2 := by rw [← hBcard]; simp [mul_comm]
      _ ≤ ∑ S ∈ B, (holeLen g i h2a S + defect g i h2a S) := Finset.sum_le_sum fun S hS => by
          have hSQ := (Finset.mem_sdiff.mp hS).1
          have hnot := (Finset.mem_sdiff.mp hS).2
          by_contra hlt
          exact hnot (Finset.mem_filter.mpr ⟨hSQ, by omega, by omega⟩)
      _ ≤ ∑ S ∈ Q01, (holeLen g i h2a S + defect g i h2a S) := Finset.sum_le_sum_of_subset Finset.sdiff_subset
  -- 6. Combine `Q00 ⊔ Q11 ⊔ Q01`: `3 + 3 + 1 = 7` on `2^(m - 3)` ⇒ `23 * 2^m ≤ 16 * |G|`!
  have hd0011 : Disjoint Q00 Q11 := Finset.disjoint_left.mpr fun S h0 h1 =>
    (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2.1
  have hd_01 : Disjoint (Q00 ∪ Q11) Q01 := Finset.disjoint_left.mpr fun S h01 h2 => by
    rcases Finset.mem_union.mp h01 with h0 | h1
    · exact (Finset.mem_filter.mp h0).2.2 (Finset.mem_filter.mp h2).2.2
    · exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hsubQ : (Q00 ∪ Q11) ∪ Q01 ⊆ HalfSubsets i :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have htot := sum_holeLen_add_defect_le g hg i h2a
  have hsum3 : (∑ S ∈ Q00, (holeLen g i h2a S + defect g i h2a S)) +
      (∑ S ∈ Q11, (holeLen g i h2a S + defect g i h2a S)) +
      (∑ S ∈ Q01, (holeLen g i h2a S + defect g i h2a S)) ≤ 2 * (Fintype.card G - 2 ^ m) := by
    rw [← Finset.sum_union hd0011, ← Finset.sum_union hd_01]
    exact le_trans (Finset.sum_le_sum_of_subset hsubQ) htot
  have hpow : 2 ^ m = 8 * 2 ^ (m - 3) := by
    calc 2 ^ m = 2 ^ ((m - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * 2 ^ (m - 3) := by rw [pow_add]; ring
  have hleG : 2 ^ m ≤ Fintype.card G := by
    have := Finset.card_le_univ (SigmaSet g)
    rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simpa using this
  omega

end Case4dTwentyThreeSixteenths

section Case4eFortyFiveThirtySeconds

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Case 4e Upgraded (No `|A| + |B| ≤ 2` pairs in `B(0, 0)`) ⇒ `45/32 = 1.40625`**:
Using `card_cd1Pairs22_le_three` (`≤ 3` pairs of type `(2, 2)` in `GridPairs g i 0 0`),
`c(0, 0) ≤ (5/16) · h · w(0, 0) + (1/32) · h`, and the exact 5-block integer dual
`160 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) ≤ 288` yields `45 * 2^m ≤ 32 * |G|`. -/
theorem case_no_small_b00_fortyfive_thirtyseconds (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 1 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h2a : 2 • diff g i ≠ 0) (h4a : 4 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ GridBlock g i 0 0, 3 ≤ p.1.card + p.2.card) :
    45 * 2 ^ m ≤ 32 * Fintype.card G := by
  let wCell : ℕ → ℕ → ℝ := fun L D =>
    ∑ p ∈ GridPairs g i L D, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)
  have hblock_le : ∀ L₀ D₀ : ℕ, wCell L₀ D₀ + wCell L₀ (D₀ + 1) + wCell (L₀ + 1) D₀ + wCell (L₀ + 1) (D₀ + 1) ≤ 1 := by
    intro L₀ D₀
    have hd01 := gridPairs_disjoint_of_ne_D g i L₀ D₀ (D₀ + 1) (by omega)
    have hd10 := gridPairs_disjoint_of_ne_D g i (L₀ + 1) D₀ (D₀ + 1) (by omega)
    have hd_rows : Disjoint (GridPairs g i L₀ D₀ ∪ GridPairs g i L₀ (D₀ + 1))
        (GridPairs g i (L₀ + 1) D₀ ∪ GridPairs g i (L₀ + 1) (D₀ + 1)) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
            ⟨gridPairs_disjoint_of_L_succ g i h2a L₀ D₀ D₀,
             gridPairs_disjoint_of_L_succ g i h2a L₀ D₀ (D₀ + 1)⟩,
         Finset.disjoint_union_right.mpr
            ⟨gridPairs_disjoint_of_L_succ g i h2a L₀ (D₀ + 1) D₀,
             gridPairs_disjoint_of_L_succ g i h2a L₀ (D₀ + 1) (D₀ + 1)⟩⟩
    have hbol := gridBlock_bollobas g hg i L₀ D₀
    unfold GridBlock at hbol
    rw [Finset.sum_union hd_rows, Finset.sum_union hd01, Finset.sum_union hd10] at hbol
    dsimp only [wCell]; linarith
  have hcell_le : ∀ (L D : ℕ) (R : ℝ),
      (∀ p ∈ GridPairs g i L D, (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ R * (2 : ℝ) ^ (p.1.card + p.2.card)) →
      ((GridClass g i h2a L D).card : ℝ) ≤ R * (2 : ℝ) ^ (m - 1) * wCell L D := by
    intro L D R hR
    calc ((GridClass g i h2a L D).card : ℝ)
        ≤ ∑ p ∈ GridPairs g i L D, (2 ^ (m - 1 - p.1.card - p.2.card) : ℝ) := by
            exact_mod_cast card_gridClass_le_sum_subcubes g hg i h2a L D
      _ ≤ R * (2 : ℝ) ^ (m - 1) * wCell L D := by
            refine sum_subcubes_le_ratio_mul_bollobas ?_ hR
            intro p hp
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
            have hu := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
            rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hp).2.1,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hu
            exact hu
  -- Sharp `c(0, 0)` bound via `card_cd1Pairs22_le_three`:
  -- `c(0, 0) ≤ (5/16) * 2^(m - 1) * wCell 0 0 + (1/32) * 2^(m - 1)`!
  have hc00 : ((GridClass g i h2a 0 0).card : ℝ) ≤
      (5 / 16 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 0 + (1 / 32 : ℝ) * (2 : ℝ) ^ (m - 1) := by
    have h22_le3 := card_cd1Pairs22_le_three g hg i hno2 h4a
    have h00_sub_cd1 : (GridPairs g i 0 0).filter (fun p => p.1.card + p.2.card = 4) ⊆ CD1Pairs22 g i := by
      intro p hp
      have hp00 := (Finset.mem_filter.mp hp).1
      have hsum4 := (Finset.mem_filter.mp hp).2
      have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
      have hdisj := (Finset.mem_filter.mp hp00).2.1
      have hdiff := (Finset.mem_filter.mp hp00).2.2.1
      have heq := (Finset.mem_filter.mp hp00).2.2.2
      have hA2 : p.1.card = 2 := by omega
      have hB2 : p.2.card = 2 := by omega
      refine Finset.mem_filter.mpr ⟨?_, hA2, hB2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpr, hdisj, by omega, by omega, by omega, ?_⟩
      simpa using heq
    have h22_card : ((GridPairs g i 0 0).filter (fun p => p.1.card + p.2.card = 4)).card ≤ 3 :=
      le_trans (Finset.card_le_card h00_sub_cd1) h22_le3
    have hstep1 : ((GridClass g i h2a 0 0).card : ℝ) ≤
        ∑ p ∈ GridPairs g i 0 0, (2 ^ (m - 1 - p.1.card - p.2.card) : ℝ) := by
      exact_mod_cast card_gridClass_le_sum_subcubes g hg i h2a 0 0
    have hstep2 : ∑ p ∈ GridPairs g i 0 0, (2 ^ (m - 1 - p.1.card - p.2.card) : ℝ) ≤
        ∑ p ∈ GridPairs g i 0 0,
          ((5 / 16 : ℝ) * (2 : ℝ) ^ (m - 1) *
              ((1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
            (if p.1.card + p.2.card = 4 then (1 / 96 : ℝ) * (2 : ℝ) ^ (m - 1) else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hdisj := (Finset.mem_filter.mp hp).2.1
      have hdiff := (Finset.mem_filter.mp hp).2.2.1
      have hle : p.1.card + p.2.card ≤ m - 1 := by
        have hu := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at hu
        exact hu
      have hpow : (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) *
          (2 : ℝ) ^ (p.1.card + p.2.card) = (2 : ℝ) ^ (m - 1) := by
        rw [← pow_add]; congr 1; omega
      have h3 := hge3 p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      by_cases h4 : p.1.card + p.2.card = 4
      · have hA2 : p.1.card = 2 := by omega
        have hB2 : p.2.card = 2 := by omega
        simp only [↓reduceIte, hA2, hB2]
        have hch : (Nat.choose (2 + 2) 2 : ℝ) = 6 := by
          have : Nat.choose 4 2 = 6 := by decide
          exact_mod_cast this
        rw [hch]
        have hpow4 : (2 : ℝ) ^ (m - 1 - 2 - 2) * 16 = (2 : ℝ) ^ (m - 1) := by
          have h1 : (2 : ℝ) ^ (m - 1 - 2 - 2) * (2 : ℝ) ^ (2 + 2) = (2 : ℝ) ^ (m - 1) := by
            simpa [hA2, hB2] using hpow
          norm_num at h1; exact h1
        linarith
      · simp only [h4, ↓reduceIte, add_zero]
        have hAeqB : p.1.card = p.2.card := by omega
        have hge3k : 3 ≤ p.1.card := by omega
        have hch_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
        have hchR : (16 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
            5 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
          have hnat : 16 * Nat.choose (p.1.card + p.2.card) p.1.card ≤ 5 * 2 ^ (p.1.card + p.2.card) := by
            rw [show p.1.card + p.2.card = 2 * p.1.card by omega]
            exact choose_even_ge6_le_five_sixteenths p.1.card hge3k
          exact_mod_cast hnat
        rw [mul_one_div, le_div_iff₀ hch_pos]
        calc (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)
            ≤ (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * ((5 / 16 : ℝ) * (2 : ℝ) ^ (p.1.card + p.2.card)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (5 / 16 : ℝ) * ((2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card)) := by ring
          _ = (5 / 16 : ℝ) * (2 : ℝ) ^ (m - 1) := by rw [hpow]
    have hstep3 : ∑ p ∈ GridPairs g i 0 0,
          (if p.1.card + p.2.card = 4 then (1 / 96 : ℝ) * (2 : ℝ) ^ (m - 1) else 0) ≤
        (1 / 32 : ℝ) * (2 : ℝ) ^ (m - 1) := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcardR : (((GridPairs g i 0 0).filter (fun p => p.1.card + p.2.card = 4)).card : ℝ) ≤ 3 := by
        exact_mod_cast h22_card
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
      nlinarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hstep2
    dsimp only [wCell]
    linarith
  have hc01 : ((GridClass g i h2a 0 1).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 1 :=
    hcell_le 0 1 (3 / 8) fun p hp => by
      have h3 := hge3 p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
      linarith
  have hc10 : ((GridClass g i h2a 1 0).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 1 0 :=
    hcell_le 1 0 (3 / 8) fun p hp => by
      have h3 := hge3 p (Finset.mem_union_right _ (Finset.mem_union_left _ hp))
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
      linarith
  have hc11 : ((GridClass g i h2a 1 1).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 1 1 :=
    hcell_le 1 1 (3 / 8) fun p hp => by
      have h3 := hge3 p (Finset.mem_union_right _ (Finset.mem_union_right _ hp))
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
      linarith
  have hc02 : ((GridClass g i h2a 0 2).card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 2 :=
    hcell_le 0 2 (1 / 4) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (4 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_two_le_quarter p.1.card p.2.card (Or.inl (by omega))
      linarith
  have hc20 : ((GridClass g i h2a 2 0).card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 2 0 :=
    hcell_le 2 0 (1 / 4) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (4 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_two_le_quarter p.1.card p.2.card (Or.inr (by omega))
      linarith
  have hc12 : ((GridClass g i h2a 1 2).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 1 2 :=
    hcell_le 1 2 (1 / 2) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (2 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_half_pow p.1.card p.2.card (by omega)
      linarith
  have hc21 : ((GridClass g i h2a 2 1).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 2 1 :=
    hcell_le 2 1 (1 / 2) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (2 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_half_pow p.1.card p.2.card (by omega)
      linarith
  have hc03 : ((GridClass g i h2a 0 3).card : ℝ) ≤ (21 / 128 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 3 :=
    hcell_le 0 3 (21 / 128) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (128 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          21 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_three_le_21_128 p.1.card p.2.card (Or.inl (by omega))
      linarith
  have hc30 : ((GridClass g i h2a 3 0).card : ℝ) ≤ (21 / 128 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 3 0 :=
    hcell_le 3 0 (21 / 128) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (128 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          21 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_three_le_21_128 p.1.card p.2.card (Or.inr (by omega))
      linarith
  let c : ℕ → ℕ → ℕ := fun L D => (GridClass g i h2a L D).card
  have hpoint_sum : 512 * (HalfSubsets i).card ≤
      128 * (∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S)) +
      (512 * c 0 0 + 384 * c 0 1 + 384 * c 1 0 + 256 * c 1 1 +
       256 * c 0 2 + 256 * c 2 0 + 128 * c 1 2 + 128 * c 2 1 +
       128 * c 0 3 + 128 * c 3 0) := by
    let pen : Finset (Fin m) → ℕ := fun S =>
      (if holeLen g i h2a S = 0 ∧ defect g i h2a S = 0 then 512 else 0) +
      (if holeLen g i h2a S = 0 ∧ defect g i h2a S = 1 then 384 else 0) +
      (if holeLen g i h2a S = 1 ∧ defect g i h2a S = 0 then 384 else 0) +
      (if holeLen g i h2a S = 1 ∧ defect g i h2a S = 1 then 256 else 0) +
      (if holeLen g i h2a S = 0 ∧ defect g i h2a S = 2 then 256 else 0) +
      (if holeLen g i h2a S = 2 ∧ defect g i h2a S = 0 then 256 else 0) +
      (if holeLen g i h2a S = 1 ∧ defect g i h2a S = 2 then 128 else 0) +
      (if holeLen g i h2a S = 2 ∧ defect g i h2a S = 1 then 128 else 0) +
      (if holeLen g i h2a S = 0 ∧ defect g i h2a S = 3 then 128 else 0) +
      (if holeLen g i h2a S = 3 ∧ defect g i h2a S = 0 then 128 else 0)
    have hpt : ∀ S ∈ HalfSubsets i, 512 ≤ 128 * (holeLen g i h2a S + defect g i h2a S) + pen S := by
      intro S _; dsimp only [pen]
      set L := holeLen g i h2a S
      set D := defect g i h2a S
      by_cases h4 : 4 ≤ L + D
      · omega
      · have hL3 : L ≤ 3 := by omega
        have hD3 : D ≤ 3 := by omega
        interval_cases L <;> interval_cases D <;> simp
    have hsum_le := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hpen_eq : ∑ S ∈ HalfSubsets i, pen S =
        512 * c 0 0 + 384 * c 0 1 + 384 * c 1 0 + 256 * c 1 1 +
        256 * c 0 2 + 256 * c 2 0 + 128 * c 1 2 + 128 * c 2 1 +
        128 * c 0 3 + 128 * c 3 0 := by
      have hterm : ∀ L D k, ∑ S ∈ HalfSubsets i,
          (if holeLen g i h2a S = L ∧ defect g i h2a S = D then k else 0) = k * c L D := by
        intro L D k
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
        rfl
      simp only [pen, Finset.sum_add_distrib, hterm]
    rw [hpen_eq, mul_comm _ 512, ← Finset.sum_add_distrib] at hsum_le
    exact hsum_le
  have hB00 := hblock_le 0 0
  have hB01 := hblock_le 0 1
  have hB02 := hblock_le 0 2
  have hB10 := hblock_le 1 0
  have hB20 := hblock_le 2 0
  have hw_nn : ∀ L D, 0 ≤ wCell L D := fun L D => Finset.sum_nonneg fun p _ => by positivity
  have hpen_R : (512 * (c 0 0 : ℝ) + 384 * (c 0 1 : ℝ) + 384 * (c 1 0 : ℝ) + 256 * (c 1 1 : ℝ) +
      256 * (c 0 2 : ℝ) + 256 * (c 2 0 : ℝ) + 128 * (c 1 2 : ℝ) + 128 * (c 2 1 : ℝ) +
      128 * (c 0 3 : ℝ) + 128 * (c 3 0 : ℝ)) ≤ 304 * (2 : ℝ) ^ (m - 1) := by
    have hlin : 160 * (wCell 0 0 + wCell 0 1 + wCell 1 0 + wCell 1 1) +
        43 * (wCell 0 1 + wCell 0 2 + wCell 1 1 + wCell 1 2) +
        21 * (wCell 0 2 + wCell 0 3 + wCell 1 2 + wCell 1 3) +
        43 * (wCell 1 0 + wCell 1 1 + wCell 2 0 + wCell 2 1) +
        21 * (wCell 2 0 + wCell 2 1 + wCell 3 0 + wCell 3 1) ≤ 288 := by linarith
    have hw13 := hw_nn 1 3; have hw31 := hw_nn 3 1
    have hw01 := hw_nn 0 1; have hw10 := hw_nn 1 0; have hw11 := hw_nn 1 1
    have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
    have hcomb : 160 * wCell 0 0 + 144 * wCell 0 1 + 144 * wCell 1 0 + 96 * wCell 1 1 +
        64 * wCell 0 2 + 64 * wCell 2 0 + 64 * wCell 1 2 + 64 * wCell 2 1 +
        21 * wCell 0 3 + 21 * wCell 3 0 ≤ 288 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hpow_pos
    dsimp only [c]
    linarith
  have htot := sum_holeLen_add_defect_le g hg i h2a
  have hhc := card_halfSubsets_eq5 i
  have hpoint_R : (512 : ℝ) * (2 : ℝ) ^ (m - 1) ≤
      256 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) + 304 * (2 : ℝ) ^ (m - 1) := by
    have h1 : (512 : ℝ) * ((HalfSubsets i).card : ℝ) ≤
        128 * ((∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) : ℕ) : ℝ) +
        (512 * (c 0 0 : ℝ) + 384 * (c 0 1 : ℝ) + 384 * (c 1 0 : ℝ) + 256 * (c 1 1 : ℝ) +
         256 * (c 0 2 : ℝ) + 256 * (c 2 0 : ℝ) + 128 * (c 1 2 : ℝ) + 128 * (c 2 1 : ℝ) +
         128 * (c 0 3 : ℝ) + 128 * (c 3 0 : ℝ)) := by exact_mod_cast hpoint_sum
    have h2 : ((∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) : ℕ) : ℝ) ≤
        2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by exact_mod_cast htot
    rw [hhc] at h1; push_cast at h1 h2
    linarith
  have hex_nat : 13 * 2 ^ (m - 1) ≤ 16 * (Fintype.card G - 2 ^ m) := by
    have hR : ((13 * 2 ^ (m - 1) : ℕ) : ℝ) ≤ ((16 * (Fintype.card G - 2 ^ m) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ]; ring
  have hleG : 2 ^ m ≤ Fintype.card G := by
    have := Finset.card_le_univ (SigmaSet g)
    rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simpa using this
  omega

end Case4eFortyFiveThirtySeconds

section HeadlineFortyFiveThirtySeconds

/-- **No-2-Torsion-Difference `(45/32) · 2^(n-1)` Bound**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G` with
no order-2 differences, `45 * 2^(n - 1) ≤ 32 * |G|`. -/
theorem no_two_torsion_diff_fortyfive_thirtyseconds_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin n, r ≠ s → 2 • (g r - g s) ≠ 0) :
    45 * 2 ^ (n - 1) ≤ 32 * Fintype.card G := by
  classical
  by_cases hn2 : n = 2
  · subst hn2; have h3 := no_two_torsion_diff_two_ge_three g hg hno2; omega
  by_cases hn3 : n = 3
  · subst hn3; have h7 := no_two_torsion_diff_three_ge_seven g hg hno2; omega
  by_cases hn4 : n = 4
  · subst hn4; have h14 := no_two_torsion_diff_linear_gap 4 (by omega) g hg hno2; omega
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm4 : 4 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  let i : Fin m := ⟨0, by omega⟩
  have h2a : 2 • diff g i ≠ 0 := hno2 i.succ 0 (Fin.succ_ne_zero i)
  by_cases h3a : 3 • diff g i = 0
  · have := three_smul_eq_zero_three_halves_gap g hg i h2a h3a; omega
  by_cases h4a : 4 • diff g i = 0
  · have := four_smul_eq_zero_three_halves_gap g hg i h2a h4a; omega
  by_cases h5a : 5 • diff g i = 0
  · have := five_smul_eq_zero_fifteen_eighths_gap g hg i h2a h5a; omega
  by_cases hsmall : ∃ p ∈ GridBlock g i 0 0, p.1.card + p.2.card ≤ 2
  · obtain ⟨p, hp, hle2⟩ := hsmall
    simp only [GridBlock, Finset.mem_union] at hp
    rcases hp with (h00 | h01) | (h10 | h11)
    · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp h00).1
      have hdisj := (Finset.mem_filter.mp h00).2.1
      have hdiff := (Finset.mem_filter.mp h00).2.2.1
      have heq := (Finset.mem_filter.mp h00).2.2.2
      have hne0 : 1 ≤ p.1.card + p.2.card := by
        by_contra h0
        have hA0 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hB0 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
        simp only [hA0, hB0, ssum, Finset.sum_empty, add_zero, zero_add] at heq; exact h2a heq
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : p.1.card = 1)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : p.2.card = 1)
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hmem.1 (hu ▸ Finset.mem_singleton_self u))).1
      have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hmem.2 (hv ▸ Finset.mem_singleton_self v))).1
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp hdisj (hu ▸ Finset.mem_singleton_self u) (hv ▸ h ▸ Finset.mem_singleton_self u)
      rw [hu, hv, ssum, ssum, Finset.sum_singleton, Finset.sum_singleton, zero_add] at heq
      have h23 := case_two_smul_one_one_twentythree_sixteenths g hg i u v hm4 hno2 h2a h4a h5a hui hvi huv heq
      omega
    · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp h01).1
      have hdiff := (Finset.mem_filter.mp h01).2.2.1
      have heq := (Finset.mem_filter.mp h01).2.2.2
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : p.1.card = 1)
      have hB0 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hmem.1 (hu ▸ Finset.mem_singleton_self u))).1
      rw [hu, hB0, ssum, ssum, Finset.sum_singleton, Finset.sum_empty, zero_add] at heq
      have hp_cd1 : ({u}, (∅ : Finset (Fin m))) ∈ CD1Pairs g i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩)),
           Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,
          Finset.disjoint_empty_right _, by simp, by simp, by simp, by simp [ssum, heq]⟩
      have h32 := case_one_zero_three_halves g hg i (by omega) ⟨({u}, ∅), hp_cd1, by simp⟩
      omega
    · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp h10).1
      have hdiff := (Finset.mem_filter.mp h10).2.2.1
      have heq := (Finset.mem_filter.mp h10).2.2.2
      have hA0 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : p.2.card = 1)
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hmem.2 (hu ▸ Finset.mem_singleton_self u))).1
      rw [hA0, hu, ssum, ssum, Finset.sum_empty, Finset.sum_singleton, add_zero] at heq
      have h23 := case_three_smul_eq_diff_twentythree_sixteenths g hg i u (by omega) h2a hui heq
      omega
    · have hmem := Finset.mem_product.mp (Finset.mem_filter.mp h11).1
      have hdisj := (Finset.mem_filter.mp h11).2.1
      have hdiff := (Finset.mem_filter.mp h11).2.2.1
      have heq := (Finset.mem_filter.mp h11).2.2.2
      have hne0 : 1 ≤ p.1.card + p.2.card := by
        by_contra h0
        have hA0 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
        have hB0 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
        simp only [hA0, hB0, ssum, Finset.sum_empty, add_zero, zero_add] at heq; exact h3a heq
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : p.1.card = 1)
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp (by omega : p.2.card = 1)
      have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hmem.1 (hu ▸ Finset.mem_singleton_self u))).1
      have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hmem.2 (hv ▸ Finset.mem_singleton_self v))).1
      have huv : u ≠ v := fun h =>
        Finset.disjoint_left.mp hdisj (hu ▸ Finset.mem_singleton_self u) (hv ▸ h ▸ Finset.mem_singleton_self u)
      rw [hu, hv, ssum, ssum, Finset.sum_singleton, Finset.sum_singleton] at heq
      have h32 := case_three_smul_one_one_three_halves g hg i u v (by omega) h2a hui hvi huv heq
      omega
  · push Not at hsmall
    exact case_no_small_b00_fortyfive_thirtyseconds g hg i (by omega) hno2 h2a h4a
      (fun p hp => by have := hsmall p hp; omega)

/-- **HEADLINE THEOREM (Universal Constant-Factor `(45/32) · 2^(n-1)` Bound for All Non-Elementary-2
Finite Abelian Groups)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
or `45 * 2^(n - 1) ≤ 32 * |G|` (`|G| ≥ (45/32) · 2^(n - 1) = 1.40625 · 2^(n - 1)`). -/
theorem non_elem2_abelian_fortyfive_thirtyseconds_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      45 * 2 ^ (n - 1) ≤ 32 * Fintype.card G := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  by_cases hEq : Fintype.card G = 2 ^ m
  · left
    refine ⟨hEq, ?_⟩
    have hbij : Function.Bijective (ssum g) :=
      (Fintype.bijective_iff_injective_and_card (ssum g)).mpr
        ⟨ssum_injective g hg, by rw [Fintype.card_finset, Fintype.card_fin, hEq]⟩
    intro x
    obtain ⟨S, rfl⟩ := hbij.surjective x
    unfold ssum
    rw [Finset.smul_sum]
    exact Finset.sum_eq_zero fun j _ => diff_two_smul_eq_zero_of_card_eq g hg hEq j
  · right
    obtain ⟨t, ht1, htn, V, h, hV_card, hh_val, hh_no2⟩ :=
      iterated_two_torsion_reduction (m + 1) (by omega) g hg
    have : Fintype (G ⧸ V) := Fintype.ofFinite (G ⧸ V)
    have hLag : Fintype.card G = Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t) := by
      have h1 : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
        simpa [AddSubgroup.index_eq_card] using V.index_mul_card
      rw [hV_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact h1.symm
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      simp only [Nat.add_sub_cancel] at hLag
      have hq_ge2 : 2 ≤ Fintype.card (G ⧸ V) := by
        have hpos : 0 < Fintype.card (G ⧸ V) := Fintype.card_pos
        by_contra hlt
        have hq1 : Fintype.card (G ⧸ V) = 1 := by omega
        rw [hq1, one_mul] at hLag
        exact hEq hLag
      calc 45 * 2 ^ m ≤ 32 * (2 * 2 ^ m) := by omega
        _ ≤ 32 * (Fintype.card (G ⧸ V) * 2 ^ m) :=
            Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ hq_ge2)
        _ = 32 * Fintype.card G := by rw [hLag]
    · have ht2 : 2 ≤ t := by omega
      have hq := no_two_torsion_diff_fortyfive_thirtyseconds_gap t ht2 h hh_val hh_no2
      have hpow : 2 ^ m = 2 ^ (t - 1) * 2 ^ (m + 1 - t) := by
        rw [← pow_add]; congr 1; omega
      calc 45 * 2 ^ m = (45 * 2 ^ (t - 1)) * 2 ^ (m + 1 - t) := by rw [hpow]; ring
        _ ≤ (32 * Fintype.card (G ⧸ V)) * 2 ^ (m + 1 - t) := Nat.mul_le_mul_right _ hq
        _ = 32 * (Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t)) := by ring
        _ = 32 * Fintype.card G := by rw [hLag]

/-- **HEADLINE THEOREM (Cyclic `(45/32) · 2^(n-1)` Bound for `IsValidMod`)**:
For every `n ≥ 3`, every `N > 0`, and every valid `n`-element subset `A ⊆ ZMod N` (`IsValidMod A`),
`45 * 2^(n - 1) ≤ 32 * N` (`N ≥ (45/32) · 2^(n - 1) = 1.40625 · 2^(n - 1)`). -/
theorem cyclic_min_modulus_fortyfive_thirtyseconds_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : A.card = n) (hval : IsValidMod A) :
    45 * 2 ^ (n - 1) ≤ 32 * N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_fortyfive_thirtyseconds_gap n (by omega) g hg with ⟨hcardEq, hexp2⟩ | hbound
  · exfalso
    have hN_eq : N = 2 ^ (n - 1) := by simpa [ZMod.card] using hcardEq
    have hN_ge4 : 4 ≤ N := by
      rw [hN_eq]
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h2one : (2 : ZMod N) = 0 := by
      have h := hexp2 (1 : ZMod N)
      simpa [nsmul_eq_mul] using h
    have hdiv : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp (by simpa using h2one)
    have hN_le2 : N ≤ 2 := Nat.le_of_dvd (by decide) hdiv
    omega
  · simpa [ZMod.card] using hbound

/-- Real-valued form of `cyclic_min_modulus_fortyfive_thirtyseconds_gap`:
`(45 / 32 : ℝ) * 2^(n - 1) ≤ N`. -/
theorem cyclic_min_modulus_fortyfive_thirtyseconds_real (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : A.card = n) (hval : IsValidMod A) :
    (45 / 32 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (N : ℝ) := by
  have h := cyclic_min_modulus_fortyfive_thirtyseconds_gap n N hn hN A hcard hval
  have hR : (45 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (32 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- **Odd-Order Finite Abelian Group `(45/32) · 2^(n-1)` Bound**:
For every odd-order finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g`,
`45 * 2^(n - 1) ≤ 32 * |G|`. -/
theorem odd_order_abelian_fortyfive_thirtyseconds_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    45 * 2 ^ (n - 1) ≤ 32 * Fintype.card G := by
  rcases non_elem2_abelian_fortyfive_thirtyseconds_gap n hn g hg with ⟨heq, _⟩ | hgap
  · exfalso
    have heven : Even (2 ^ (n - 1)) := Even.pow_of_ne_zero even_two (by omega)
    rw [← heq] at heven
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  · exact hgap

end HeadlineFortyFiveThirtySeconds

end MinModulusGap
