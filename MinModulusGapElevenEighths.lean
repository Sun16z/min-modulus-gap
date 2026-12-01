import MinModulusGapFourThirds

/-!
# Unconditional `(11/8) · 2^(n-1)` Constant-Factor Lower Bound via Exact `(L, D)` Conservation & `2 × 2` Symmetric Bollobás

This module upgrades the `(4/3) · 2^(n-1)` bound of `MinModulusGapFourThirds.lean` to the
unconditional **`(11/8) · 2^(n-1) = 1.375 · 2^(n-1)`** constant-factor lower bound across:
- all non-elementary-2 finite abelian groups (`n ≥ 2`),
- all odd-order finite abelian groups (`n ≥ 2`), and
- all cyclic groups `ZMod N` (`n ≥ 3`, verbatim `IsValidMod`),

capturing **75% of the entire gap** between Inal's `2^(n-1)` baseline and the sharp general-abelian
ceiling `(3/2) · 2^(n-1)` (attained by `ℤ/3ℤ × (ℤ/2ℤ)^(n-2)`), with **zero `Fin 6` casework** and
**zero `native_decide`**.
-/

open scoped BigOperators
open Finset

namespace MinModulusGap

section ElevenEighthsBound

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ## Helper: Subcube Cardinality inside `HalfSubsets i` -/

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
    intro hxAB
    rcases Finset.mem_union.mp hxAB with h1 | h2
    · exact hxA h1
    · exact Finset.disjoint_left.mp hSB hxS h2
  · intro S₁ hS₁ S₂ hS₂ heq
    have hA1 := (Finset.mem_filter.mp hS₁).2.1
    have hA2 := (Finset.mem_filter.mp hS₂).2.1
    rw [← Finset.sdiff_union_of_subset hA1, ← Finset.sdiff_union_of_subset hA2, heq]
  · intro T hT
    have hTR : T ⊆ R := Finset.mem_powerset.mp hT
    have hT_disjA : Disjoint T A :=
      Finset.disjoint_left.mpr fun x hx hA' => (Finset.mem_sdiff.mp (hTR hx)).2 (Finset.mem_union_left _ hA')
    have hT_disjB : Disjoint T B :=
      Finset.disjoint_left.mpr fun x hx hB' => (Finset.mem_sdiff.mp (hTR hx)).2 (Finset.mem_union_right _ hB')
    refine ⟨T ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi => ?_⟩,
      Finset.subset_union_right, Finset.disjoint_union_left.mpr ⟨hT_disjB, hdisj⟩⟩, ?_⟩
    · rcases Finset.mem_union.mp hi with hiT | hiA
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hTR hiT)).1).1 rfl
      · exact (Finset.mem_erase.mp (hA hiA)).1 rfl
    · rw [Finset.union_sdiff_cancel_right hT_disjA]

/-! ## Section 1: Exact `(L, D)` Global Conservation Law -/

private lemma exists_return_sigma (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) :
    ∃ L : ℕ, (L + 2) • diff g i + ssum g S ∈ SigmaSet g := by
  have hfin : IsOfFinAddOrder (diff g i) := isOfFinAddOrder_of_finite (diff g i)
  have hpos : 0 < addOrderOf (diff g i) := hfin.addOrderOf_pos
  have hge3 : 3 ≤ addOrderOf (diff g i) := by
    by_contra hlt
    have hle2 : addOrderOf (diff g i) ≤ 2 := by omega
    interval_cases hq : addOrderOf (diff g i)
    · have h1 : (1 : ℕ) • diff g i = 0 := hq ▸ addOrderOf_nsmul_eq_zero (diff g i)
      simp only [one_nsmul] at h1
      exact h2a (by rw [h1, smul_zero])
    · have h2 : (2 : ℕ) • diff g i = 0 := hq ▸ addOrderOf_nsmul_eq_zero (diff g i)
      exact h2a h2
  refine ⟨addOrderOf (diff g i) - 2, ?_⟩
  have heq : addOrderOf (diff g i) - 2 + 2 = addOrderOf (diff g i) := by omega
  rw [heq, addOrderOf_nsmul_eq_zero, zero_add]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ S)

/-- Minimal hole-run length `L(S) ≥ 0` such that `(L(S) + 2) • a_i + Φ(S) ∈ Σ`. -/
noncomputable def holeLen (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) : ℕ :=
  Nat.find (exists_return_sigma g i h2a S)

lemma holeLen_spec (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) :
    (holeLen g i h2a S + 2) • diff g i + ssum g S ∈ SigmaSet g :=
  Nat.find_spec (exists_return_sigma g i h2a S)

lemma holeLen_min (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) {k : ℕ} (hk : k < holeLen g i h2a S) :
    (k + 2) • diff g i + ssum g S ∉ SigmaSet g :=
  Nat.find_min (exists_return_sigma g i h2a S) hk

lemma holeLen_le_of_mem (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) {L : ℕ}
    (hL : (L + 2) • diff g i + ssum g S ∈ SigmaSet g) :
    holeLen g i h2a S ≤ L :=
  Nat.find_min' (exists_return_sigma g i h2a S) hL

/-- The unique return subset `T(S)` with `(L(S) + 2) • a_i + Φ(S) = Φ(T(S))`. -/
noncomputable def retSubset (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) : Finset (Fin m) :=
  (Finset.mem_image.mp (holeLen_spec g i h2a S)).choose

lemma retSubset_eq (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) :
    (holeLen g i h2a S + 2) • diff g i + ssum g S = ssum g (retSubset g i h2a S) :=
  (Finset.mem_image.mp (holeLen_spec g i h2a S)).choose_spec.2.symm

/-- Every first return `(L(S) + 2) • a_i + Φ(S)` lands in `HalfSubsets i` (never `H_1(i)`). -/
lemma retSubset_mem_half (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) {S : Finset (Fin m)} (hS : S ∈ HalfSubsets i) :
    retSubset g i h2a S ∈ HalfSubsets i := by
  have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hiT => ?_⟩
  have hT_split : ssum g (retSubset g i h2a S) = diff g i + ssum g ((retSubset g i h2a S).erase i) := by
    unfold ssum
    rw [← Finset.add_sum_erase _ _ hiT]
  have heq := retSubset_eq g i h2a S
  rw [hT_split] at heq
  cases hL : holeLen g i h2a S with
  | zero =>
      rw [hL, zero_add] at heq
      exact two_smul_ne_one_smul g hg i hiS (Finset.notMem_erase i _) heq
  | succ L' =>
      rw [hL] at heq
      have hprev : (L' + 2) • diff g i + ssum g S = ssum g ((retSubset g i h2a S).erase i) := by
        have hstep : (L' + 1 + 2) • diff g i = diff g i + (L' + 2) • diff g i := by
          rw [show L' + 1 + 2 = 1 + (L' + 2) by omega, add_nsmul, one_nsmul]
        rw [hstep, add_assoc] at heq
        exact add_left_cancel heq
      have hmem : (L' + 2) • diff g i + ssum g S ∈ SigmaSet g := by
        rw [hprev]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact holeLen_min g i h2a S (by omega : L' < holeLen g i h2a S) hmem

/-- `retSubset` is injective on `HalfSubsets i`, hence bijective on `HalfSubsets i`. -/
lemma retSubset_injOn (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    Set.InjOn (retSubset g i h2a) (HalfSubsets i) := by
  have haux : ∀ S₁ ∈ HalfSubsets i, ∀ S₂ ∈ HalfSubsets i,
      retSubset g i h2a S₁ = retSubset g i h2a S₂ →
      holeLen g i h2a S₁ ≤ holeLen g i h2a S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ hTeq hle
    have hiS₁ : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
    have hiS₂ : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
    have heq : (holeLen g i h2a S₁ + 2) • diff g i + ssum g S₁ =
        (holeLen g i h2a S₂ + 2) • diff g i + ssum g S₂ := by
      rw [retSubset_eq, retSubset_eq, hTeq]
    by_cases hEqL : holeLen g i h2a S₁ = holeLen g i h2a S₂
    · rw [hEqL] at heq
      exact ssum_injective g hg (add_left_cancel heq)
    · set k := holeLen g i h2a S₂ - holeLen g i h2a S₁
      have hsplit : holeLen g i h2a S₂ + 2 = (holeLen g i h2a S₁ + 2) + k := by omega
      have hcancel : k • diff g i + ssum g S₂ = ssum g S₁ := by
        have h1 : (holeLen g i h2a S₁ + 2) • diff g i + ssum g S₁ =
            (holeLen g i h2a S₁ + 2) • diff g i + (k • diff g i + ssum g S₂) := by
          calc (holeLen g i h2a S₁ + 2) • diff g i + ssum g S₁
              = (holeLen g i h2a S₂ + 2) • diff g i + ssum g S₂ := heq
            _ = ((holeLen g i h2a S₁ + 2) + k) • diff g i + ssum g S₂ := by rw [hsplit]
            _ = (holeLen g i h2a S₁ + 2) • diff g i + (k • diff g i + ssum g S₂) := by
                rw [add_nsmul, add_assoc]
        exact (add_left_cancel h1).symm
      by_cases hk_eq1 : k = 1
      · rw [hk_eq1, one_nsmul] at hcancel
        have hins : ssum g (insert i S₂) = ssum g S₁ := by
          unfold ssum; rw [Finset.sum_insert hiS₂]; exact hcancel
        exact False.elim (hiS₁ ((ssum_injective g hg hins) ▸ Finset.mem_insert_self i S₂))
      · have hklt : k - 2 < holeLen g i h2a S₂ := by omega
        have hmem : ((k - 2) + 2) • diff g i + ssum g S₂ ∈ SigmaSet g := by
          rw [show k - 2 + 2 = k by omega, hcancel]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ S₁)
        exact False.elim (holeLen_min g i h2a S₂ hklt hmem)
  intro S₁ hS₁ S₂ hS₂ hTeq
  rcases le_total (holeLen g i h2a S₁) (holeLen g i h2a S₂) with hle | hle
  · exact haux S₁ hS₁ S₂ hS₂ hTeq hle
  · exact (haux S₂ hS₂ S₁ hS₁ hTeq.symm hle).symm

/-- `retSubset` permutes `HalfSubsets i`, so `∑ S.card = ∑ (retSubset S).card`. -/
lemma sum_retSubset_card_eq (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    ∑ S ∈ HalfSubsets i, (retSubset g i h2a S).card = ∑ S ∈ HalfSubsets i, S.card := by
  have himg : (HalfSubsets i).image (retSubset g i h2a) = HalfSubsets i := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      exact retSubset_mem_half g hg i h2a hS
    · rw [Finset.card_image_of_injOn (retSubset_injOn g hg i h2a)]
  calc ∑ S ∈ HalfSubsets i, (retSubset g i h2a S).card
      = ∑ T ∈ (HalfSubsets i).image (retSubset g i h2a), T.card :=
          (Finset.sum_image (fun x hx y hy hxy => retSubset_injOn g hg i h2a hx hy hxy)).symm
    _ = ∑ T ∈ HalfSubsets i, T.card := by rw [himg]

/-- By `level_drop` (`L = 0`) and `multi_step_level_drop` (`L ≥ 1`), `|T(S)| ≤ |S| + L(S)`. -/
lemma retSubset_card_le (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) {S : Finset (Fin m)} (hS : S ∈ HalfSubsets i) :
    (retSubset g i h2a S).card ≤ S.card + holeLen g i h2a S := by
  have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
  have hiT : i ∉ retSubset g i h2a S := (Finset.mem_filter.mp (retSubset_mem_half g hg i h2a hS)).2
  have heq := retSubset_eq g i h2a S
  cases hL : holeLen g i h2a S with
  | zero =>
      rw [hL, zero_add] at heq; simp only [add_zero]
      exact level_drop g hg i hiS hiT heq
  | succ L' =>
      rw [hL] at heq
      have heq' : ssum g S + ((L' + 2) + 1) • diff g i = ssum g (retSubset g i h2a S) := by
        rw [add_comm, show L' + 2 + 1 = L' + 1 + 2 by omega]; exact heq
      have hms := multi_step_level_drop g hg i (by omega : 1 ≤ L' + 2) heq'
      omega

/-- Exact level-drop defect `Δ(S) := (|S| + L(S)) - |T(S)| ≥ 0`. -/
noncomputable def defect (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (S : Finset (Fin m)) : ℕ :=
  S.card + holeLen g i h2a S - (retSubset g i h2a S).card

/-- **Exact Hole-Run Packing Bound**: `∑_{S ∈ HalfSubsets i} L(S) ≤ |G| - 2^m`. -/
theorem sum_holeLen_le_excess (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    ∑ S ∈ HalfSubsets i, holeLen g i h2a S ≤ Fintype.card G - 2 ^ m := by
  let Runs := (HalfSubsets i).sigma fun S => Finset.range (holeLen g i h2a S)
  let HoleSet := Finset.univ.filter fun z : G => z ∉ SigmaSet g
  have hRuns_card : Runs.card = ∑ S ∈ HalfSubsets i, holeLen g i h2a S := by
    simp [Runs]
  have hHole_card : HoleSet.card = Fintype.card G - 2 ^ m := by
    have hdisj : Disjoint (SigmaSet g) HoleSet :=
      Finset.disjoint_left.mpr fun z hz hH => (Finset.mem_filter.mp hH).2 hz
    have hunion : SigmaSet g ∪ HoleSet = Finset.univ := by
      ext z; simp [HoleSet]; tauto
    have hsum : (SigmaSet g).card + HoleSet.card = Fintype.card G := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hsig : (SigmaSet g).card = 2 ^ m := by
      rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    omega
  rw [← hRuns_card, ← hHole_card]
  refine Finset.card_le_card_of_injOn (fun x => (x.2 + 2) • diff g i + ssum g x.1) ?_ ?_
  · intro x hx
    rcases Finset.mem_sigma.mp hx with ⟨_, hk⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, holeLen_min g i h2a x.1 (Finset.mem_range.mp hk)⟩
  · have haux : ∀ x₁ ∈ Runs, ∀ x₂ ∈ Runs,
        (x₁.2 + 2) • diff g i + ssum g x₁.1 = (x₂.2 + 2) • diff g i + ssum g x₂.1 →
        x₁.2 ≤ x₂.2 → x₁ = x₂ := by
      intro ⟨S₁, k₁⟩ hx₁ ⟨S₂, k₂⟩ hx₂ heq hle
      rcases Finset.mem_sigma.mp hx₁ with ⟨hS₁, hk₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨hS₂, hk₂⟩
      have hiS₁ : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
      have hiS₂ : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
      have hk₁' : k₁ < holeLen g i h2a S₁ := Finset.mem_range.mp hk₁
      have hk₂' : k₂ < holeLen g i h2a S₂ := Finset.mem_range.mp hk₂
      dsimp only at heq hle
      by_cases hEqk : k₁ = k₂
      · subst hEqk
        have hS := ssum_injective g hg (add_left_cancel heq)
        subst hS; rfl
      · set d := k₂ - k₁
        have hsplit : k₂ + 2 = (k₁ + 2) + d := by omega
        have hcancel : d • diff g i + ssum g S₂ = ssum g S₁ := by
          have h1 : (k₁ + 2) • diff g i + ssum g S₁ = (k₁ + 2) • diff g i + (d • diff g i + ssum g S₂) := by
            calc (k₁ + 2) • diff g i + ssum g S₁ = (k₂ + 2) • diff g i + ssum g S₂ := heq
              _ = ((k₁ + 2) + d) • diff g i + ssum g S₂ := by rw [hsplit]
              _ = (k₁ + 2) • diff g i + (d • diff g i + ssum g S₂) := by rw [add_nsmul, add_assoc]
          exact (add_left_cancel h1).symm
        by_cases hd_eq1 : d = 1
        · rw [hd_eq1, one_nsmul] at hcancel
          have hins : ssum g (insert i S₂) = ssum g S₁ := by
            unfold ssum; rw [Finset.sum_insert hiS₂]; exact hcancel
          exact False.elim (hiS₁ ((ssum_injective g hg hins) ▸ Finset.mem_insert_self i S₂))
        · have hdlt : d - 2 < holeLen g i h2a S₂ := by omega
          have hmem : ((d - 2) + 2) • diff g i + ssum g S₂ ∈ SigmaSet g := by
            rw [show d - 2 + 2 = d by omega, hcancel]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ S₁)
          exact False.elim (holeLen_min g i h2a S₂ hdlt hmem)
    intro x₁ hx₁ x₂ hx₂ heq
    rcases le_total x₁.2 x₂.2 with hle | hle
    · exact haux x₁ hx₁ x₂ hx₂ heq hle
    · exact (haux x₂ hx₂ x₁ hx₁ heq.symm hle).symm

/-- **Exact `(L, D)` Global Conservation Law**:
`∑_{S ∈ HalfSubsets i} Δ(S) = ∑_{S ∈ HalfSubsets i} L(S) ≤ |G| - 2^m`. -/
theorem sum_defect_eq_sum_holeLen (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    ∑ S ∈ HalfSubsets i, defect g i h2a S = ∑ S ∈ HalfSubsets i, holeLen g i h2a S := by
  have hpoint : ∀ S ∈ HalfSubsets i,
      (retSubset g i h2a S).card + defect g i h2a S = S.card + holeLen g i h2a S := fun S hS => by
    unfold defect
    exact Nat.add_sub_cancel' (retSubset_card_le g hg i h2a hS)
  have hsum := Finset.sum_congr rfl hpoint
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_retSubset_card_eq g hg i h2a] at hsum
  exact Nat.add_left_cancel hsum

lemma sum_holeLen_add_defect_le (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    ∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) ≤ 2 * (Fintype.card G - 2 ^ m) := by
  rw [Finset.sum_add_distrib, sum_defect_eq_sum_holeLen g hg i h2a]
  have h := sum_holeLen_le_excess g hg i h2a
  omega

/-! ## Section 2: Universal `2 × 2` Symmetric Bollobás Blocks `B(L_0, D_0)` & Binomial Ratio Bounds -/

/-- Minimal disjoint pairs `(A, B)` in `Fin m \ {i}` for grid cell `(L, D)`. -/
def GridPairs (g : Fin (m + 1) → G) (i : Fin m) (L D : ℕ) :
    Finset (Finset (Fin m) × Finset (Fin m)) :=
  ((Finset.univ.erase i).powerset ×ˢ (Finset.univ.erase i).powerset).filter fun p =>
    Disjoint p.1 p.2 ∧
      (p.1.card : ℤ) - (p.2.card : ℤ) = (D : ℤ) - (L : ℤ) ∧
      (L + 2) • diff g i + ssum g p.1 = ssum g p.2

/-- Subsets `S ∈ HalfSubsets i` landing in grid cell `(L, D)`. -/
noncomputable def GridClass (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (L D : ℕ) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S => holeLen g i h2a S = L ∧ defect g i h2a S = D

/-- The `2 × 2` block of pairs `{(L_0, D_0), (L_0, D_0 + 1), (L_0 + 1, D_0), (L_0 + 1, D_0 + 1)}`. -/
def GridBlock (g : Fin (m + 1) → G) (i : Fin m) (L₀ D₀ : ℕ) :
    Finset (Finset (Fin m) × Finset (Fin m)) :=
  (GridPairs g i L₀ D₀ ∪ GridPairs g i L₀ (D₀ + 1)) ∪
    (GridPairs g i (L₀ + 1) D₀ ∪ GridPairs g i (L₀ + 1) (D₀ + 1))

omit [Fintype G] in
lemma gridPairs_disjoint_of_ne_D (g : Fin (m + 1) → G) (i : Fin m) (L D₁ D₂ : ℕ) (hne : D₁ ≠ D₂) :
    Disjoint (GridPairs g i L D₁) (GridPairs g i L D₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_filter.mp hp1).2.2.1
  have h2 := (Finset.mem_filter.mp hp2).2.2.1
  omega

omit [Fintype G] in
lemma gridPairs_disjoint_of_L_succ (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (L D₁ D₂ : ℕ) :
    Disjoint (GridPairs g i L D₁) (GridPairs g i (L + 1) D₂) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (Finset.mem_filter.mp hp1).2.2.2
  have h2 := (Finset.mem_filter.mp hp2).2.2.2
  have hstep : (L + 1 + 2) • diff g i = diff g i + (L + 2) • diff g i := by
    rw [show L + 1 + 2 = 1 + (L + 2) by omega, add_nsmul, one_nsmul]
  rw [hstep, add_assoc, h1] at h2
  have ha0 : diff g i = 0 := add_right_cancel (h2.trans (zero_add (ssum g p.2)).symm)
  exact h2a (by rw [ha0, smul_zero])

/-- Canonical minimal pair `(S \ T(S), T(S) \ S)` associated to any `S ∈ HalfSubsets i`. -/
lemma pair_mem_gridPairs (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) {S : Finset (Fin m)} (hS : S ∈ HalfSubsets i) :
    (S \ retSubset g i h2a S, retSubset g i h2a S \ S) ∈
      GridPairs g i (holeLen g i h2a S) (defect g i h2a S) := by
  set T := retSubset g i h2a S
  have hThalf : T ∈ HalfSubsets i := retSubset_mem_half g hg i h2a hS
  have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
  have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr ?_,
    Finset.mem_powerset.mpr ?_⟩,
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1,
    ?_, ?_⟩
  · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ x⟩
  · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ x⟩
  · have hSsp := Finset.card_sdiff_add_card_inter S T
    have hTsp := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at hTsp
    have hle : T.card ≤ S.card + holeLen g i h2a S := retSubset_card_le g hg i h2a hS
    have hdef : defect g i h2a S = S.card + holeLen g i h2a S - T.card := rfl
    dsimp only
    omega
  · have hSsum : ssum g S = ssum g (S \ T) + ssum g (S ∩ T) := by
      unfold ssum; rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
    have hTsum : ssum g T = ssum g (T \ S) + ssum g (S ∩ T) := by
      unfold ssum
      rw [← Finset.sum_union (by rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter T S),
        Finset.inter_comm, Finset.sdiff_union_inter]
    have heq : (holeLen g i h2a S + 2) • diff g i + ssum g S = ssum g T := retSubset_eq g i h2a S
    rw [hSsum, hTsum, ← add_assoc] at heq
    exact add_right_cancel heq

omit [Fintype G] in
/-- Cross-intersection lemma for ANY two distinct pairs in the `2 × 2` block `GridBlock g i L₀ D₀`. -/
lemma gridBlock_cross_nonempty (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {L₁ L₂ D₁ D₂ : ℕ} {p₁ p₂ : Finset (Fin m) × Finset (Fin m)}
    (hp₁ : p₁ ∈ GridPairs g i L₁ D₁) (hp₂ : p₂ ∈ GridPairs g i L₂ D₂)
    (hL : (L₁ : ℤ) - (L₂ : ℤ) ≥ -1) (hD : (D₁ : ℤ) - (D₂ : ℤ) ≤ 1)
    (hne : L₁ ≠ L₂ ∨ p₁ ≠ p₂) :
    ¬ Disjoint p₁.2 p₂.1 := by
  intro hdisj
  have hsub₁ := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
  have hsub₂ := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
  have hA₁i : i ∉ p₁.1 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hsub₁.1 h)).1 rfl
  have hB₁i : i ∉ p₁.2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hsub₁.2 h)).1 rfl
  have hA₂i : i ∉ p₂.1 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hsub₂.1 h)).1 rfl
  have hB₂i : i ∉ p₂.2 := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hsub₂.2 h)).1 rfl
  have hd₁ : Disjoint p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2.1
  have hd₂ : Disjoint p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2.1
  have hc₁ : (p₁.1.card : ℤ) - (p₁.2.card : ℤ) = (D₁ : ℤ) - (L₁ : ℤ) := (Finset.mem_filter.mp hp₁).2.2.1
  have hc₂ : (p₂.1.card : ℤ) - (p₂.2.card : ℤ) = (D₂ : ℤ) - (L₂ : ℤ) := (Finset.mem_filter.mp hp₂).2.2.1
  have heq₁ : (L₁ + 2) • diff g i + ssum g p₁.1 = ssum g p₁.2 := (Finset.mem_filter.mp hp₁).2.2.2
  have heq₂ : (L₂ + 2) • diff g i + ssum g p₂.1 = ssum g p₂.2 := (Finset.mem_filter.mp hp₂).2.2.2
  let d : Fin m → ℤ := fun j =>
    (if j = i then (L₁ : ℤ) - (L₂ : ℤ) else 0) +
    (if j ∈ p₁.1 then 1 else 0) + (if j ∈ p₂.2 then 1 else 0) -
    (if j ∈ p₁.2 then 1 else 0) - (if j ∈ p₂.1 then 1 else 0)
  have hd_ge : ∀ j, -1 ≤ d j := by
    intro j
    by_cases hji : j = i
    · subst hji; simp only [d, ↓reduceIte, hA₁i, hB₁i, hA₂i, hB₂i]; omega
    · simp only [d, hji, ↓reduceIte]
      by_cases h1 : j ∈ p₁.2
      · have h2 : j ∉ p₂.1 := Finset.disjoint_left.mp hdisj h1
        simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, ↓reduceIte]; split_ifs <;> omega
  have hd_sum_le : ∑ j : Fin m, d j ≤ 1 := by
    have hcalc : ∑ j : Fin m, d j =
        ((L₁ : ℤ) - (L₂ : ℤ)) + (p₁.1.card : ℤ) + (p₂.2.card : ℤ) -
        (p₁.2.card : ℤ) - (p₂.1.card : ℤ) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  have hd_val : ∑ j : Fin m, d j • diff g j = 0 := by
    have hcalc : ∑ j : Fin m, d j • diff g j =
        ((L₁ : ℤ) - (L₂ : ℤ)) • diff g i + ssum g p₁.1 + ssum g p₂.2 -
        ssum g p₁.2 - ssum g p₂.1 := by
      simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    rw [hcalc, ← heq₁, ← heq₂]
    have hL1 : ((L₁ + 2 : ℕ) • diff g i) = ((L₁ : ℤ) + 2) • diff g i := by
      rw [← natCast_zsmul]; push_cast; rfl
    have hL2 : ((L₂ + 2 : ℕ) • diff g i) = ((L₂ : ℤ) + 2) • diff g i := by
      rw [← natCast_zsmul]; push_cast; rfl
    rw [hL1, hL2, sub_zsmul, add_zsmul, add_zsmul]
    abel
  have hd0 := no_valid_relation g hg d hd_ge hd_sum_le hd_val
  rcases hne with hneL | hnep
  · have hdi := hd0 i
    simp only [d, ↓reduceIte, hA₁i, hB₁i, hA₂i, hB₂i] at hdi
    omega
  · apply hnep
    have hA : p₁.1 = p₂.1 := by
      ext j
      have hdj := hd0 j
      by_cases hji : j = i
      · subst hji; simp [hA₁i, hA₂i]
      · simp only [d, hji, ↓reduceIte] at hdj
        constructor <;> intro hj
        · have hnb1 : j ∉ p₁.2 := Finset.disjoint_left.mp hd₁ hj
          by_contra hna2
          simp only [hj, hnb1, hna2, ↓reduceIte] at hdj
          split_ifs at hdj <;> omega
        · have hnb2 : j ∉ p₂.2 := Finset.disjoint_left.mp hd₂ hj
          have hnb1 : j ∉ p₁.2 := Finset.disjoint_right.mp hdisj hj
          by_contra hna1
          simp only [hj, hnb2, hnb1, hna1, ↓reduceIte] at hdj
          omega
    have hB : p₁.2 = p₂.2 := by
      ext j
      have hdj := hd0 j
      by_cases hji : j = i
      · subst hji; simp [hB₁i, hB₂i]
      · simp only [d, hji, ↓reduceIte] at hdj
        constructor <;> intro hj
        · have hna1 : j ∉ p₁.1 := Finset.disjoint_right.mp hd₁ hj
          have hna2 : j ∉ p₂.1 := Finset.disjoint_left.mp hdisj hj
          by_contra hnb2
          simp only [hj, hna1, hna2, hnb2, ↓reduceIte] at hdj
          omega
        · have hna2 : j ∉ p₂.1 := Finset.disjoint_right.mp hd₂ hj
          by_contra hnb1
          simp only [hj, hna2, hnb1, ↓reduceIte] at hdj
          split_ifs at hdj <;> omega
    exact Prod.ext hA hB

omit [Fintype G] in
/-- **Universal `2 × 2` Symmetric Bollobás Theorem**:
For any `L₀, D₀`, `∑_{p ∈ GridBlock g i L₀ D₀} 1 / C(|A|+|B|, |A|) ≤ 1`. -/
theorem gridBlock_bollobas (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (L₀ D₀ : ℕ) :
    ∑ p ∈ GridBlock g i L₀ D₀, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 1 := by
  have hmem_LD : ∀ {p}, p ∈ GridBlock g i L₀ D₀ →
      ∃ L D, (L = L₀ ∨ L = L₀ + 1) ∧ (D = D₀ ∨ D = D₀ + 1) ∧ p ∈ GridPairs g i L D := by
    intro p hp
    simp only [GridBlock, Finset.mem_union] at hp
    rcases hp with (h | h) | (h | h)
    · exact ⟨L₀, D₀, Or.inl rfl, Or.inl rfl, h⟩
    · exact ⟨L₀, D₀ + 1, Or.inl rfl, Or.inr rfl, h⟩
    · exact ⟨L₀ + 1, D₀, Or.inr rfl, Or.inl rfl, h⟩
    · exact ⟨L₀ + 1, D₀ + 1, Or.inr rfl, Or.inr rfl, h⟩
  refine bollobas_two_families (Finset.univ.erase i).card (Finset.univ.erase i) rfl
    (GridBlock g i L₀ D₀)
    (fun p hp => by
      obtain ⟨_, _, _, _, hgp⟩ := hmem_LD hp
      have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hgp).1
      exact ⟨Finset.mem_powerset.mp hpr.1, Finset.mem_powerset.mp hpr.2, (Finset.mem_filter.mp hgp).2.1⟩)
    (fun p hp q hq hne => by
      obtain ⟨L₁, D₁, hL₁, hD₁, hp1⟩ := hmem_LD hp
      obtain ⟨L₂, D₂, hL₂, hD₂, hq2⟩ := hmem_LD hq
      have hcross := gridBlock_cross_nonempty g hg i hq2 hp1
        (by rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl <;> omega)
        (by rcases hD₁ with rfl | rfl <;> rcases hD₂ with rfl | rfl <;> omega)
        (Or.inr hne.symm)
      simpa [disjoint_comm] using hcross)

/-- Every `S ∈ GridClass g i h2a L D` maps into a subcube of some `p ∈ GridPairs g i L D`. -/
lemma card_gridClass_le_sum_subcubes (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (L D : ℕ) :
    (GridClass g i h2a L D).card ≤
      ∑ p ∈ GridPairs g i L D, 2 ^ (m - 1 - p.1.card - p.2.card) := by
  have hsub : GridClass g i h2a L D ⊆
      (GridPairs g i L D).biUnion fun p =>
        (HalfSubsets i).filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have ⟨hSL, hSD⟩ := (Finset.mem_filter.mp hS).2
    have hmem := pair_mem_gridPairs g hg i h2a hShalf
    rw [hSL, hSD] at hmem
    exact Finset.mem_biUnion.mpr ⟨_, hmem, Finset.mem_filter.mpr ⟨hShalf, Finset.sdiff_subset,
      Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp hx).2⟩⟩
  calc (GridClass g i h2a L D).card
      ≤ ((GridPairs g i L D).biUnion fun p =>
          (HalfSubsets i).filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ GridPairs g i L D, ((HalfSubsets i).filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card :=
          Finset.card_biUnion_le
    _ = ∑ p ∈ GridPairs g i L D, 2 ^ (m - 1 - p.1.card - p.2.card) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
          exact card_halfSubsets_subcube_118 i p.1 p.2
            (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2)
            (Finset.mem_filter.mp hp).2.1

/-- General weighted Bollobás transfer. -/
lemma sum_subcubes_le_ratio_mul_bollobas {P : Finset (Finset (Fin m) × Finset (Fin m))}
    (hsub : ∀ p ∈ P, p.1.card + p.2.card ≤ m - 1) {R : ℝ}
    (hR : ∀ p ∈ P, (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ R * (2 : ℝ) ^ (p.1.card + p.2.card)) :
    (∑ p ∈ P, (2 ^ (m - 1 - p.1.card - p.2.card) : ℝ)) ≤
      R * (2 : ℝ) ^ (m - 1) * ∑ p ∈ P, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hle := hsub p hp
  have hch_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
  have hpow : (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card) =
      (2 : ℝ) ^ (m - 1) := by
    rw [← pow_add]; congr 1; omega
  have hRp := hR p hp
  rw [mul_one_div, le_div_iff₀ hch_pos]
  calc (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)
      ≤ (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (R * (2 : ℝ) ^ (p.1.card + p.2.card)) :=
          mul_le_mul_of_nonneg_left hRp (by positivity)
    _ = R * ((2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card)) := by ring
    _ = R * (2 : ℝ) ^ (m - 1) := by rw [hpow]

/-! ### Exact Supremum Binomial Ratio Lemmas -/

lemma choose_le_half_pow (a b : ℕ) (hpos : 1 ≤ a + b) :
    2 * Nat.choose (a + b) a ≤ 2 ^ (a + b) := by
  rcases Nat.even_or_odd (a + b) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have h2s : a + b = 2 * s := by omega
    rw [h2s]
    have hmax : Nat.choose (2 * s) a ≤ Nat.choose (2 * s) s := by
      simpa [Nat.mul_div_right s (by decide : 0 < 2)] using Nat.choose_le_middle a (2 * s)
    have hmid : 2 * Nat.choose (2 * s) s ≤ 2 ^ (2 * s) := by
      rcases s with _ | _ | k
      · omega
      · decide
      · have h38 := choose_even_le_three_eighths (k + 1 + 1) (by omega)
        omega
    omega
  · have h2s : a + b = 2 * s + 1 := by omega
    rw [h2s]
    have hmax : Nat.choose (2 * s + 1) a ≤ Nat.choose (2 * s + 1) s := by
      simpa [show (2 * s + 1) / 2 = s by omega] using Nat.choose_le_middle a (2 * s + 1)
    have hmid := choose_odd_le_half s
    omega

lemma choose_le_three_eighths_pow (a b : ℕ) (hge3 : 3 ≤ a + b) :
    8 * Nat.choose (a + b) a ≤ 3 * 2 ^ (a + b) := by
  rcases Nat.even_or_odd (a + b) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have h2s : a + b = 2 * s := by omega
    rw [h2s]
    have hmax : Nat.choose (2 * s) a ≤ Nat.choose (2 * s) s := by
      simpa [Nat.mul_div_right s (by decide : 0 < 2)] using Nat.choose_le_middle a (2 * s)
    have hmid := choose_even_le_three_eighths s (by omega)
    omega
  · have h2s : a + b = 2 * s + 1 := by omega
    rw [h2s]
    have hmax : Nat.choose (2 * s + 1) a ≤ Nat.choose (2 * s + 1) s := by
      simpa [show (2 * s + 1) / 2 = s by omega] using Nat.choose_le_middle a (2 * s + 1)
    have hmid := choose_odd_le_three_eighths s (by omega)
    omega

lemma choose_diff_two_le_quarter : ∀ k : ℕ, 4 * Nat.choose (2 * k + 2) k ≤ 2 ^ (2 * k + 2) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
      have h1 : (k + 1) * Nat.choose (2 * k + 4) (k + 1) = (2 * k + 4) * Nat.choose (2 * k + 3) k := by
        have h := Nat.add_one_mul_choose_eq (2 * k + 3) k
        rw [show 2 * k + 3 + 1 = 2 * k + 4 by omega, mul_comm _ (k + 1)] at h
        exact h.symm
      have h2 : (k + 3) * Nat.choose (2 * k + 3) k = (2 * k + 3) * Nat.choose (2 * k + 2) k := by
        have hsym1 : Nat.choose (2 * k + 3) k = Nat.choose (2 * k + 3) (k + 3) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 3)]; congr 1; omega
        have hsym2 : Nat.choose (2 * k + 2) k = Nat.choose (2 * k + 2) (k + 2) := by
          rw [← Nat.choose_symm (by omega : k ≤ 2 * k + 2)]; congr 1; omega
        rw [hsym1, hsym2]
        have h := Nat.add_one_mul_choose_eq (2 * k + 2) (k + 2)
        rw [show k + 2 + 1 = k + 3 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega,
          mul_comm _ (k + 3)] at h
        exact h.symm
      have hstep : (k + 1) * (k + 3) * Nat.choose (2 * k + 4) (k + 1) =
          (2 * k + 4) * (2 * k + 3) * Nat.choose (2 * k + 2) k := by
        calc (k + 1) * (k + 3) * Nat.choose (2 * k + 4) (k + 1)
            = (k + 3) * ((k + 1) * Nat.choose (2 * k + 4) (k + 1)) := by ring
          _ = (k + 3) * ((2 * k + 4) * Nat.choose (2 * k + 3) k) := by rw [h1]
          _ = (2 * k + 4) * ((k + 3) * Nat.choose (2 * k + 3) k) := by ring
          _ = (2 * k + 4) * ((2 * k + 3) * Nat.choose (2 * k + 2) k) := by rw [h2]
          _ = (2 * k + 4) * (2 * k + 3) * Nat.choose (2 * k + 2) k := by ring
      have hpow : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add]; ring
      rw [hpow]
      have hmul : (k + 1) * (k + 3) * (4 * Nat.choose (2 * (k + 1) + 2) (k + 1)) ≤
          (k + 1) * (k + 3) * (4 * 2 ^ (2 * k + 2)) := by
        calc (k + 1) * (k + 3) * (4 * Nat.choose (2 * (k + 1) + 2) (k + 1))
            = 4 * ((k + 1) * (k + 3) * Nat.choose (2 * k + 4) (k + 1)) := by
                rw [show 2 * (k + 1) + 2 = 2 * k + 4 by omega]; ring
          _ = (2 * k + 4) * (2 * k + 3) * (4 * Nat.choose (2 * k + 2) k) := by rw [hstep]; ring
          _ ≤ (2 * k + 4) * (2 * k + 3) * 2 ^ (2 * k + 2) := Nat.mul_le_mul_left _ ih
          _ ≤ 4 * (k + 1) * (k + 3) * 2 ^ (2 * k + 2) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = (k + 1) * (k + 3) * (4 * 2 ^ (2 * k + 2)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma choose_abs_diff_two_le_quarter (a b : ℕ) (hdiff : (a : ℤ) - (b : ℤ) = 2 ∨ (a : ℤ) - (b : ℤ) = -2) :
    4 * Nat.choose (a + b) a ≤ 2 ^ (a + b) := by
  rcases hdiff with hpos | hneg
  · have ha : a = b + 2 := by omega
    rw [ha, show b + 2 + b = 2 * b + 2 by omega,
      ← Nat.choose_symm (by omega : b + 2 ≤ 2 * b + 2),
      show 2 * b + 2 - (b + 2) = b by omega]
    exact choose_diff_two_le_quarter b
  · have hb : b = a + 2 := by omega
    rw [hb, show a + (a + 2) = 2 * a + 2 by omega]
    exact choose_diff_two_le_quarter a

lemma choose_diff_three_le_21_128 : ∀ k : ℕ, 128 * Nat.choose (2 * k + 3) k ≤ 21 * 2 ^ (2 * k + 3) := by
  intro k
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
      suffices hge : ∀ n : ℕ, 2 ≤ n → 128 * Nat.choose (2 * n + 3) n ≤ 21 * 2 ^ (2 * n + 3) from
        hge (k + 3) (by omega)
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ t ht ih =>
          have h1 : (t + 1) * Nat.choose (2 * t + 5) (t + 1) = (2 * t + 5) * Nat.choose (2 * t + 4) t := by
            have h := Nat.add_one_mul_choose_eq (2 * t + 4) t
            rw [show 2 * t + 4 + 1 = 2 * t + 5 by omega, mul_comm _ (t + 1)] at h
            exact h.symm
          have h2 : (t + 4) * Nat.choose (2 * t + 4) t = (2 * t + 4) * Nat.choose (2 * t + 3) t := by
            have hsym1 : Nat.choose (2 * t + 4) t = Nat.choose (2 * t + 4) (t + 4) := by
              rw [← Nat.choose_symm (by omega : t ≤ 2 * t + 4)]; congr 1; omega
            have hsym2 : Nat.choose (2 * t + 3) t = Nat.choose (2 * t + 3) (t + 3) := by
              rw [← Nat.choose_symm (by omega : t ≤ 2 * t + 3)]; congr 1; omega
            rw [hsym1, hsym2]
            have h := Nat.add_one_mul_choose_eq (2 * t + 3) (t + 3)
            rw [show t + 3 + 1 = t + 4 by omega, show 2 * t + 3 + 1 = 2 * t + 4 by omega,
              mul_comm _ (t + 4)] at h
            exact h.symm
          have hstep : (t + 1) * (t + 4) * Nat.choose (2 * t + 5) (t + 1) =
              (2 * t + 5) * (2 * t + 4) * Nat.choose (2 * t + 3) t := by
            calc (t + 1) * (t + 4) * Nat.choose (2 * t + 5) (t + 1)
                = (t + 4) * ((t + 1) * Nat.choose (2 * t + 5) (t + 1)) := by ring
              _ = (t + 4) * ((2 * t + 5) * Nat.choose (2 * t + 4) t) := by rw [h1]
              _ = (2 * t + 5) * ((t + 4) * Nat.choose (2 * t + 4) t) := by ring
              _ = (2 * t + 5) * ((2 * t + 4) * Nat.choose (2 * t + 3) t) := by rw [h2]
              _ = (2 * t + 5) * (2 * t + 4) * Nat.choose (2 * t + 3) t := by ring
          have hpow : 2 ^ (2 * (t + 1) + 3) = 4 * 2 ^ (2 * t + 3) := by
            rw [show 2 * (t + 1) + 3 = (2 * t + 3) + 2 by omega, pow_add]; ring
          rw [hpow]
          have hmul : (t + 1) * (t + 4) * (128 * Nat.choose (2 * (t + 1) + 3) (t + 1)) ≤
              (t + 1) * (t + 4) * (21 * (4 * 2 ^ (2 * t + 3))) := by
            calc (t + 1) * (t + 4) * (128 * Nat.choose (2 * (t + 1) + 3) (t + 1))
                = 128 * ((t + 1) * (t + 4) * Nat.choose (2 * t + 5) (t + 1)) := by
                    rw [show 2 * (t + 1) + 3 = 2 * t + 5 by omega]; ring
              _ = (2 * t + 5) * (2 * t + 4) * (128 * Nat.choose (2 * t + 3) t) := by rw [hstep]; ring
              _ ≤ (2 * t + 5) * (2 * t + 4) * (21 * 2 ^ (2 * t + 3)) := Nat.mul_le_mul_left _ ih
              _ ≤ (4 * (t + 1) * (t + 4)) * (21 * 2 ^ (2 * t + 3)) :=
                    Nat.mul_le_mul_right _ (by nlinarith)
              _ = (t + 1) * (t + 4) * (21 * (4 * 2 ^ (2 * t + 3))) := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by positivity)

lemma choose_abs_diff_three_le_21_128 (a b : ℕ) (hdiff : (a : ℤ) - (b : ℤ) = 3 ∨ (a : ℤ) - (b : ℤ) = -3) :
    128 * Nat.choose (a + b) a ≤ 21 * 2 ^ (a + b) := by
  rcases hdiff with hpos | hneg
  · have ha : a = b + 3 := by omega
    rw [ha, show b + 3 + b = 2 * b + 3 by omega,
      ← Nat.choose_symm (by omega : b + 3 ≤ 2 * b + 3),
      show 2 * b + 3 - (b + 3) = b by omega]
    exact choose_diff_three_le_21_128 b
  · have hb : b = a + 3 := by omega
    rw [hb, show a + (a + 3) = 2 * a + 3 by omega]
    exact choose_diff_three_le_21_128 a

/-! ## Section 3: Small-Order Sharp Ceiling Theorems (`3a_i = 0` and `5a_i = 0`) -/

/-- **Order-3 Sharp Ceiling (`3/2`)**: if `3 • a_i = 0` (and `2 • a_i ≠ 0`), then `3 * 2^m ≤ 2 * |G|`. -/
theorem three_smul_eq_zero_three_halves_gap (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (h3a : 3 • diff g i = 0) :
    3 * 2 ^ m ≤ 2 * Fintype.card G := by
  have hm1 : 1 ≤ m := Fin.pos i
  have hL_ge1 : ∀ S ∈ HalfSubsets i, 1 ≤ holeLen g i h2a S := by
    intro S hS
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    by_contra h0
    have hL0 : holeLen g i h2a S = 0 := by omega
    have hT := retSubset_mem_half g hg i h2a hS
    have hiT : i ∉ retSubset g i h2a S := (Finset.mem_filter.mp hT).2
    have heq := retSubset_eq g i h2a S
    rw [hL0, zero_add] at heq
    have hadd : diff g i + ssum g (retSubset g i h2a S) = ssum g S := by
      rw [← heq, ← add_assoc, show diff g i + 2 • diff g i = 3 • diff g i by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul], h3a, zero_add]
    have hins : ssum g (insert i (retSubset g i h2a S)) = ssum g S := by
      unfold ssum; rw [Finset.sum_insert hiT]; exact hadd
    exact hiS ((ssum_injective g hg hins) ▸ Finset.mem_insert_self i _)
  have hex := sum_holeLen_le_excess g hg i h2a
  have hsum : (HalfSubsets i).card ≤ ∑ S ∈ HalfSubsets i, holeLen g i h2a S := by
    calc (HalfSubsets i).card = ∑ _S ∈ HalfSubsets i, 1 := by simp
      _ ≤ ∑ S ∈ HalfSubsets i, holeLen g i h2a S := Finset.sum_le_sum hL_ge1
  have hhc := card_halfSubsets_eq5 i
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ]; ring
  have hleG : 2 ^ m ≤ Fintype.card G := by
    have := Finset.card_le_univ (SigmaSet g)
    rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simpa using this
  omega

/-- **Order-5 Super-Ceiling (`15/8 > 3/2`)**: if `5 • a_i = 0` (and `2 • a_i ≠ 0`), then
`15 * 2^m ≤ 8 * |G|`. -/
theorem five_smul_eq_zero_fifteen_eighths_gap (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (h5a : 5 • diff g i = 0) :
    15 * 2 ^ m ≤ 8 * Fintype.card G := by
  have hm1 : 1 ≤ m := Fin.pos i
  have h3a : 3 • diff g i ≠ 0 := fun h3 => by
    have h2 : 2 • diff g i = 0 := by
      have := congrArg (· - 3 • diff g i) h5a
      rw [show 5 • diff g i - 3 • diff g i = 2 • diff g i by
        rw [show (5 : ℕ) = 2 + 3 by rfl, add_nsmul, add_sub_cancel_right], h3, sub_zero] at this
      exact this
    exact h2a h2
  have hL_le3 : ∀ S ∈ HalfSubsets i, holeLen g i h2a S ≤ 3 := fun S _ => by
    refine holeLen_le_of_mem g i h2a S ?_
    rw [show (3 + 2 : ℕ) = 5 by rfl, h5a, zero_add]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ S)
  have hL_ne2 : ∀ S ∈ HalfSubsets i, holeLen g i h2a S ≠ 2 := by
    intro S hS hL2
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hiT : i ∉ retSubset g i h2a S := (Finset.mem_filter.mp (retSubset_mem_half g hg i h2a hS)).2
    have heq := retSubset_eq g i h2a S
    rw [hL2] at heq
    have hadd : diff g i + ssum g (retSubset g i h2a S) = ssum g S := by
      rw [← heq, ← add_assoc, show diff g i + (2 + 2) • diff g i = 5 • diff g i by
        calc diff g i + (2 + 2) • diff g i = 1 • diff g i + 4 • diff g i := by rw [one_nsmul]
          _ = (1 + 4) • diff g i := (add_nsmul (diff g i) 1 4).symm
          _ = 5 • diff g i := rfl, h5a, zero_add]
    have hins : ssum g (insert i (retSubset g i h2a S)) = ssum g S := by
      unfold ssum; rw [Finset.sum_insert hiT]; exact hadd
    exact hiS ((ssum_injective g hg hins) ▸ Finset.mem_insert_self i _)
  let L0 := (HalfSubsets i).filter fun S => holeLen g i h2a S = 0
  let L1 := (HalfSubsets i).filter fun S => holeLen g i h2a S = 1
  have h0_to_1 : ∀ S ∈ L0, retSubset g i h2a S ∈ L1 ∧ defect g i h2a S ≤ 1 := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have hSL : holeLen g i h2a S = 0 := (Finset.mem_filter.mp hS).2
    have hThalf := retSubset_mem_half g hg i h2a hShalf
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have heq := retSubset_eq g i h2a S
    rw [hSL, zero_add] at heq
    have h3T : 3 • diff g i + ssum g (retSubset g i h2a S) = ssum g S := by
      rw [← heq, ← add_assoc, show 3 • diff g i + 2 • diff g i = 5 • diff g i by
        rw [show (5 : ℕ) = 3 + 2 by rfl, add_nsmul], h5a, zero_add]
    have hT_ne0 : holeLen g i h2a (retSubset g i h2a S) ≠ 0 := by
      intro hT0
      have hTeq := retSubset_eq g i h2a (retSubset g i h2a S)
      rw [hT0, zero_add] at hTeq
      have hRT := retSubset_mem_half g hg i h2a hThalf
      have hiRT : i ∉ retSubset g i h2a (retSubset g i h2a S) := (Finset.mem_filter.mp hRT).2
      have hadd : diff g i + ssum g (retSubset g i h2a (retSubset g i h2a S)) = ssum g S := by
        rw [← hTeq, ← add_assoc, show diff g i + 2 • diff g i = 3 • diff g i by
          rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul], h3T]
      have hins : ssum g (insert i (retSubset g i h2a (retSubset g i h2a S))) = ssum g S := by
        unfold ssum; rw [Finset.sum_insert hiRT]; exact hadd
      exact hiS ((ssum_injective g hg hins) ▸ Finset.mem_insert_self i _)
    have hT_le1 : holeLen g i h2a (retSubset g i h2a S) ≤ 1 := by
      refine holeLen_le_of_mem g i h2a _ ?_
      rw [show (1 + 2 : ℕ) = 3 by rfl, h3T]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ S)
    have hT_eq1 : holeLen g i h2a (retSubset g i h2a S) = 1 := by omega
    have hms := multi_step_level_drop g hg i (by omega : 1 ≤ 2)
      (by rw [add_comm]; exact h3T : ssum g (retSubset g i h2a S) + (2 + 1) • diff g i = ssum g S)
    refine ⟨Finset.mem_filter.mpr ⟨hThalf, hT_eq1⟩, ?_⟩
    unfold defect; rw [hSL]; omega
  have h1_to_0 : ∀ T ∈ L1, retSubset g i h2a T ∈ L0 ∧ defect g i h2a T ≤ 1 := by
    intro T hT
    have hThalf := (Finset.mem_filter.mp hT).1
    have hTL : holeLen g i h2a T = 1 := (Finset.mem_filter.mp hT).2
    have hShalf := retSubset_mem_half g hg i h2a hThalf
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hiS : i ∉ retSubset g i h2a T := (Finset.mem_filter.mp hShalf).2
    have heq := retSubset_eq g i h2a T
    rw [hTL] at heq
    have h2S : 2 • diff g i + ssum g (retSubset g i h2a T) = ssum g T := by
      rw [← heq, ← add_assoc, show 2 • diff g i + (1 + 2) • diff g i = 5 • diff g i by
        rw [← add_nsmul], h5a, zero_add]
    have hS_eq0 : holeLen g i h2a (retSubset g i h2a T) = 0 := by
      have hle := holeLen_le_of_mem g i h2a (retSubset g i h2a T)
        (by rw [zero_add, h2S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ T))
      omega
    have hld := level_drop g hg i hiS hiT h2S
    refine ⟨Finset.mem_filter.mpr ⟨hShalf, hS_eq0⟩, ?_⟩
    unfold defect; rw [hTL]; omega
  have hL0_eq_L1 : L0.card = L1.card := by
    have hle1 : L0.card ≤ L1.card :=
      Finset.card_le_card_of_injOn (retSubset g i h2a)
        (fun S hS => (h0_to_1 S hS).1)
        (fun S₁ hS₁ S₂ hS₂ heq =>
          retSubset_injOn g hg i h2a (Finset.mem_filter.mp hS₁).1 (Finset.mem_filter.mp hS₂).1 heq)
    have hle2 : L1.card ≤ L0.card :=
      Finset.card_le_card_of_injOn (retSubset g i h2a)
        (fun T hT => (h1_to_0 T hT).1)
        (fun T₁ hT₁ T₂ hT₂ heq =>
          retSubset_injOn g hg i h2a (Finset.mem_filter.mp hT₁).1 (Finset.mem_filter.mp hT₂).1 heq)
    omega
  have hL0_sub : L0 ⊆ GridClass g i h2a 0 0 ∪ GridClass g i h2a 0 1 := by
    intro S hS
    have hd := (h0_to_1 S hS).2
    have hShalf := (Finset.mem_filter.mp hS).1
    have hSL := (Finset.mem_filter.mp hS).2
    rcases (by omega : defect g i h2a S = 0 ∨ defect g i h2a S = 1) with hd0 | hd1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hShalf, hSL, hd0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hShalf, hSL, hd1⟩)
  have hL1_sub : L1 ⊆ GridClass g i h2a 1 0 ∪ GridClass g i h2a 1 1 := by
    intro T hT
    have hd := (h1_to_0 T hT).2
    have hThalf := (Finset.mem_filter.mp hT).1
    have hTL := (Finset.mem_filter.mp hT).2
    rcases (by omega : defect g i h2a T = 0 ∨ defect g i h2a T = 1) with hd0 | hd1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hThalf, hTL, hd0⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hThalf, hTL, hd1⟩)
  have hblock_card : L0.card + L1.card ≤ ∑ p ∈ GridBlock g i 0 0, 2 ^ (m - 1 - p.1.card - p.2.card) := by
    have hd01 := gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)
    have hd10 := gridPairs_disjoint_of_ne_D g i 1 0 1 (by decide)
    have hd_rows : Disjoint (GridPairs g i 0 0 ∪ GridPairs g i 0 1)
        (GridPairs g i 1 0 ∪ GridPairs g i 1 1) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
            ⟨gridPairs_disjoint_of_L_succ g i h2a 0 0 0, gridPairs_disjoint_of_L_succ g i h2a 0 0 1⟩,
         Finset.disjoint_union_right.mpr
            ⟨gridPairs_disjoint_of_L_succ g i h2a 0 1 0, gridPairs_disjoint_of_L_succ g i h2a 0 1 1⟩⟩
    unfold GridBlock
    rw [Finset.sum_union hd_rows, Finset.sum_union hd01, Finset.sum_union hd10]
    have h00 := card_gridClass_le_sum_subcubes g hg i h2a 0 0
    have h01 := card_gridClass_le_sum_subcubes g hg i h2a 0 1
    have h10 := card_gridClass_le_sum_subcubes g hg i h2a 1 0
    have h11 := card_gridClass_le_sum_subcubes g hg i h2a 1 1
    have hL0c : L0.card ≤ (GridClass g i h2a 0 0).card + (GridClass g i h2a 0 1).card :=
      le_trans (Finset.card_le_card hL0_sub) (Finset.card_union_le _ _)
    have hL1c : L1.card ≤ (GridClass g i h2a 1 0).card + (GridClass g i h2a 1 1).card :=
      le_trans (Finset.card_le_card hL1_sub) (Finset.card_union_le _ _)
    omega
  have hB00_half : 2 * (L0.card + L1.card) ≤ 2 ^ (m - 1) := by
    have hR : ((L0.card + L1.card : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) := by
      calc ((L0.card + L1.card : ℕ) : ℝ)
          ≤ (∑ p ∈ GridBlock g i 0 0, (2 ^ (m - 1 - p.1.card - p.2.card) : ℝ)) := by
              exact_mod_cast hblock_card
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) *
              ∑ p ∈ GridBlock g i 0 0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
              refine sum_subcubes_le_ratio_mul_bollobas ?_ ?_
              · intro p hp
                simp only [GridBlock, Finset.mem_union] at hp
                have hsub : p.1 ⊆ Finset.univ.erase i ∧ p.2 ⊆ Finset.univ.erase i ∧ Disjoint p.1 p.2 := by
                  rcases hp with (h | h) | (h | h) <;>
                    exact ⟨Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1,
                      Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2,
                      (Finset.mem_filter.mp h).2.1⟩
                have hu := Finset.card_le_card (Finset.union_subset hsub.1 hsub.2.1)
                rw [Finset.card_union_of_disjoint hsub.2.2, Finset.card_erase_of_mem (Finset.mem_univ i),
                  Finset.card_univ, Fintype.card_fin] at hu
                exact hu
              · intro p hp
                have hpos : 1 ≤ p.1.card + p.2.card := by
                  by_contra h0
                  have hA0 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
                  have hB0 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
                  simp only [GridBlock, Finset.mem_union] at hp
                  rcases hp with (h | h) | (h | h)
                  · have heq := (Finset.mem_filter.mp h).2.2.2
                    simp only [hA0, hB0, ssum, Finset.sum_empty, add_zero, zero_add] at heq; exact h2a heq
                  · have heq := (Finset.mem_filter.mp h).2.2.2
                    simp only [hA0, hB0, ssum, Finset.sum_empty, add_zero, zero_add] at heq; exact h2a heq
                  · have heq := (Finset.mem_filter.mp h).2.2.2
                    simp only [hA0, hB0, ssum, Finset.sum_empty, add_zero, zero_add] at heq; exact h3a heq
                  · have heq := (Finset.mem_filter.mp h).2.2.2
                    simp only [hA0, hB0, ssum, Finset.sum_empty, add_zero, zero_add] at heq; exact h3a heq
                have hchR : (2 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
                    (2 : ℝ) ^ (p.1.card + p.2.card) := by
                  exact_mod_cast choose_le_half_pow p.1.card p.2.card hpos
                linarith
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) * 1 :=
              mul_le_mul_of_nonneg_left (gridBlock_bollobas g hg i 0 0) (by positivity)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) := mul_one _
    have hR2 : ((2 * (L0.card + L1.card) : ℕ) : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
      push_cast at hR ⊢; linarith
    exact_mod_cast hR2
  let L3 := (HalfSubsets i).filter fun S => holeLen g i h2a S = 3
  have hpart : L0.card + L1.card + L3.card = 2 ^ (m - 1) := by
    have hd01 : Disjoint L0 L1 := Finset.disjoint_left.mpr fun S h0 h1 => by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hd013 : Disjoint (L0 ∪ L1) L3 := Finset.disjoint_left.mpr fun S h01 h3 => by
      have h3' := (Finset.mem_filter.mp h3).2
      rcases Finset.mem_union.mp h01 with h0 | h1
      · have := (Finset.mem_filter.mp h0).2; omega
      · have := (Finset.mem_filter.mp h1).2; omega
    have hunion : (L0 ∪ L1) ∪ L3 = HalfSubsets i := by
      ext S; simp only [L0, L1, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h
        have hle := hL_le3 S h; have hne := hL_ne2 S h
        rcases (by omega : holeLen g i h2a S = 0 ∨ holeLen g i h2a S = 1 ∨ holeLen g i h2a S = 3) with
          h0 | h1 | h3
        · exact Or.inl (Or.inl ⟨h, h0⟩)
        · exact Or.inl (Or.inr ⟨h, h1⟩)
        · exact Or.inr ⟨h, h3⟩
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd013, hunion,
      card_halfSubsets_eq5 i]
  have hsumL : L1.card + 3 * L3.card ≤ ∑ S ∈ HalfSubsets i, holeLen g i h2a S := by
    have hd13 : Disjoint L1 L3 := Finset.disjoint_left.mpr fun S h1 h3 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
    have hsub : L1 ∪ L3 ⊆ HalfSubsets i :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    calc L1.card + 3 * L3.card
        = (∑ _S ∈ L1, 1) + ∑ _S ∈ L3, 3 := by simp [mul_comm]
      _ = (∑ S ∈ L1, holeLen g i h2a S) + ∑ S ∈ L3, holeLen g i h2a S := by
            congr 1
            · exact Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2.symm
            · exact Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2.symm
      _ = ∑ S ∈ L1 ∪ L3, holeLen g i h2a S := (Finset.sum_union hd13).symm
      _ ≤ ∑ S ∈ HalfSubsets i, holeLen g i h2a S := Finset.sum_le_sum_of_subset hsub
  have hex := sum_holeLen_le_excess g hg i h2a
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ]; ring
  have hleG : 2 ^ m ≤ Fintype.card G := by
    have := Finset.card_le_univ (SigmaSet g)
    rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simpa using this
  omega

/-! ## Section 4: Five Complete Cases for `ord(a_i) ≥ 6` (`11/8 · 2^(n-1)`) -/

/-- **Case 4b (`(0, 1)` pair `3a_i = a_u`)**: yields `23 * 2^m ≤ 16 * |G|` (`1.4375 > 11/8`). -/
theorem case_three_smul_eq_diff_twentythree_sixteenths (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i u : Fin m) (hm : 2 ≤ m) (h2a : 2 • diff g i ≠ 0) (hui : u ≠ i)
    (h3u : 3 • diff g i = diff g u) :
    23 * 2 ^ m ≤ 16 * Fintype.card G := by
  have h01_mem : (∅, ({u} : Finset (Fin m))) ∈ GridPairs g i 1 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
      Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩))⟩,
      Finset.disjoint_empty_left _, by simp, by simp [ssum, h3u]⟩
  let U0 := (HalfSubsets i).filter fun S => u ∉ S
  let U1 := (HalfSubsets i).filter fun S => u ∈ S
  have hU0_L1 : ∀ S ∈ U0, holeLen g i h2a S = 1 := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have huS : u ∉ S := (Finset.mem_filter.mp hS).2
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have h3S : 3 • diff g i + ssum g S = ssum g (insert u S) := by
      unfold ssum; rw [Finset.sum_insert huS, h3u]
    have hle1 : holeLen g i h2a S ≤ 1 := holeLen_le_of_mem g i h2a S
      (by rw [show (1 + 2 : ℕ) = 3 by rfl, h3S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hne0 : holeLen g i h2a S ≠ 0 := by
      intro h0
      have hThalf := retSubset_mem_half g hg i h2a hShalf
      have hiT : i ∉ retSubset g i h2a S := (Finset.mem_filter.mp hThalf).2
      have heq := retSubset_eq g i h2a S
      rw [h0, zero_add] at heq
      have hadd : diff g i + ssum g (retSubset g i h2a S) = ssum g (insert u S) := by
        rw [← heq, ← add_assoc, show diff g i + 2 • diff g i = 3 • diff g i by
          rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul], h3S]
      have hins : ssum g (insert i (retSubset g i h2a S)) = ssum g (insert u S) := by
        unfold ssum; rw [Finset.sum_insert hiT]; exact hadd
      have hi_in : i ∈ insert u S := (ssum_injective g hg hins) ▸ Finset.mem_insert_self i _
      rcases Finset.mem_insert.mp hi_in with rfl | hi_in'
      · exact hui rfl
      · exact hiS hi_in'
    omega
  have hU1_cost : ∀ S ∈ U1, S ∈ GridClass g i h2a 0 2 ∨ 3 ≤ holeLen g i h2a S + defect g i h2a S := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have huS : u ∈ S := (Finset.mem_filter.mp hS).2
    set L := holeLen g i h2a S
    set D := defect g i h2a S
    by_cases hge3 : 3 ≤ L + D
    · exact Or.inr hge3
    · by_cases h02 : L = 0 ∧ D = 2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hShalf, h02.1, h02.2⟩)
      · exfalso
        have hAB_mem := pair_mem_gridPairs g hg i h2a hShalf
        have hne : L ≠ 1 ∨ (S \ retSubset g i h2a S, retSubset g i h2a S \ S) ≠ (∅, ({u} : Finset (Fin m))) := by
          by_cases hL1 : L = 1
          · right; intro hEq
            have huB : u ∈ retSubset g i h2a S \ S := by
              have h2 : retSubset g i h2a S \ S = {u} := congrArg Prod.snd hEq
              rw [h2]; exact Finset.mem_singleton_self u
            exact (Finset.mem_sdiff.mp huB).2 huS
          · exact Or.inl hL1
        have hcross := gridBlock_cross_nonempty g hg i hAB_mem h01_mem
          (by omega : (L : ℤ) - (1 : ℤ) ≥ -1) (by omega : (D : ℤ) - (0 : ℤ) ≤ 1) hne
        exact hcross (Finset.disjoint_empty_right _)
  have h02_le : 4 * (GridClass g i h2a 0 2).card ≤ 2 ^ (m - 1) := by
    have hR : ((GridClass g i h2a 0 2).card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) := by
      calc ((GridClass g i h2a 0 2).card : ℝ)
          ≤ (∑ p ∈ GridPairs g i 0 2, (2 ^ (m - 1 - p.1.card - p.2.card) : ℝ)) := by
              exact_mod_cast card_gridClass_le_sum_subcubes g hg i h2a 0 2
        _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) *
              ∑ p ∈ GridPairs g i 0 2, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
              refine sum_subcubes_le_ratio_mul_bollobas ?_ ?_
              · intro p hp
                have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                have hu := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
                rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hp).2.1,
                  Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hu
                exact hu
              · intro p hp
                have hdiff := (Finset.mem_filter.mp hp).2.2.1
                have hchR : (4 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
                    (2 : ℝ) ^ (p.1.card + p.2.card) := by
                  exact_mod_cast choose_abs_diff_two_le_quarter p.1.card p.2.card (Or.inl (by omega))
                linarith
        _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine bollobas_two_families (Finset.univ.erase i).card (Finset.univ.erase i) rfl
                (GridPairs g i 0 2)
                (fun p hp => by
                  have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
                  exact ⟨Finset.mem_powerset.mp hpr.1, Finset.mem_powerset.mp hpr.2, (Finset.mem_filter.mp hp).2.1⟩)
                (fun p hp q hq hne => by
                  have h := gridBlock_cross_nonempty g hg i hq hp (by omega) (by omega) (Or.inr hne.symm)
                  simpa [disjoint_comm] using h)
        _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) := mul_one _
    have hR4 : ((4 * (GridClass g i h2a 0 2).card : ℕ) : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hR4
  have hU0_card : U0.card = 2 ^ (m - 2) := by
    have h := card_halfSubsets_subcube_118 i ∅ {u} (Finset.empty_subset _)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩))
      (Finset.disjoint_empty_left _)
    have heq : U0 = (HalfSubsets i).filter fun S => ∅ ⊆ S ∧ Disjoint S {u} := by
      ext S; simp [U0]
    rw [heq, h, Finset.card_empty, Finset.card_singleton]; exact congrArg (2 ^ ·) (by omega)
  have hU1_card : U1.card = 2 ^ (m - 2) := by
    have h := card_halfSubsets_subcube_118 i {u} ∅
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩))
      (Finset.empty_subset _) (Finset.disjoint_empty_right _)
    have heq : U1 = (HalfSubsets i).filter fun S => {u} ⊆ S ∧ Disjoint S ∅ := by
      ext S; simp [U1]
    rw [heq, h, Finset.card_empty, Finset.card_singleton]; exact congrArg (2 ^ ·) (by omega)
  have hdisjU : Disjoint U0 U1 := Finset.disjoint_left.mpr fun S h0 h1 =>
    (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  have hunionU : U0 ∪ U1 = HalfSubsets i := by
    ext S; simp only [U0, U1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hu : u ∈ S; exact Or.inr ⟨h, hu⟩; exact Or.inl ⟨h, hu⟩
  have hsum_U0 : U0.card ≤ ∑ S ∈ U0, (holeLen g i h2a S + defect g i h2a S) := by
    calc U0.card = ∑ _S ∈ U0, 1 := by simp
      _ ≤ ∑ S ∈ U0, (holeLen g i h2a S + defect g i h2a S) :=
          Finset.sum_le_sum fun S hS => by rw [hU0_L1 S hS]; omega
  have hsum_U1 : 3 * U1.card - (GridClass g i h2a 0 2).card ≤
      ∑ S ∈ U1, (holeLen g i h2a S + defect g i h2a S) := by
    let C02 := U1.filter fun S => S ∈ GridClass g i h2a 0 2
    let C3 := U1.filter fun S => S ∉ GridClass g i h2a 0 2
    have hdC : Disjoint C02 C3 := Finset.disjoint_left.mpr fun S h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have huC : C02 ∪ C3 = U1 := by
      ext S; simp only [C02, C3, Finset.mem_union, Finset.mem_filter]; tauto
    have hC02_le : C02.card ≤ (GridClass g i h2a 0 2).card :=
      Finset.card_le_card fun S hS => (Finset.mem_filter.mp hS).2
    have hcard_eq : C02.card + C3.card = U1.card := by
      rw [← Finset.card_union_of_disjoint hdC, huC]
    have hsumC : 2 * C02.card + 3 * C3.card ≤ ∑ S ∈ U1, (holeLen g i h2a S + defect g i h2a S) := by
      rw [← huC, Finset.sum_union hdC]
      refine add_le_add ?_ ?_
      · calc 2 * C02.card = ∑ _S ∈ C02, 2 := by simp [mul_comm]
          _ ≤ ∑ S ∈ C02, (holeLen g i h2a S + defect g i h2a S) := Finset.sum_le_sum fun S hS => by
              have ⟨hL, hD⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).2).2
              omega
      · calc 3 * C3.card = ∑ _S ∈ C3, 3 := by simp [mul_comm]
          _ ≤ ∑ S ∈ C3, (holeLen g i h2a S + defect g i h2a S) := Finset.sum_le_sum fun S hS => by
              rcases hU1_cost S (Finset.mem_filter.mp hS).1 with h02 | h3
              · exact False.elim ((Finset.mem_filter.mp hS).2 h02)
              · exact h3
    omega
  have htot := sum_holeLen_add_defect_le g hg i h2a
  rw [← hunionU, Finset.sum_union hdisjU] at htot
  have hpow1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    calc 2 ^ (m - 1) = 2 ^ ((m - 2) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (m - 2) := by rw [pow_succ]; ring
  have hpow2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ]; ring
  have hleG : 2 ^ m ≤ Fintype.card G := by
    have := Finset.card_le_univ (SigmaSet g)
    rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simpa using this
  omega

/-- **Case 4c (`(1, 1)` pair in `(1, 1)`, i.e., `3a_i + a_u = a_v`)**:
`Q_10` has `L = 1` and `Q_00` has `L ≥ 3`, giving `3 * 2^m ≤ 2 * |G|` (`3/2`) directly! -/
theorem case_three_smul_one_one_three_halves (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i u v : Fin m) (hm : 3 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v)
    (h311 : 3 • diff g i + diff g u = diff g v) :
    3 * 2 ^ m ≤ 2 * Fintype.card G := by
  let Q10 := (HalfSubsets i).filter fun S => u ∈ S ∧ v ∉ S
  let Q00 := (HalfSubsets i).filter fun S => u ∉ S ∧ v ∉ S
  have hQ10_L : ∀ S ∈ Q10, holeLen g i h2a S = 1 := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have ⟨huS, hvS⟩ := (Finset.mem_filter.mp hS).2
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    let T0 := insert v (S.erase u)
    have h3S : 3 • diff g i + ssum g S = ssum g T0 := by
      have hSsp : ssum g S = diff g u + ssum g (S.erase u) := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ huS]
      have hTsp : ssum g T0 = diff g v + ssum g (S.erase u) := by
        unfold ssum; rw [Finset.sum_insert (fun h => hvS (Finset.mem_of_mem_erase h))]
      rw [hSsp, ← add_assoc, h311, hTsp]
    have hle1 : holeLen g i h2a S ≤ 1 := holeLen_le_of_mem g i h2a S
      (by rw [show (1 + 2 : ℕ) = 3 by rfl, h3S]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hne0 : holeLen g i h2a S ≠ 0 := by
      intro h0
      have hThalf := retSubset_mem_half g hg i h2a hShalf
      have hiT : i ∉ retSubset g i h2a S := (Finset.mem_filter.mp hThalf).2
      have heq := retSubset_eq g i h2a S
      rw [h0, zero_add] at heq
      have hadd : diff g i + ssum g (retSubset g i h2a S) = ssum g T0 := by
        rw [← heq, ← add_assoc, show diff g i + 2 • diff g i = 3 • diff g i by
          rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul], h3S]
      have hins : ssum g (insert i (retSubset g i h2a S)) = ssum g T0 := by
        unfold ssum; rw [Finset.sum_insert hiT]; exact hadd
      have hi_in : i ∈ T0 := (ssum_injective g hg hins) ▸ Finset.mem_insert_self i _
      rcases Finset.mem_insert.mp hi_in with rfl | hi_er
      · exact hvi rfl
      · exact hiS (Finset.mem_of_mem_erase hi_er)
    omega
  have hQ00_L : ∀ S ∈ Q00, 3 ≤ holeLen g i h2a S := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have ⟨huS, hvS⟩ := (Finset.mem_filter.mp hS).2
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    by_contra hlt
    set L := holeLen g i h2a S
    have hLle2 : L ≤ 2 := by omega
    let T := retSubset g i h2a S
    have hThalf := retSubset_mem_half g hg i h2a hShalf
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hTle := retSubset_card_le g hg i h2a hShalf
    let d : Fin m → ℤ := fun j =>
      (if j = i then (1 : ℤ) - (L : ℤ) else 0) +
      (if j ∈ T then 1 else 0) + (if j = u then 1 else 0) -
      (if j ∈ S then 1 else 0) - (if j = v then 1 else 0)
    have hd_ge : ∀ j, -1 ≤ d j := by
      intro j
      by_cases hji : j = i
      · subst hji; simp only [d, ↓reduceIte, hiT, hiS, hui.symm, hvi.symm]; omega
      · simp only [d, hji, ↓reduceIte]
        by_cases hjv : j = v
        · subst hjv; simp only [hvS, ↓reduceIte]; split_ifs <;> omega
        · simp only [hjv, ↓reduceIte]; split_ifs <;> omega
    have hd_sum_le : ∑ j : Fin m, d j ≤ 1 := by
      have hcalc : ∑ j : Fin m, d j = ((1 : ℤ) - (L : ℤ)) + (T.card : ℤ) + 1 - (S.card : ℤ) - 1 := by
        simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hTle' : (T.card : ℤ) ≤ (S.card : ℤ) + (L : ℤ) := by exact_mod_cast hTle
      omega
    have hd_val : ∑ j : Fin m, d j • diff g j = 0 := by
      have hcalc : ∑ j : Fin m, d j • diff g j =
          ((1 : ℤ) - (L : ℤ)) • diff g i + ssum g T + diff g u - ssum g S - diff g v := by
        simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      rw [hcalc, ← retSubset_eq g i h2a S, ← h311]
      have hL_cast : (L + 2) • diff g i = ((L : ℤ) + 2) • diff g i := by
        rw [← natCast_zsmul]; push_cast; rfl
      have h3_cast : 3 • diff g i = (3 : ℤ) • diff g i := (natCast_zsmul (diff g i) 3).symm
      rw [hL_cast, h3_cast, sub_zsmul, one_zsmul, add_zsmul,
        show (3 : ℤ) • diff g i = diff g i + (2 : ℤ) • diff g i by
          rw [show (3 : ℤ) = 1 + 2 by rfl, add_zsmul, one_zsmul]]
      abel
    have hd0 := no_valid_relation g hg d hd_ge hd_sum_le hd_val
    by_cases hL1 : L = 1
    · have hdu := hd0 u
      simp only [d, hui, huS, huv, ↓reduceIte] at hdu
      split_ifs at hdu <;> omega
    · have hdi := hd0 i
      simp only [d, hiT, hiS, hui.symm, hvi.symm, ↓reduceIte] at hdi
      omega
  have hdisjQ : Disjoint Q10 Q00 := Finset.disjoint_left.mpr fun S h1 h0 =>
    (Finset.mem_filter.mp h0).2.1 (Finset.mem_filter.mp h1).2.1
  have hQ10_card : Q10.card = 2 ^ (m - 3) := by
    have h := card_halfSubsets_subcube_118 i {u} {v}
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hui, Finset.mem_univ u⟩))
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩))
      (Finset.disjoint_singleton.mpr huv)
    have heq : Q10 = (HalfSubsets i).filter fun S => {u} ⊆ S ∧ Disjoint S {v} := by
      ext S; simp [Q10]
    rw [heq, h, Finset.card_singleton, Finset.card_singleton]; exact congrArg (2 ^ ·) (by omega)
  have hQ00_card : Q00.card = 2 ^ (m - 3) := by
    have h := card_halfSubsets_subcube_118 i ∅ {u, v} (Finset.empty_subset _)
      (by intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
          · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩)
      (Finset.disjoint_empty_left _)
    have heq : Q00 = (HalfSubsets i).filter fun S => ∅ ⊆ S ∧ Disjoint S {u, v} := by
      ext S; simp [Q00]
    rw [heq, h, Finset.card_empty, Finset.card_pair huv]; exact congrArg (2 ^ ·) (by omega)
  have hsum : Q10.card + 3 * Q00.card ≤ ∑ S ∈ HalfSubsets i, holeLen g i h2a S := by
    calc Q10.card + 3 * Q00.card
        = (∑ _S ∈ Q10, 1) + ∑ _S ∈ Q00, 3 := by simp [mul_comm]
      _ ≤ (∑ S ∈ Q10, holeLen g i h2a S) + ∑ S ∈ Q00, holeLen g i h2a S :=
          add_le_add (Finset.sum_le_sum fun S hS => by rw [hQ10_L S hS])
            (Finset.sum_le_sum hQ00_L)
      _ = ∑ S ∈ Q10 ∪ Q00, holeLen g i h2a S := (Finset.sum_union hdisjQ).symm
      _ ≤ ∑ S ∈ HalfSubsets i, holeLen g i h2a S :=
          Finset.sum_le_sum_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hex := sum_holeLen_le_excess g hg i h2a
  have hpow : 2 ^ m = 8 * 2 ^ (m - 3) := by
    calc 2 ^ m = 2 ^ ((m - 3) + 3) := congrArg (2 ^ ·) (by omega)
      _ = 8 * 2 ^ (m - 3) := by rw [pow_add]; ring
  have hleG : 2 ^ m ≤ Fintype.card G := by
    have := Finset.card_le_univ (SigmaSet g)
    rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at this
    simpa using this
  omega

/-- **Case 4d (`(1, 1)` pair in `(0, 0)`, i.e., `2a_i + a_u = a_v`)**:
With `ord(a_i) ≥ 6` and `NoTwoTorsionDiff`, `Q_00 (L ≥ 2)`, `Q_11 (Δ ≥ 2)`, and reduced
quadrant Bollobás on `Q_00, Q_11, Q_01` yield `11 * 2^m ≤ 8 * |G|` (`11/8`) with zero
direction switching! -/
theorem case_two_smul_one_one_eleven_eighths (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i u v : Fin m) (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h2a : 2 • diff g i ≠ 0) (h4a : 4 • diff g i ≠ 0) (h5a : 5 • diff g i ≠ 0)
    (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v)
    (h11 : 2 • diff g i + diff g u = diff g v) :
    11 * 2 ^ m ≤ 8 * Fintype.card G := by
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
  -- Helper: Bollobás half-bound on `U3` (`|U3| = m - 3`)!
  have hbol_U3_half : ∀ (Q : Finset (Finset (Fin m))) (P : Finset (Finset (Fin m) × Finset (Fin m)))
      (red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m)),
      Set.InjOn red P →
      (∀ p ∈ P, (red p).1 ⊆ U3 ∧ (red p).2 ⊆ U3 ∧ Disjoint (red p).1 (red p).2) →
      (∀ p ∈ P, 1 ≤ (red p).1.card + (red p).2.card) →
      (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ¬ Disjoint (red p₁).1 (red p₂).2) →
      Q.card ≤ ∑ p ∈ P, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) →
      2 * Q.card ≤ 2 ^ (m - 3) := by
    intro Q P red hinj hsubU hne0 hcross hcov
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
          exact hcross p₁ hp₁ p₂ hp₂ (fun h => hne (by rw [h])))
    have hR : (Q.card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) := by
      calc (Q.card : ℝ)
          ≤ ∑ p ∈ P, (2 ^ (m - 3 - (red p).1.card - (red p).2.card) : ℝ) := by exact_mod_cast hcov
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) *
              ∑ p ∈ P, (1 : ℝ) / (Nat.choose ((red p).1.card + (red p).2.card) (red p).1.card : ℝ) := by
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
        _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) * 1 := mul_le_mul_of_nonneg_left hbol (by positivity)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 3) := mul_one _
    have hR2 : ((2 * Q.card : ℕ) : ℝ) ≤ ((2 ^ (m - 3) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hR2
  -- 3. `2 * |(Q00 ∩ (2, 0))| ≤ 2^(m - 3)`!
  have hQ00_20_le : 2 * (Q00 ∩ GridClass g i h2a 2 0).card ≤ 2 ^ (m - 3) := by
    let P := (GridPairs g i 2 0).filter fun p => u ∉ p.1 ∧ v ∉ p.1
    let red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) :=
      fun p => (p.1, (p.2.erase u).erase v)
    refine hbol_U3_half (Q00 ∩ GridClass g i h2a 2 0) P red ?_ ?_ ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only [red] at heq
      have hA : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
      have heq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2.2
      have heq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2.2
      exact Prod.ext hA (ssum_injective g hg (heq1.symm.trans (hA ▸ heq2)))
    · intro p hp
      have hpG := (Finset.mem_filter.mp hp).1
      have ⟨hup1, hvp1⟩ := (Finset.mem_filter.mp hp).2
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpG).1
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => hvp1 (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hup1 (h ▸ hx), Finset.mem_powerset.mp hmem.1 hx⟩⟩,
        fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
            Finset.mem_powerset.mp hmem.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))⟩⟩,
        Finset.disjoint_of_subset_right
          (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          (Finset.mem_filter.mp hpG).2.1⟩
    · intro p hp
      by_contra h0
      dsimp only [red] at h0
      have hA0 : p.1 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hBsub : p.2 ⊆ {u, v} := by
        intro x hx; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hx' : x ∈ (p.2.erase u).erase v := Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
        exact Finset.notMem_empty x (Finset.card_eq_zero.mp (by omega : ((p.2.erase u).erase v).card = 0) ▸ hx')
      have hBcard : p.2.card = 2 := by
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
        have hAc : p.1.card = 0 := by rw [hA0]; rfl
        omega
      have hBeq : p.2 = {u, v} := Finset.eq_of_subset_of_card_le hBsub (by rw [Finset.card_pair huv]; omega)
      have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2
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
    · intro p₁ hp₁ p₂ hp₂ hne
      have hcr := gridBlock_cross_nonempty g hg i (Finset.mem_filter.mp hp₂).1
        (Finset.mem_filter.mp hp₁).1 (by omega) (by omega) (Or.inr hne.symm)
      obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hcr
      have hxu : x ≠ u := fun h => (Finset.mem_filter.mp hp₁).2.1 (h ▸ hx1)
      have hxv : x ≠ v := fun h => (Finset.mem_filter.mp hp₁).2.2 (h ▸ hx1)
      exact Finset.not_disjoint_iff.mpr ⟨x, hx1, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx2⟩⟩⟩
    · have hsub : Q00 ∩ GridClass g i h2a 2 0 ⊆
          P.biUnion fun p => Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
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
      calc (Q00 ∩ GridClass g i h2a 2 0).card
          ≤ (P.biUnion fun p => Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P, (Q00.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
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
  -- 4. `2 * |(Q11 ∩ (0, 2))| ≤ 2^(m - 3)`!
  have hQ11_02_le : 2 * (Q11 ∩ GridClass g i h2a 0 2).card ≤ 2 ^ (m - 3) := by
    let P := (GridPairs g i 0 2).filter fun p => u ∉ p.2 ∧ v ∉ p.2
    let red : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) :=
      fun p => ((p.1.erase u).erase v, p.2)
    refine hbol_U3_half (Q11 ∩ GridClass g i h2a 0 2) P red ?_ ?_ ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only [red] at heq
      have hB : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
      have heq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.2.2
      have heq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.2.2
      exact Prod.ext (ssum_injective g hg (add_left_cancel (heq1.trans (hB ▸ heq2.symm)))) hB
    · intro p hp
      have hpG := (Finset.mem_filter.mp hp).1
      have ⟨hup2, hvp2⟩ := (Finset.mem_filter.mp hp).2
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hpG).1
      refine ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1,
            Finset.mem_powerset.mp hmem.1 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))⟩⟩,
        fun x hx => Finset.mem_erase.mpr ⟨fun h => hvp2 (h ▸ hx),
          Finset.mem_erase.mpr ⟨fun h => hup2 (h ▸ hx), Finset.mem_powerset.mp hmem.2 hx⟩⟩,
        Finset.disjoint_of_subset_left
          (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
          (Finset.mem_filter.mp hpG).2.1⟩
    · intro p hp
      by_contra h0
      dsimp only [red] at h0
      have hB0 : p.2 = ∅ := Finset.card_eq_zero.mp (by omega)
      have hAsub : p.1 ⊆ {u, v} := by
        intro x hx; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hx' : x ∈ (p.1.erase u).erase v := Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, hx⟩⟩
        exact Finset.notMem_empty x (Finset.card_eq_zero.mp (by omega : ((p.1.erase u).erase v).card = 0) ▸ hx')
      have hAcard : p.1.card = 2 := by
        have hc := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.1
        have hBc : p.2.card = 0 := by rw [hB0]; rfl
        omega
      have hAeq : p.1 = {u, v} := Finset.eq_of_subset_of_card_le hAsub (by rw [Finset.card_pair huv]; omega)
      have heq := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2.2
      rw [hAeq, hB0, ssum, ssum, Finset.sum_empty, Finset.sum_pair huv, zero_add] at heq
      have h2v : 2 • (g v.succ - g 0) = 0 := by
        have h1 : 2 • diff g i + diff g u + diff g v = 0 := by rw [add_assoc]; exact heq
        rw [h11, ← two_nsmul] at h1; exact h1
      exact hno2 v.succ 0 (Fin.succ_ne_zero v) h2v
    · intro p₁ hp₁ p₂ hp₂ hne
      have hcr := gridBlock_cross_nonempty g hg i (Finset.mem_filter.mp hp₂).1
        (Finset.mem_filter.mp hp₁).1 (by omega) (by omega) (Or.inr hne.symm)
      obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hcr
      have hxu : x ≠ u := fun h => (Finset.mem_filter.mp hp₂).2.1 (h ▸ hx2)
      have hxv : x ≠ v := fun h => (Finset.mem_filter.mp hp₂).2.2 (h ▸ hx2)
      exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx1⟩⟩, hx2⟩
    · have hsub : Q11 ∩ GridClass g i h2a 0 2 ⊆
          P.biUnion fun p => Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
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
      calc (Q11 ∩ GridClass g i h2a 0 2).card
          ≤ (P.biUnion fun p => Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_le_card hsub
        _ ≤ ∑ p ∈ P, (Q11.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ p ∈ P, 2 ^ (m - 3 - (red p).1.card - (red p).2.card) := by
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
  -- 5. `2 * |Q01 ∩ B(0, 0)| ≤ 2^(m - 3)`!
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
    refine hbol_U3_half Q01_B00 P red ?_ ?_ ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.1.erase v = p₂.1.erase v := congrArg Prod.fst heq
      have h2 : p₁.2.erase u = p₂.2.erase u := congrArg Prod.snd heq
      exact Prod.ext
        (by rw [← Finset.insert_erase (Finset.mem_filter.mp hp₁).2.1,
          ← Finset.insert_erase (Finset.mem_filter.mp hp₂).2.1, h1])
        (by rw [← Finset.insert_erase (Finset.mem_filter.mp hp₁).2.2,
          ← Finset.insert_erase (Finset.mem_filter.mp hp₂).2.2, h2])
    · intro p hp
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
    · intro p hp
      by_contra h0
      dsimp only [red] at h0
      have hv1 := (Finset.mem_filter.mp hp).2.1
      have hu1 := (Finset.mem_filter.mp hp).2.2
      have hAeq : p.1 = {v} := by
        rw [← Finset.insert_erase hv1, Finset.card_eq_zero.mp (by omega : (p.1.erase v).card = 0)]; rfl
      have hBeq : p.2 = {u} := by
        rw [← Finset.insert_erase hu1, Finset.card_eq_zero.mp (by omega : (p.2.erase u).card = 0)]; rfl
      have hB := (Finset.mem_filter.mp hp).1
      simp only [GridBlock, Finset.mem_union] at hB
      rcases hB with (h | h) | (h | h)
      · have heq := (Finset.mem_filter.mp h).2.2.2
        rw [hAeq, hBeq, ssum, ssum, Finset.sum_singleton, Finset.sum_singleton, zero_add] at heq
        apply h4a
        have h4 : 4 • diff g i = 2 • diff g i + 2 • diff g i := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]
        rw [h4]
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
        have h5 : 5 • diff g i = 2 • diff g i + 3 • diff g i := by
          rw [show (5 : ℕ) = 2 + 3 by rfl, add_nsmul]
        rw [h5]
        exact add_right_cancel (show (2 • diff g i + 3 • diff g i) + (diff g u + diff g v) =
          0 + (diff g u + diff g v) by
          calc (2 • diff g i + 3 • diff g i) + (diff g u + diff g v)
              = (2 • diff g i + diff g u) + (3 • diff g i + diff g v) := by abel
            _ = diff g v + diff g u := by rw [h11, heq3]
            _ = 0 + (diff g u + diff g v) := by abel)
    · intro p₁ hp₁ p₂ hp₂ hne
      obtain ⟨L₁, D₁, hL₁, hD₁, hgp1⟩ := hmem_LD (Finset.mem_filter.mp hp₁).1
      obtain ⟨L₂, D₂, hL₂, hD₂, hgp2⟩ := hmem_LD (Finset.mem_filter.mp hp₂).1
      have hcr := gridBlock_cross_nonempty g hg i hgp2 hgp1
        (by rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl <;> omega)
        (by rcases hD₁ with rfl | rfl <;> rcases hD₂ with rfl | rfl <;> omega)
        (Or.inr hne.symm)
      obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hcr
      have hxv : x ≠ v := fun h =>
        Finset.disjoint_left.mp (Finset.mem_filter.mp hgp2).2.1 (Finset.mem_filter.mp hp₂).2.1 (h ▸ hx2)
      have hxu : x ≠ u := fun h =>
        Finset.disjoint_right.mp (Finset.mem_filter.mp hgp1).2.1 (Finset.mem_filter.mp hp₁).2.2 (h ▸ hx1)
      exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_erase.mpr ⟨hxv, hx1⟩, Finset.mem_erase.mpr ⟨hxu, hx2⟩⟩
    · have hsub : Q01_B00 ⊆ P.biUnion fun p => Q01.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2 := by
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
          ≤ (P.biUnion fun p => Q01.filter fun S => p.1 ⊆ S ∧ Disjoint S p.2).card := Finset.card_le_card hsub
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
  -- 6. Sum `L + Δ` over `Q00 ⊔ Q11 ⊔ Q01 ⊆ HalfSubsets i`: `5 + 5 + 2 = 12`!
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
  have hsum_Q00 : 3 * Q00.card - (Q00 ∩ GridClass g i h2a 2 0).card ≤
      ∑ S ∈ Q00, (holeLen g i h2a S + defect g i h2a S) := by
    let A := Q00 ∩ GridClass g i h2a 2 0
    let B := Q00 \ GridClass g i h2a 2 0
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun S h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu : A ∪ B = Q00 := by rw [Finset.union_comm]; exact Finset.sdiff_union_inter _ _
    have hc : A.card + B.card = Q00.card := by rw [← Finset.card_union_of_disjoint hd, hu]
    have hs : 2 * A.card + 3 * B.card ≤ ∑ S ∈ Q00, (holeLen g i h2a S + defect g i h2a S) := by
      rw [← hu, Finset.sum_union hd]
      refine add_le_add ?_ ?_
      · calc 2 * A.card = ∑ _S ∈ A, 2 := by simp [mul_comm]
          _ ≤ ∑ S ∈ A, (holeLen g i h2a S + defect g i h2a S) :=
              Finset.sum_le_sum fun S hS => by have := hQ00_L2 S (Finset.mem_inter.mp hS).1; omega
      · calc 3 * B.card = ∑ _S ∈ B, 3 := by simp [mul_comm]
          _ ≤ ∑ S ∈ B, (holeLen g i h2a S + defect g i h2a S) :=
              Finset.sum_le_sum fun S hS => by
                have hSQ := (Finset.mem_sdiff.mp hS).1
                have hnot := (Finset.mem_sdiff.mp hS).2
                have hL := hQ00_L2 S hSQ
                by_contra hlt
                exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSQ).1, by omega, by omega⟩)
    dsimp only [A] at hc hs
    omega
  have hsum_Q11 : 3 * Q11.card - (Q11 ∩ GridClass g i h2a 0 2).card ≤
      ∑ S ∈ Q11, (holeLen g i h2a S + defect g i h2a S) := by
    let A := Q11 ∩ GridClass g i h2a 0 2
    let B := Q11 \ GridClass g i h2a 0 2
    have hd : Disjoint A B := Finset.disjoint_left.mpr fun S h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu : A ∪ B = Q11 := by rw [Finset.union_comm]; exact Finset.sdiff_union_inter _ _
    have hc : A.card + B.card = Q11.card := by rw [← Finset.card_union_of_disjoint hd, hu]
    have hs : 2 * A.card + 3 * B.card ≤ ∑ S ∈ Q11, (holeLen g i h2a S + defect g i h2a S) := by
      rw [← hu, Finset.sum_union hd]
      refine add_le_add ?_ ?_
      · calc 2 * A.card = ∑ _S ∈ A, 2 := by simp [mul_comm]
          _ ≤ ∑ S ∈ A, (holeLen g i h2a S + defect g i h2a S) :=
              Finset.sum_le_sum fun S hS => by have := hQ11_D2 S (Finset.mem_inter.mp hS).1; omega
      · calc 3 * B.card = ∑ _S ∈ B, 3 := by simp [mul_comm]
          _ ≤ ∑ S ∈ B, (holeLen g i h2a S + defect g i h2a S) :=
              Finset.sum_le_sum fun S hS => by
                have hSQ := (Finset.mem_sdiff.mp hS).1
                have hnot := (Finset.mem_sdiff.mp hS).2
                have hD := hQ11_D2 S hSQ
                by_contra hlt
                exact hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hSQ).1, by omega, by omega⟩)
    dsimp only [A] at hc hs
    omega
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

/-- **Case 4e (No small pairs in `B(0, 0)`, i.e. `|A| + |B| ≥ 3` for all `p ∈ GridBlock g i 0 0`)**:
Exact 5-block integer dual certificate (`192 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0)`)
yields `11 * 2^m ≤ 8 * |G|` (`11/8`) with zero `Fin 6` casework! -/
theorem case_no_small_b00_eleven_eighths (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 1 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ GridBlock g i 0 0, 3 ≤ p.1.card + p.2.card) :
    11 * 2 ^ m ≤ 8 * Fintype.card G := by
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
  have hc00 : ((GridClass g i h2a 0 0).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 0 :=
    hcell_le 0 0 (3 / 8) fun p hp => by
      have h3 := hge3 p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
          3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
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
      intro S _
      dsimp only [pen]
      set L := holeLen g i h2a S
      set D := defect g i h2a S
      by_cases h4 : 4 ≤ L + D
      · omega
      · have hL3 : L ≤ 3 := by omega
        have hD3 : D ≤ 3 := by omega
        interval_cases L <;> interval_cases D <;> simp <;> omega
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
      128 * (c 0 3 : ℝ) + 128 * (c 3 0 : ℝ)) ≤ 320 * (2 : ℝ) ^ (m - 1) := by
    have hlin : 192 * (wCell 0 0 + wCell 0 1 + wCell 1 0 + wCell 1 1) +
        43 * (wCell 0 1 + wCell 0 2 + wCell 1 1 + wCell 1 2) +
        21 * (wCell 0 2 + wCell 0 3 + wCell 1 2 + wCell 1 3) +
        43 * (wCell 1 0 + wCell 1 1 + wCell 2 0 + wCell 2 1) +
        21 * (wCell 2 0 + wCell 2 1 + wCell 3 0 + wCell 3 1) ≤ 320 := by linarith
    have hw13 := hw_nn 1 3; have hw31 := hw_nn 3 1
    have hw01 := hw_nn 0 1; have hw10 := hw_nn 1 0; have hw11 := hw_nn 1 1
    have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
    have hcomb : 192 * wCell 0 0 + 144 * wCell 0 1 + 144 * wCell 1 0 + 96 * wCell 1 1 +
        64 * wCell 0 2 + 64 * wCell 2 0 + 64 * wCell 1 2 + 64 * wCell 2 1 +
        21 * wCell 0 3 + 21 * wCell 3 0 ≤ 320 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcomb hpow_pos
    dsimp only [c]
    linarith
  have htot := sum_holeLen_add_defect_le g hg i h2a
  have hhc := card_halfSubsets_eq5 i
  have hpoint_R : (512 : ℝ) * (2 : ℝ) ^ (m - 1) ≤
      256 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) + 320 * (2 : ℝ) ^ (m - 1) := by
    have h1 : (512 : ℝ) * ((HalfSubsets i).card : ℝ) ≤
        128 * ((∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) : ℕ) : ℝ) +
        (512 * (c 0 0 : ℝ) + 384 * (c 0 1 : ℝ) + 384 * (c 1 0 : ℝ) + 256 * (c 1 1 : ℝ) +
         256 * (c 0 2 : ℝ) + 256 * (c 2 0 : ℝ) + 128 * (c 1 2 : ℝ) + 128 * (c 2 1 : ℝ) +
         128 * (c 0 3 : ℝ) + 128 * (c 3 0 : ℝ)) := by exact_mod_cast hpoint_sum
    have h2 : ((∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) : ℕ) : ℝ) ≤
        2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by exact_mod_cast htot
    rw [hhc] at h1; push_cast at h1 h2
    linarith
  have hex_nat : 3 * 2 ^ (m - 1) ≤ 4 * (Fintype.card G - 2 ^ m) := by
    have hR : ((3 * 2 ^ (m - 1) : ℕ) : ℝ) ≤ ((4 * (Fintype.card G - 2 ^ m) : ℕ) : ℝ) := by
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

/-! ## Section 5: Headline `(11/8) · 2^(n-1)` Theorems -/

/-- **No-2-Torsion-Difference `(11/8) · 2^(n-1)` Bound**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G` with
no order-2 differences (`∀ r ≠ s, 2 • (g r - g s) ≠ 0`), `11 * 2^(n - 1) ≤ 8 * |G|`. -/
theorem no_two_torsion_diff_eleven_eighths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin n, r ≠ s → 2 • (g r - g s) ≠ 0) :
    11 * 2 ^ (n - 1) ≤ 8 * Fintype.card G := by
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
      exact case_two_smul_one_one_eleven_eighths g hg i u v hm4 hno2 h2a h4a h5a hui hvi huv heq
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
    exact case_no_small_b00_eleven_eighths g hg i (by omega) h2a
      (fun p hp => by have := hsmall p hp; omega)

/-- **HEADLINE THEOREM (Universal Constant-Factor `(11/8) · 2^(n-1)` Bound for All Non-Elementary-2
Finite Abelian Groups)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
or `11 * 2^(n - 1) ≤ 8 * |G|` (i.e. `|G| ≥ (11 / 8) · 2^(n - 1) = 1.375 · 2^(n - 1)`). -/
theorem non_elem2_abelian_eleven_eighths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      11 * 2 ^ (n - 1) ≤ 8 * Fintype.card G := by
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
      calc 11 * 2 ^ m ≤ 8 * (2 * 2 ^ m) := by omega
        _ ≤ 8 * (Fintype.card (G ⧸ V) * 2 ^ m) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ hq_ge2)
        _ = 8 * Fintype.card G := by rw [hLag]
    · have ht2 : 2 ≤ t := by omega
      have hq := no_two_torsion_diff_eleven_eighths_gap t ht2 h hh_val hh_no2
      have hpow : 2 ^ m = 2 ^ (t - 1) * 2 ^ (m + 1 - t) := by
        rw [← pow_add]; congr 1; omega
      calc 11 * 2 ^ m = (11 * 2 ^ (t - 1)) * 2 ^ (m + 1 - t) := by rw [hpow]; ring
        _ ≤ (8 * Fintype.card (G ⧸ V)) * 2 ^ (m + 1 - t) := Nat.mul_le_mul_right _ hq
        _ = 8 * (Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t)) := by ring
        _ = 8 * Fintype.card G := by rw [hLag]

/-- **HEADLINE THEOREM (Cyclic Group Constant-Factor `(11/8) · 2^(n-1)` Bound — Verbatim `IsValidMod`)**:
For every `n ≥ 3`, `N > 0`, and `A : Finset (ZMod N)` with `#A = n` and `IsValidMod A`,
`11 * 2^(n - 1) ≤ 8 * N` (equivalently `N ≥ (11 / 8) · 2^(n - 1) = 1.375 · 2^(n - 1)`). -/
theorem cyclic_min_modulus_eleven_eighths_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    11 * 2 ^ (n - 1) ≤ 8 * N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_eleven_eighths_gap n (by omega) g hg with ⟨hcardEq, hexp2⟩ | hbound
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

/-- Real-valued corollary of `cyclic_min_modulus_eleven_eighths_gap`:
`(11 / 8 : ℝ) * 2^(n - 1) ≤ N` for all `n ≥ 3`. -/
theorem cyclic_min_modulus_eleven_eighths_real (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (11 / 8 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (N : ℝ) := by
  have h := cyclic_min_modulus_eleven_eighths_gap n N hn hN A hcard hval
  have hR : (11 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (8 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- **Odd-Order Finite Abelian Group Constant-Factor `(11/8) · 2^(n-1)` Bound**:
For every odd-order finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple
`g : Fin n → G`, `11 * 2^(n - 1) ≤ 8 * |G|`. -/
theorem odd_order_abelian_eleven_eighths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    11 * 2 ^ (n - 1) ≤ 8 * Fintype.card G := by
  rcases non_elem2_abelian_eleven_eighths_gap n hn g hg with ⟨hcardEq, _⟩ | hbound
  · exfalso
    have hpow : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
    rw [← hcardEq] at hpow
    rcases hodd with ⟨k, hk⟩
    rcases hpow with ⟨t, ht⟩
    omega
  · exact hbound

end ElevenEighthsBound

end MinModulusGap
