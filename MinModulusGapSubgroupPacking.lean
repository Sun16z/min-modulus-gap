import MinModulusGapElevenEighths
import MinModulusGapN5

/-!
# Local Subgroup Packing, Arbitrary-Difference Small-Order Ceilings, and Minimal Counterexample Structure

This module formalizes universal (arbitrary-`n`) structural theorems for the unique multiset-sum
problem in finite abelian groups, integrating and strengthening the local subgroup packing and
re-anchoring framework:

1. **Arbitrary-Difference Re-anchoring & Small-Order Ceilings** (`reanchor_difference`,
   `order_three_diff_three_halves_gap`, `order_four_diff_three_halves_gap`,
   `order_five_diff_fifteen_eighths_gap`):
   - Any valid `n`-tuple (`n ≥ 2`) having *any* pair `r, s : Fin n` with `addOrderOf (g r - g s) = 3`
     or `4` satisfies the sharp general-abelian ceiling `3 * 2^(n - 1) ≤ 2 * |G|` (`3/2`).
   - Any valid `n`-tuple (`n ≥ 2`) having *any* pair `r, s : Fin n` with `addOrderOf (g r - g s) = 5`
     satisfies `15 * 2^(n - 1) ≤ 8 * |G|` (`15/8 = 1.875 > 3/2`) unconditionally (strictly stronger
     than `25/16` and `325/192`, with no `NoTwoTorsionDiff` assumption).

2. **Local Subgroup Packing Theorem** (`local_subgroup_packing_of_lt_two_pow`):
   - For any valid `(m + 1)`-tuple `g : Fin (m + 1) → G` and any subset `I ⊆ Fin m`, let
     `H_I := AddSubgroup.closure (I.image (diff g))`. If `|H_I| < 2^(|I| + 1)`, then
     `|H_I| * 2^(m - |I|) ≤ |G|`.

3. **Minimal Counterexample Structural Restrictions** (`validTuple_subtuple`,
   `minimal_counterexample_subgroup_ge_two_pow`, `minimal_counterexample_gen_by_m_sub_one`,
   `minimal_counterexample_index_le_two`, `minimal_counterexample_no_large_fiber`):
   - For any minimal counterexample `g : Fin (m + 1) → G` to the sharp `3/2` non-elementary-2 bound
     (with `NoTwoTorsionDiff g` and `2 * |G| < 3 * 2^m`), every nonempty proper subset `I ⊂ Fin m`
     generates a subgroup of order `|H_I| ≥ 2^(|I| + 1)`.
   - Consequently: every `m - 1` differences generate `G` (`m ≥ 2`), every `m - 2` differences
     generate a subgroup of index `≤ 2` (`m ≥ 3`), and no surjective homomorphism `φ : G →+ Q`
     with `|Q| ≥ 3` can map `m - 1` (`= n - 2`) entries of `g` into a single fiber.

All proofs are 100% Lean 4 kernel-verified (`[propext, Classical.choice, Quot.sound]`, zero `sorry`,
zero `native_decide`).
-/

namespace MinModulusGap

open scoped BigOperators

section ReanchorAndSmallOrder

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- Re-anchoring a valid `(m + 1)`-tuple at any pair of distinct entries `r ≠ s` yields a
permuted valid tuple `g ∘ σ` whose `i`-th difference equals `g r - g s`. -/
lemma reanchor_difference (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (r s : Fin (m + 1)) (hrs : r ≠ s) :
    ∃ (σ : Equiv.Perm (Fin (m + 1))) (i : Fin m),
      ValidTuple (g ∘ σ) ∧ diff (g ∘ σ) i = g r - g s := by
  classical
  let σ := Equiv.swap (0 : Fin (m + 1)) s
  have hσ0 : σ 0 = s := Equiv.swap_apply_left _ _
  have hr0 : σ.symm r ≠ 0 := by
    intro h
    have he := congrArg σ h
    simp only [Equiv.apply_symm_apply, hσ0] at he
    exact hrs he
  obtain ⟨i, hi⟩ : ∃ i : Fin m, i.succ = σ.symm r := ⟨(σ.symm r).pred hr0, Fin.succ_pred _ hr0⟩
  refine ⟨σ, i, N5.validTuple_comp_perm hg σ, ?_⟩
  simp only [diff, Function.comp_apply, hi, Equiv.apply_symm_apply, hσ0]

/-- **Arbitrary Order-3 Difference Sharp Ceiling (`3/2`)**: if any pair of entries `g r, g s`
has difference of additive order `3`, then `3 * 2^(n - 1) ≤ 2 * |G|`. -/
theorem order_three_diff_three_halves_gap {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (r s : Fin n) (hord : addOrderOf (g r - g s) = 3) :
    3 * 2 ^ (n - 1) ≤ 2 * Fintype.card G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrs : r ≠ s := by intro h; subst s; simp at hord
  obtain ⟨σ, i, hval, hdiff⟩ := reanchor_difference g hg r s hrs
  have h3 : 3 • diff (g ∘ σ) i = 0 := by
    rw [hdiff, ← hord]; exact addOrderOf_nsmul_eq_zero (x := g r - g s)
  have h2 : 2 • diff (g ∘ σ) i ≠ 0 := by
    intro h; rw [hdiff] at h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hord] at hd; omega
  simpa using three_smul_eq_zero_three_halves_gap (g ∘ σ) hval i h2 h3

/-- **Arbitrary Order-4 Difference Sharp Ceiling (`3/2`)**: if any pair of entries `g r, g s`
has difference of additive order `4`, then `3 * 2^(n - 1) ≤ 2 * |G|`. -/
theorem order_four_diff_three_halves_gap {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (r s : Fin n) (hord : addOrderOf (g r - g s) = 4) :
    3 * 2 ^ (n - 1) ≤ 2 * Fintype.card G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrs : r ≠ s := by intro h; subst s; simp at hord
  obtain ⟨σ, i, hval, hdiff⟩ := reanchor_difference g hg r s hrs
  have h4 : 4 • diff (g ∘ σ) i = 0 := by
    rw [hdiff, ← hord]; exact addOrderOf_nsmul_eq_zero (x := g r - g s)
  have h2 : 2 • diff (g ∘ σ) i ≠ 0 := by
    intro h; rw [hdiff] at h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hord] at hd; omega
  simpa using four_smul_eq_zero_three_halves_gap (g ∘ σ) hval i h2 h4

/-- **Arbitrary Order-5 Difference Super-Ceiling (`15/8 = 1.875 > 3/2`)**: if any pair of entries
`g r, g s` has difference of additive order `5`, then `15 * 2^(n - 1) ≤ 8 * |G|` unconditionally
(strictly stronger than `25/16` and `325/192`, with no `NoTwoTorsionDiff` hypothesis). -/
theorem order_five_diff_fifteen_eighths_gap {n : ℕ} (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (r s : Fin n) (hord : addOrderOf (g r - g s) = 5) :
    15 * 2 ^ (n - 1) ≤ 8 * Fintype.card G := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hrs : r ≠ s := by intro h; subst s; simp at hord
  obtain ⟨σ, i, hval, hdiff⟩ := reanchor_difference g hg r s hrs
  have h5 : 5 • diff (g ∘ σ) i = 0 := by
    rw [hdiff, ← hord]; exact addOrderOf_nsmul_eq_zero (x := g r - g s)
  have h2 : 2 • diff (g ∘ σ) i ≠ 0 := by
    intro h; rw [hdiff] at h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hord] at hd; omega
  simpa using five_smul_eq_zero_fifteen_eighths_gap (g ∘ σ) hval i h2 h5

end ReanchorAndSmallOrder

section LocalSubgroupPacking

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The subgroup of `G` generated by the differences `{diff g i : i ∈ I}`. -/
def diffSubgroup (g : Fin (m + 1) → G) (I : Finset (Fin m)) : AddSubgroup G :=
  AddSubgroup.closure (I.image (diff g) : Set G)

omit [Fintype G] in
lemma ssum_mem_diffSubgroup (g : Fin (m + 1) → G) {I S : Finset (Fin m)} (hSI : S ⊆ I) :
    ssum g S ∈ diffSubgroup g I := by
  unfold ssum
  refine AddSubgroup.sum_mem _ fun j hj => AddSubgroup.subset_closure ?_
  exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hSI hj))

/-- **Local Subgroup Packing Theorem (`|H_I| < 2^(|I| + 1)`)**:
For any valid `(m + 1)`-tuple `g : Fin (m + 1) → G` and any index subset `I ⊆ Fin m`,
if the subgroup `H = diffSubgroup g I` generated by `{diff g i : i ∈ I}` satisfies
`Nat.card H < 2^(|I| + 1)`, then at most one translate of the local cube `P_I` fits in each
coset of `H`, yielding `Nat.card H * 2^(m - |I|) ≤ |G|`. -/
theorem local_subgroup_packing_of_lt_two_pow (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (I : Finset (Fin m)) (hHlt : Nat.card (diffSubgroup g I) < 2 ^ (I.card + 1)) :
    Nat.card (diffSubgroup g I) * 2 ^ (m - I.card) ≤ Fintype.card G := by
  classical
  let H := diffSubgroup g I
  let J := Finset.univ \ I
  let qmap : Finset (Fin m) → G ⧸ H := fun R => QuotientAddGroup.mk (s := H) (ssum g R)
  have hinj : Set.InjOn qmap (J.powerset : Set (Finset (Fin m))) := by
    intro R₁ hR₁ R₂ hR₂ heq
    by_contra hne
    have hR₁J : R₁ ⊆ J := Finset.mem_powerset.mp hR₁
    have hR₂J : R₂ ⊆ J := Finset.mem_powerset.mp hR₂
    have hdiff_mem : ssum g R₁ - ssum g R₂ ∈ H := by
      have := QuotientAddGroup.eq.mp heq.symm
      simpa [sub_eq_add_neg, add_comm] using this
    let P₁ : Finset G := I.powerset.image fun S => ssum g S + (ssum g R₁ - ssum g R₂)
    let P₂ : Finset G := I.powerset.image fun S => ssum g S
    have hP₁_sub : ∀ x ∈ P₁, x ∈ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
      exact H.add_mem (ssum_mem_diffSubgroup g (Finset.mem_powerset.mp hS)) hdiff_mem
    have hP₂_sub : ∀ x ∈ P₂, x ∈ H := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨S, hS, rfl⟩
      exact ssum_mem_diffSubgroup g (Finset.mem_powerset.mp hS)
    have hP₁_card : P₁.card = 2 ^ I.card := by
      rw [Finset.card_image_of_injective _ (fun S₁ S₂ h => ssum_injective g hg (add_right_cancel h)),
        Finset.card_powerset]
    have hP₂_card : P₂.card = 2 ^ I.card := by
      rw [Finset.card_image_of_injective _ (ssum_injective g hg), Finset.card_powerset]
    have hdisj : Disjoint P₁ P₂ := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_image.mp hx₁ with ⟨S₁, hS₁, rfl⟩
      rcases Finset.mem_image.mp hx₂ with ⟨S₂, hS₂, heqS⟩
      have hS₁I : S₁ ⊆ I := Finset.mem_powerset.mp hS₁
      have hS₂I : S₂ ⊆ I := Finset.mem_powerset.mp hS₂
      have hsum_eq : ssum g (S₁ ∪ R₁) = ssum g (S₂ ∪ R₂) := by
        have hd₁ : Disjoint S₁ R₁ :=
          Finset.disjoint_of_subset_left hS₁I (Finset.disjoint_of_subset_right hR₁J Finset.disjoint_sdiff)
        have hd₂ : Disjoint S₂ R₂ :=
          Finset.disjoint_of_subset_left hS₂I (Finset.disjoint_of_subset_right hR₂J Finset.disjoint_sdiff)
        unfold ssum
        rw [Finset.sum_union hd₁, Finset.sum_union hd₂]
        have h1 : ssum g S₁ + ssum g R₁ = ssum g S₂ + ssum g R₂ := by
          have := congrArg (· + ssum g R₂) heqS
          simpa [add_assoc, sub_add_cancel] using this.symm
        exact h1
      have hUeq : S₁ ∪ R₁ = S₂ ∪ R₂ := ssum_injective g hg hsum_eq
      apply hne
      ext x
      have hx_iff : x ∈ S₁ ∪ R₁ ↔ x ∈ S₂ ∪ R₂ := by rw [hUeq]
      constructor
      · intro hx1
        have hxnotI : x ∉ I := (Finset.mem_sdiff.mp (hR₁J hx1)).2
        rcases Finset.mem_union.mp (hx_iff.mp (Finset.mem_union_right _ hx1)) with hS | hR
        · exact False.elim (hxnotI (hS₂I hS))
        · exact hR
      · intro hx2
        have hxnotI : x ∉ I := (Finset.mem_sdiff.mp (hR₂J hx2)).2
        rcases Finset.mem_union.mp (hx_iff.mpr (Finset.mem_union_right _ hx2)) with hS | hR
        · exact False.elim (hxnotI (hS₁I hS))
        · exact hR
    have hunion_le : (P₁ ∪ P₂).card ≤ Fintype.card H := by
      let f : G → Option H := fun x => if hx : x ∈ H then some ⟨x, hx⟩ else none
      have hle : (P₁ ∪ P₂).card ≤ (Finset.univ : Finset H).card := by
        refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ H then ⟨x, hx⟩ else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro x hx y hy hxy
        have hxH : x ∈ H := by
          rcases Finset.mem_union.mp hx with h | h; exact hP₁_sub x h; exact hP₂_sub x h
        have hyH : y ∈ H := by
          rcases Finset.mem_union.mp hy with h | h; exact hP₁_sub y h; exact hP₂_sub y h
        simp only [hxH, hyH, ↓reduceDIte, Subtype.mk.injEq] at hxy
        exact hxy
      simpa using hle
    rw [Finset.card_union_of_disjoint hdisj, hP₁_card, hP₂_card, ← Nat.card_eq_fintype_card] at hunion_le
    have h2 : 2 ^ (I.card + 1) = 2 ^ I.card + 2 ^ I.card := by rw [pow_succ]; ring
    dsimp only [H] at hunion_le
    omega
  have hq_le : (J.powerset).card ≤ Fintype.card (G ⧸ H) := by
    have hle := Finset.card_le_univ (J.powerset.image qmap)
    rw [Finset.card_image_of_injOn hinj] at hle
    exact hle
  have hJ_card : J.card = m - I.card := by
    simp only [J, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_powerset, hJ_card] at hq_le
  have hlag := AddSubgroup.card_mul_index H
  rw [Nat.card_eq_fintype_card (α := G), AddSubgroup.index_eq_card, Nat.card_eq_fintype_card (α := G ⧸ H)] at hlag
  calc Nat.card H * 2 ^ (m - I.card)
      ≤ Nat.card H * Fintype.card (G ⧸ H) := Nat.mul_le_mul_left _ hq_le
    _ = Fintype.card G := hlag

/-- **Heredity of `ValidTuple` & `NoTwoTorsionDiff` on any Subtuple inside `diffSubgroup g I`**:
For any `I ⊆ Fin m` of cardinality `k`, there exists a valid `(k + 1)`-tuple `h : Fin (k + 1) → diffSubgroup g I`
whose entries are `0` and `{diff g i : i ∈ I}` (and if `g` has no order-2 differences, so does `h`). -/
lemma validTuple_subtuple (g : Fin (m + 1) → G) (hg : ValidTuple g) (I : Finset (Fin m)) :
    ∃ h : Fin (I.card + 1) → diffSubgroup g I,
      ValidTuple h ∧
      ((∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) →
        ∀ r s : Fin (I.card + 1), r ≠ s → 2 • (h r - h s) ≠ 0) := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let h : Fin (I.card + 1) → diffSubgroup g I :=
    Fin.cases 0 (fun j => ⟨diff g (e j).1, AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (e j).2))⟩)
  refine ⟨h, ?_, ?_⟩
  · intro k hk_sum hk_eq
    let K : Fin (m + 1) → ℕ :=
      Fin.cases (k 0) (fun i => if hi : i ∈ I then k (e.symm ⟨i, hi⟩).succ else 1)
    have hK_sum : ∑ r : Fin (m + 1), K r = m + 1 := by
      rw [Fin.sum_univ_succ]
      simp only [K, Fin.cases_zero, Fin.cases_succ]
      have hsplit : ∑ i : Fin m, (if hi : i ∈ I then k (e.symm ⟨i, hi⟩).succ else 1) =
          (∑ j : Fin I.card, k j.succ) + (m - I.card) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
        have h1 : ∑ i ∈ Finset.univ.filter (· ∈ I), (if hi : i ∈ I then k (e.symm ⟨i, hi⟩).succ else 1) =
            ∑ j : Fin I.card, k j.succ := by
          have hfilt : Finset.univ.filter (· ∈ I) = I := by ext x; simp
          rw [hfilt]
          refine (Finset.sum_bij (fun j _ => (e j).1) (fun j _ => (e j).2)
            (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
            (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
            (fun j _ => by simp [(e j).2])).symm
        have h2 : ∑ i ∈ Finset.univ.filter (· ∉ I), (if hi : i ∈ I then k (e.symm ⟨i, hi⟩).succ else 1) =
            m - I.card := by
          have hcongr : ∑ i ∈ Finset.univ.filter (· ∉ I), (if hi : i ∈ I then k (e.symm ⟨i, hi⟩).succ else 1) =
              ∑ _i ∈ Finset.univ.filter (· ∉ I), 1 :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
          rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]
          have hfilt : Finset.univ.filter (· ∉ I) = Finset.univ \ I := by ext x; simp
          rw [hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        rw [h1, h2]
      rw [hsplit]
      have hk' : k 0 + ∑ j : Fin I.card, k j.succ = I.card + 1 := by
        rw [← Fin.sum_univ_succ]; exact hk_sum
      have hIle : I.card ≤ m := by
        have := Finset.card_le_univ I; simpa using this
      omega
    have hK_eq : ∑ r : Fin (m + 1), K r • g r = ∑ r : Fin (m + 1), g r := by
      have hsub_zero : ∑ r : Fin (m + 1), K r • (g r - g 0) = ∑ r : Fin (m + 1), (g r - g 0) := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, sub_self, smul_zero, zero_add, zero_add]
        simp only [K, Fin.cases_succ]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
        conv_rhs => rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ I)]
        congr 1
        · have hfilt : Finset.univ.filter (· ∈ I) = I := by ext x; simp
          rw [hfilt]
          have hhk : (∑ r : Fin (I.card + 1), k r • (h r : G)) = ∑ r : Fin (I.card + 1), (h r : G) := by
            have := congrArg (diffSubgroup g I).subtype hk_eq
            simpa [map_sum] using this
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hhk
          simp only [h, Fin.cases_zero, AddSubgroup.coe_zero, smul_zero, zero_add, Fin.cases_succ] at hhk
          have hL : ∑ i ∈ I, (if hi : i ∈ I then k (e.symm ⟨i, hi⟩).succ else 1) • (g i.succ - g 0) =
              ∑ j : Fin I.card, k j.succ • diff g (e j).1 := by
            refine (Finset.sum_bij (fun j _ => (e j).1) (fun j _ => (e j).2)
              (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
              (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
              (fun j _ => by simp [(e j).2, diff])).symm
          have hR : ∑ i ∈ I, (g i.succ - g 0) = ∑ j : Fin I.card, diff g (e j).1 := by
            refine (Finset.sum_bij (fun j _ => (e j).1) (fun j _ => (e j).2)
              (fun j₁ _ j₂ _ h => e.injective (Subtype.ext h))
              (fun i hi => ⟨e.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
              (fun j _ => by simp [diff])).symm
          rw [hL, hR, hhk]
        · refine Finset.sum_congr rfl fun i hi => by
            simp [(Finset.mem_filter.mp hi).2]
      have h1 : (∑ r : Fin (m + 1), K r • g r) - (∑ r : Fin (m + 1), K r) • g 0 =
          (∑ r : Fin (m + 1), g r) - (m + 1) • g 0 := by
        rw [Finset.sum_smul]
        simpa [smul_sub, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin] using hsub_zero
      rw [hK_sum] at h1
      exact sub_left_inj.mp h1
    have hK1 := hg K hK_sum hK_eq
    intro r
    refine Fin.cases ?_ ?_ r
    · simpa [K] using hK1 0
    · intro j
      have := hK1 (e j).1.succ
      simpa [K, (e j).2] using this
  · intro hno2 r s hrs h2
    have h2G : 2 • ((h r : G) - (h s : G)) = 0 := by
      have := congrArg Subtype.val h2
      simpa using this
    revert hrs h2G
    refine Fin.cases ?_ ?_ r <;> refine Fin.cases ?_ ?_ s
    · intro hrs _; exact False.elim (hrs rfl)
    · intro j _ h2G
      simp only [h, Fin.cases_zero, AddSubgroup.coe_zero, Fin.cases_succ, zero_sub, diff,
        neg_sub] at h2G
      exact hno2 0 (e j).1.succ (Fin.succ_ne_zero _).symm h2G
    · intro i _ h2G
      simp only [h, Fin.cases_zero, AddSubgroup.coe_zero, Fin.cases_succ, sub_zero, diff] at h2G
      exact hno2 (e i).1.succ 0 (Fin.succ_ne_zero _) h2G
    · intro j i hrs h2G
      have hij : (e i).1 ≠ (e j).1 := fun h =>
        hrs (congrArg Fin.succ (e.injective (Subtype.ext h)))
      simp only [h, Fin.cases_succ, diff, sub_sub_sub_cancel_right] at h2G
      exact hno2 (e i).1.succ (e j).1.succ (fun h => hij (Fin.succ_injective _ h)) h2G

/-- **Minimal Counterexample Subgroup-Order Lower Bound**:
Suppose `g : Fin (m + 1) → G` is a valid tuple with `NoTwoTorsionDiff g` and `2 * |G| < 3 * 2^m`,
and suppose every `NoTwoTorsionDiff` valid `(k + 1)`-tuple of strictly smaller length (`1 ≤ k < m`)
already satisfies the sharp `3/2` bound. Then for every nonempty proper subset `I ⊂ Fin m`,
`2^(|I| + 1) ≤ Nat.card (diffSubgroup g I)`. -/
theorem minimal_counterexample_subgroup_ge_two_pow
    (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (hctex : 2 * Fintype.card G < 3 * 2 ^ m)
    (hmin : ∀ (k : ℕ), 1 ≤ k → k < m →
      ∀ (H : AddSubgroup G) (h : Fin (k + 1) → H), ValidTuple h →
        (∀ r s : Fin (k + 1), r ≠ s → 2 • (h r - h s) ≠ 0) →
        3 * 2 ^ k ≤ 2 * Nat.card H)
    (I : Finset (Fin m)) (hIne : I.Nonempty) (hIlt : I.card < m) :
    2 ^ (I.card + 1) ≤ Nat.card (diffSubgroup g I) := by
  by_contra hlt
  push Not at hlt
  obtain ⟨h, hval, hno2_h⟩ := validTuple_subtuple g hg I
  have hH_ge : 3 * 2 ^ I.card ≤ 2 * Nat.card (diffSubgroup g I) :=
    hmin I.card (Finset.card_pos.mpr hIne) hIlt (diffSubgroup g I) h hval (hno2_h hno2)
  have hpack := local_subgroup_packing_of_lt_two_pow g hg I hlt
  have hpow : 2 ^ I.card * 2 ^ (m - I.card) = 2 ^ m := by
    rw [← pow_add]; congr 1; omega
  have h32 : 3 * 2 ^ m ≤ 2 * Fintype.card G := by
    calc 3 * 2 ^ m = (3 * 2 ^ I.card) * 2 ^ (m - I.card) := by rw [← hpow]; ring
      _ ≤ (2 * Nat.card (diffSubgroup g I)) * 2 ^ (m - I.card) := Nat.mul_le_mul_right _ hH_ge
      _ = 2 * (Nat.card (diffSubgroup g I) * 2 ^ (m - I.card)) := by ring
      _ ≤ 2 * Fintype.card G := Nat.mul_le_mul_left 2 hpack
  omega

/-- **Generation by Any `m - 1` Differences**: in a minimal counterexample (`m ≥ 2`),
omitting any single direction `i : Fin m` leaves `m - 1` differences that generate the entire
group `G`. -/
theorem minimal_counterexample_gen_by_m_sub_one
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (hm : 2 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (hctex : 2 * Fintype.card G < 3 * 2 ^ m)
    (hmin : ∀ (k : ℕ), 1 ≤ k → k < m →
      ∀ (H : AddSubgroup G) (h : Fin (k + 1) → H), ValidTuple h →
        (∀ r s : Fin (k + 1), r ≠ s → 2 • (h r - h s) ≠ 0) →
        3 * 2 ^ k ≤ 2 * Nat.card H)
    (i : Fin m) :
    diffSubgroup g (Finset.univ.erase i) = ⊤ := by
  let I := Finset.univ.erase i
  have hIc : I.card = m - 1 := by
    simp [I, Finset.card_erase_of_mem (Finset.mem_univ i)]
  have hge := minimal_counterexample_subgroup_ge_two_pow g hg hno2 hctex hmin I
    (Finset.card_pos.mp (by omega)) (by omega)
  rw [hIc, show m - 1 + 1 = m by omega] at hge
  have hlag := AddSubgroup.card_mul_index (diffSubgroup g I)
  rw [Nat.card_eq_fintype_card (α := G)] at hlag
  have hidx1 : (diffSubgroup g I).index = 1 := by
    by_contra hne
    have hpos : 0 < (diffSubgroup g I).index := by
      rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
    have h2le : 2 ≤ (diffSubgroup g I).index := by omega
    have hGge : 2 * 2 ^ m ≤ Fintype.card G := by
      calc 2 * 2 ^ m ≤ (diffSubgroup g I).index * Nat.card (diffSubgroup g I) :=
            Nat.mul_le_mul h2le hge
        _ = Nat.card (diffSubgroup g I) * (diffSubgroup g I).index := mul_comm _ _
        _ = Fintype.card G := hlag
    omega
  exact AddSubgroup.index_eq_one.mp hidx1

/-- **Index `≤ 2` for Any `m - 2` Differences**: in a minimal counterexample (`m ≥ 3`),
omitting any two distinct directions `i ≠ j` leaves `m - 2` differences that generate a subgroup
of index at most `2`. -/
theorem minimal_counterexample_index_le_two
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (hm : 3 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (hctex : 2 * Fintype.card G < 3 * 2 ^ m)
    (hmin : ∀ (k : ℕ), 1 ≤ k → k < m →
      ∀ (H : AddSubgroup G) (h : Fin (k + 1) → H), ValidTuple h →
        (∀ r s : Fin (k + 1), r ≠ s → 2 • (h r - h s) ≠ 0) →
        3 * 2 ^ k ≤ 2 * Nat.card H)
    (i j : Fin m) (hij : i ≠ j) :
    (diffSubgroup g ((Finset.univ.erase i).erase j)).index ≤ 2 := by
  let I := (Finset.univ.erase i).erase j
  have hIc : I.card = m - 2 := by
    simp only [I]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hge := minimal_counterexample_subgroup_ge_two_pow g hg hno2 hctex hmin I
    (Finset.card_pos.mp (by omega)) (by omega)
  rw [hIc, show m - 2 + 1 = m - 1 by omega] at hge
  have hlag := AddSubgroup.card_mul_index (diffSubgroup g I)
  rw [Nat.card_eq_fintype_card (α := G)] at hlag
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    calc 2 ^ m = 2 ^ ((m - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (m - 1) := by rw [pow_succ]; ring
  by_contra hgt
  have h3le : 3 ≤ (diffSubgroup g I).index := by dsimp only [I] at hgt ⊢; omega
  have hGge : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
    calc 3 * 2 ^ (m - 1) ≤ (diffSubgroup g I).index * Nat.card (diffSubgroup g I) :=
          Nat.mul_le_mul h3le hge
      _ = Nat.card (diffSubgroup g I) * (diffSubgroup g I).index := mul_comm _ _
      _ = Fintype.card G := hlag
  omega

/-- **No Large Fiber Under Quotient Homomorphisms**: in a minimal counterexample (`m ≥ 3`),
for every surjective homomorphism `φ : G →+ Q` onto a finite group `Q` with `|Q| ≥ 3`,
every fiber `{r : Fin (m + 1) | φ (g r) = q}` has cardinality at most `m - 2` (`= n - 3`). -/
theorem minimal_counterexample_no_large_fiber
    {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (hm : 3 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (hctex : 2 * Fintype.card G < 3 * 2 ^ m)
    (hmin : ∀ (k : ℕ), 1 ≤ k → k < m →
      ∀ (H : AddSubgroup G) (h : Fin (k + 1) → H), ValidTuple h →
        (∀ r s : Fin (k + 1), r ≠ s → 2 • (h r - h s) ≠ 0) →
        3 * 2 ^ k ≤ 2 * Nat.card H)
    (φ : G →+ Q) (hsurj : Function.Surjective φ) (hQ : 3 ≤ Fintype.card Q) (q : Q) :
    (Finset.univ.filter fun r : Fin (m + 1) => φ (g r) = q).card ≤ m - 2 := by
  classical
  by_contra hgt
  set F := Finset.univ.filter fun r : Fin (m + 1) => φ (g r) = q
  have hFge : m - 1 ≤ F.card := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let σ := Equiv.swap (0 : Fin (m + 1)) s
  let g' : Fin (m + 1) → G := g ∘ σ
  have hg' : ValidTuple g' := N5.validTuple_comp_perm hg σ
  have hno2' : ∀ r t : Fin (m + 1), r ≠ t → 2 • (g' r - g' t) ≠ 0 := fun r t hrt =>
    hno2 (σ r) (σ t) (fun h => hrt (σ.injective h))
  let F' := Finset.univ.filter fun r : Fin (m + 1) => φ (g' r) = q
  have hF'_card : F'.card = F.card := by
    refine Finset.card_bij (fun r _ => σ r) ?_ ?_ ?_
    · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
    · intro r₁ _ r₂ _ h; exact σ.injective h
    · intro r hr
      exact ⟨σ.symm r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [g'] using (Finset.mem_filter.mp hr).2⟩, Equiv.apply_symm_apply σ r⟩
  have h0_mem : (0 : Fin (m + 1)) ∈ F' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simpa [g', σ] using (Finset.mem_filter.mp hs).2
  let I_full := Finset.univ.filter fun i : Fin m => φ (g' i.succ) = q
  have hI_full_card : I_full.card = F'.card - 1 := by
    have hbij : I_full.card = (F'.erase 0).card := by
      refine Finset.card_bij (fun i _ => i.succ) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩⟩
      · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
      · intro r hr
        have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
        exact ⟨r.pred hr0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [Fin.succ_pred] using (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2⟩,
          Fin.succ_pred r hr0⟩
    rw [hbij, Finset.card_erase_of_mem h0_mem]
  have hI_ge : m - 2 ≤ I_full.card := by omega
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq hI_ge
  have hH_le_ker : diffSubgroup g' I ≤ φ.ker := by
    rw [diffSubgroup, AddSubgroup.closure_le]
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, hiI, rfl⟩
    have hi_q : φ (g' i.succ) = q := (Finset.mem_filter.mp (hI_sub hiI)).2
    have h0_q : φ (g' 0) = q := (Finset.mem_filter.mp h0_mem).2
    simp [AddMonoidHom.mem_ker, diff, hi_q, h0_q]
  have hcomp_card : (Finset.univ \ I).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hI_card]; omega
  obtain ⟨i, j, hij, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
  have hI_eq : I = (Finset.univ.erase i).erase j := by
    ext x
    constructor
    · intro hx
      have hnot : x ∉ Finset.univ \ I := fun h => (Finset.mem_sdiff.mp h).2 hx
      rw [hcomp_eq, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact Finset.mem_erase.mpr ⟨hnot.2, Finset.mem_erase.mpr ⟨hnot.1, Finset.mem_univ x⟩⟩
    · intro hx
      have hxj := (Finset.mem_erase.mp hx).1
      have hxi := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      by_contra hnot
      have hmem : x ∈ Finset.univ \ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hcomp_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction
  have hidx_le2 : (diffSubgroup g' I).index ≤ 2 := by
    rw [hI_eq]
    exact minimal_counterexample_index_le_two g' hg' hm hno2' hctex hmin i j hij
  have hker_dvd : φ.ker.index ∣ (diffSubgroup g' I).index :=
    AddSubgroup.index_dvd_of_le hH_le_ker
  have hker_eq : φ.ker.index = Fintype.card Q := by
    rw [AddSubgroup.index_eq_card]
    have eQ := QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj
    rw [Nat.card_congr eQ.toEquiv, Nat.card_eq_fintype_card]
  have hidx_pos : 0 < (diffSubgroup g' I).index := by
    rw [AddSubgroup.index_eq_card]; exact Nat.card_pos
  have hker_le : φ.ker.index ≤ (diffSubgroup g' I).index :=
    Nat.le_of_dvd hidx_pos hker_dvd
  omega

end LocalSubgroupPacking

end MinModulusGap
