import MinModulusGapTypeAStructure

/-!
# General-`n` Even-Modulus Numerical Lower Bounds & Type-A Half-Turn Bollobás Structure

This module pushes the even-modulus parity decomposition and cross-parity obstructions from
`MinModulusGapTypeAStructure.lean` into unconditional general-`n` numerical lower bounds:

1. **Cross-Parity Deficit-Sum Cardinality & Exponential-Sum Bounds**
   (`valid_delta_card_ge_two_pow_pred`, `valid_delta_card_ge_two_pow_pred_add_one`,
    `even_modulus_cross_parity_card_bounds`, `even_modulus_balanced_two_pow_sum_bound`):
   - Every valid `r`-subset `B ⊆ ZMod M` (`r ≥ 1`) has `2^(r - 1) ≤ |Δ_B(r)|`; if `r ≥ 2`,
     an explicit witness `d_i - Φ([r-1] \ {i}) ∈ Δ_B(r) \ (-Σ_B)` improves this to
     `2^(r - 1) + 1 ≤ |Δ_B(r)|`.
   - Combining with `even_modulus_cross_parity_disjoint` yields exact packing bounds on
     `|Δ_E(a - 2k)| + |Δ_O(b + 2k)| ≤ M` and the balanced-parity bound
     `2^(a - 1) + 2^(b - 1) + 1 ≤ M` (`2^a + 2^b + 2 ≤ 2 * M`) for all `a, b ≥ 2`.

2. **Cross-Parity Binomial Lower Bound via Balanced-Layer Injection**
   (`even_modulus_balanced_binom_bound`, `even_modulus_balanced_central_binom_bound`):
   - Applying Vandermonde's identity to `even_modulus_balanced_layer_inj` across `p ∈ {0, 1}`
     proves `Nat.choose n r ≤ 2 * M` for all `0 ≤ r ≤ n` (in particular
     `Nat.choose n (n / 2) ≤ 2 * M`), purely from cross-parity obstructions.

3. **Type-A Even-Modulus Half-Turn Collision Identity & Two-Layer Bollobás Bounds**
   (`even_modulus_two_sigma_card_identity`, `even_modulus_typeA_halfturn_card_ge_two`,
    `even_modulus_typeA_halfturn_two_layer_bollobas`,
    `even_modulus_typeA_halfturn_layer0_density`):
   - In `ZMod (2 * M)`, the doubling image `2 • Σ` lies inside the even subgroup of size `M`,
     and `2 * |2 • Σ| + |ℋ| = 2^(m + 1)` where `ℋ = {S : Φ(S) + M ∈ Σ}`, giving the exact
     deficit inequality `2^n - |ℋ| ≤ 2 * M`.
   - Under `NoTwoTorsionDiff` (Type-A), every half-turn difference pair `(A, B)` with
     `Φ(A) - Φ(B) = M` satisfies `|A| + |B| ≥ 2` (and `|A| = |B| ≥ 2` on layer `0`).
   - For every `d : ℤ`, the two-layer family `ℱ_M^(d) ∪ ℱ_M^(d + 1)` is a symmetric Bollobás
     two-family (`∑ 1 / C(|A| + |B|, |A|) ≤ 1`).
   - Consequently, the layer-`0` half-turn collision set `{S : ∃ T, |S| = |T| ∧ Φ(S) + M = Φ(T)}`
     has density at most `3 / 8` of `Σ` (`8 * |ℋ_0| ≤ 3 * 2^(n - 1)`).
-/

open Finset
open scoped BigOperators

namespace MinModulusGap.EvenBounds

open MinModulusGap.TypeAStructure

section DeltaCardinalityBounds

/-- Decidable finite set of achievable multiset-deficit sums `Δ_B(c) ⊆ ZMod M`. -/
noncomputable def deltaFinset {M : ℕ} [NeZero M] (B : Finset (ZMod M)) (c : ℕ) : Finset (ZMod M) :=
  by
    classical
    exact Finset.univ.filter fun δ => IsAchievableDelta B c δ

private lemma mem_deltaFinset_iff {M : ℕ} [NeZero M] {B : Finset (ZMod M)} {c : ℕ} {δ : ZMod M} :
    δ ∈ deltaFinset B c ↔ IsAchievableDelta B c δ := by
  classical
  simp [deltaFinset]

/-- Step-2 sumset inclusion: if `δ ∈ Δ_B(c)` and `x, y ∈ B`, then `δ + x + y ∈ Δ_B(c + 2)`. -/
theorem delta_step_two {M : ℕ} {B : Finset (ZMod M)} {c : ℕ} {δ x y : ZMod M}
    (hδ : IsAchievableDelta B c δ) (hx : x ∈ B) (hy : y ∈ B) :
    IsAchievableDelta B (c + 2) (δ + x + y) := by
  classical
  obtain ⟨m, hms, hmv⟩ := hδ
  let m' : ZMod M → ℕ := fun z => m z + (if z = x then 1 else 0) + (if z = y then 1 else 0)
  refine ⟨m', ?_, ?_⟩
  · calc ∑ z ∈ B, m' z
        = (∑ z ∈ B, m z) + (∑ z ∈ B, if z = x then 1 else 0) + (∑ z ∈ B, if z = y then 1 else 0) := by
          simp only [m', Finset.sum_add_distrib]
      _ = c + 1 + 1 := by simp [hms, hx, hy]
      _ = c + 2 := by omega
  · calc ∑ z ∈ B, (m' z : ZMod M) * z - ∑ z ∈ B, z
        = (∑ z ∈ B, (m z : ZMod M) * z - ∑ z ∈ B, z) +
          (∑ z ∈ B, ((if z = x then 1 else 0 : ℕ) : ZMod M) * z) +
          (∑ z ∈ B, ((if z = y then 1 else 0 : ℕ) : ZMod M) * z) := by
          simp only [m', Nat.cast_add, add_mul, Finset.sum_add_distrib]; ring
      _ = δ + x + y := by
          rw [hmv]
          have h1 : ∑ z ∈ B, ((if z = x then 1 else 0 : ℕ) : ZMod M) * z = x := by
            have : ∀ z ∈ B, ((if z = x then 1 else 0 : ℕ) : ZMod M) * z = if z = x then z else 0 := by
              intro z _; split_ifs <;> simp
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' B x (fun z => z)]
            simp [hx]
          have h2 : ∑ z ∈ B, ((if z = y then 1 else 0 : ℕ) : ZMod M) * z = y := by
            have : ∀ z ∈ B, ((if z = y then 1 else 0 : ℕ) : ZMod M) * z = if z = y then z else 0 := by
              intro z _; split_ifs <;> simp
            rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' B y (fun z => z)]
            simp [hy]
          rw [h1, h2]

private lemma isValidMod_to_validTuple_mem {N n : ℕ} {A : Finset (ZMod N)}
    (hcard : #A = n) (hval : IsValidMod A) :
    ∃ g : Fin n → ZMod N, Function.Injective g ∧ (∀ i, g i ∈ A) ∧ ValidTuple g := by
  classical
  let e : Fin n ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij), fun i => (e i).property, ?_⟩
  intro k hk hsum
  let mf : ZMod N → ℕ := fun x => if hx : x ∈ A then k (e.symm ⟨x, hx⟩) else 0
  have hmf_sum : ∑ x ∈ A, mf x = #A := by
    rw [hcard, ← hk]
    refine (Finset.sum_bij (fun (i : Fin n) _ => (e i).val)
      (fun i _ => (e i).property)
      (fun i _ j _ h => e.injective (Subtype.ext h))
      (fun x hx => ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp⟩)
      (fun i _ => ?_)).symm
    simp [mf, (e i).property]
  have hmf_val : ∑ x ∈ A, (mf x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∑ x ∈ A, (mf x : ZMod N) * x = ∑ i : Fin n, k i • (e i).val := by
      refine (Finset.sum_bij (fun (i : Fin n) _ => (e i).val)
        (fun i _ => (e i).property)
        (fun i _ j _ h => e.injective (Subtype.ext h))
        (fun x hx => ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp⟩)
        (fun i _ => ?_)).symm
      simp [mf, (e i).property, nsmul_eq_mul]
    have h2 : ∑ x ∈ A, x = ∑ i : Fin n, (e i).val := by
      refine (Finset.sum_bij (fun (i : Fin n) _ => (e i).val)
        (fun i _ => (e i).property)
        (fun i _ j _ h => e.injective (Subtype.ext h))
        (fun x hx => ⟨e.symm ⟨x, hx⟩, mem_univ _, by simp⟩)
        (fun i _ => rfl)).symm
    rw [h1, h2, hsum]
  have hall := hval mf hmf_sum hmf_val
  intro i
  have hi := hall (e i).val (e i).property
  simpa [mf, (e i).property] using hi

/-- Every valid `r`-subset `B ⊆ ZMod M` (`r ≥ 1`) satisfies `2^(r - 1) ≤ #(deltaFinset B r)`
(because `-Σ_B ⊆ Δ_B(r)`). -/
theorem valid_delta_card_ge_two_pow_pred {M r : ℕ} (hM : 0 < M) (hr : 1 ≤ r)
    {B : Finset (ZMod M)} (hcard : #B = r) (hval : IsValidMod B) :
    have : NeZero M := ⟨by omega⟩
    2 ^ (r - 1) ≤ #(deltaFinset B r) := by
  classical
  have : NeZero M := ⟨by omega⟩
  let m := r - 1
  have hrm : r = m + 1 := by omega
  rw [hrm] at hcard ⊢
  simp only [Nat.add_sub_cancel]
  obtain ⟨g, hginj, hgrange, hgval⟩ := isValidMod_to_validTuple_mem hcard hval
  -- Map `S : Finset (Fin m)` to `-ssum g S ∈ deltaFinset B (m + 1)`.
  have hsub : (Finset.univ : Finset (Finset (Fin m))).image (fun S => -ssum g S) ⊆
      deltaFinset B (m + 1) := by
    intro δ hδ
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hδ
    rw [mem_deltaFinset_iff]
    -- Choose multiplicity `mB (g 0) = 1 + #S`, `mB (g i.succ) = 0` for `i ∈ S`, `1` for `i ∉ S`.
    let mB : ZMod M → ℕ := fun x =>
      if x = g 0 then 1 + #S
      else if ∃ i : Fin m, i ∈ S ∧ g i.succ = x then 0
      else 1
    have hB_eq : B = Finset.univ.image g := by
      ext x
      constructor
      · intro hx
        have hcard_img : #(Finset.univ.image g) = m + 1 := by
          rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
        have hsub_img : Finset.univ.image g ⊆ B := by
          intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hgrange i
        have heq := Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard, hcard_img])
        rwa [heq]
      · intro hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hgrange i
    have hmB_0 : mB (g 0) = 1 + #S := by simp [mB]
    have hmB_succ : ∀ i : Fin m, mB (g i.succ) = if i ∈ S then 0 else 1 := by
      intro i
      have hne0 : g i.succ ≠ g 0 := fun h => Fin.succ_ne_zero i (hginj h)
      have hex : (∃ j : Fin m, j ∈ S ∧ g j.succ = g i.succ) ↔ i ∈ S := by
        constructor
        · rintro ⟨j, hj, heq⟩; have := Fin.succ_injective _ (hginj heq); rwa [← this]
        · intro hi; exact ⟨i, hi, rfl⟩
      simp [mB, hne0, hex]
    refine ⟨mB, ?_, ?_⟩
    · rw [hB_eq, Finset.sum_image (fun a _ b _ h => hginj h), Fin.sum_univ_succ, hmB_0]
      simp only [hmB_succ]
      have hcnt : ∑ i : Fin m, (if i ∈ S then 0 else 1) = m - #S := by
        have h1 : (∑ i : Fin m, (if i ∈ S then 1 else 0)) +
            (∑ i : Fin m, (if i ∈ S then 0 else 1)) = m := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin m, ((if i ∈ S then 1 else 0) + (if i ∈ S then 0 else 1))
              = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
            _ = m := by simp
        have h2 : ∑ i : Fin m, (if i ∈ S then 1 else 0) = #S := by
          simp
        omega
      have hSle : #S ≤ m := by simpa using Finset.card_le_univ S
      omega
    · rw [hB_eq, Finset.sum_image (fun a _ b _ h => hginj h),
        Finset.sum_image (fun a _ b _ h => hginj h),
        Fin.sum_univ_succ, Fin.sum_univ_succ, hmB_0]
      simp only [hmB_succ]
      have hdiff_sum : ∑ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ -
          ∑ i : Fin m, g i.succ = -(∑ i ∈ S, g i.succ) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ - g i.succ =
            if i ∈ S then -g i.succ else 0 := by
          intro i; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_neg_distrib]
      have hss_eq : ssum g S = ∑ i ∈ S, g i.succ - (#S : ZMod M) * g 0 := by
        unfold ssum diff
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hss_eq]
      calc ((1 + #S : ℕ) : ZMod M) * g 0 + ∑ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ -
            (g 0 + ∑ i : Fin m, g i.succ)
          = (#S : ZMod M) * g 0 +
            (∑ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ - ∑ i : Fin m, g i.succ) := by
            push_cast; ring
        _ = (#S : ZMod M) * g 0 + -(∑ i ∈ S, g i.succ) := by rw [hdiff_sum]
        _ = -(∑ i ∈ S, g i.succ - (#S : ZMod M) * g 0) := by ring
  have hinj_neg : Function.Injective (fun S : Finset (Fin m) => -ssum g S) :=
    neg_injective.comp (ssum_injective g hgval)
  have hcard_img : ((Finset.univ : Finset (Finset (Fin m))).image (fun S => -ssum g S)).card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ hinj_neg, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  exact hcard_img ▸ Finset.card_le_card hsub

/-- Every valid `r`-subset `B ⊆ ZMod M` (`r ≥ 3`) satisfies `2^(r - 1) + 1 ≤ #(deltaFinset B r)`
(using the explicit witness `d_i - Φ([r-1] \ {i}) ∈ Δ_B(r) \ (-Σ_B)` for a non-order-2 difference).
(Sharp: for `r = 2`, `B = {0, M/2}` in even `ZMod M` achieves `|Δ_B(2)| = 2 = 2^(2-1)`.) -/
theorem valid_delta_card_ge_two_pow_pred_add_one {M r : ℕ} (hM : 0 < M) (hr : 3 ≤ r)
    {B : Finset (ZMod M)} (hcard : #B = r) (hval : IsValidMod B) :
    have : NeZero M := ⟨by omega⟩
    2 ^ (r - 1) + 1 ≤ #(deltaFinset B r) := by
  classical
  have : NeZero M := ⟨by omega⟩
  let m := r - 1
  have hrm : r = m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  rw [hrm] at hcard ⊢
  simp only [Nat.add_sub_cancel]
  obtain ⟨g, hginj, hgrange, hgval⟩ := isValidMod_to_validTuple_mem hcard hval
  have hB_eq : B = Finset.univ.image g := by
    ext x
    constructor
    · intro hx
      have hcard_img : #(Finset.univ.image g) = m + 1 := by
        rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_fin]
      have hsub_img : Finset.univ.image g ⊆ B := by
        intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; exact hgrange i
      have heq := Finset.eq_of_subset_of_card_le hsub_img (by rw [hcard, hcard_img])
      rwa [heq]
    · intro hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hgrange i
  -- Find an index `i₀ : Fin m` with `2 • diff g i₀ ≠ 0`.
  -- In cyclic `ZMod M`, at most ONE nonzero element satisfies `2 • x = 0`, and `m ≥ 2`!
  have hex_non2 : ∃ i₀ : Fin m, 2 • diff g i₀ ≠ 0 := by
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    by_cases h0 : 2 • diff g i0 ≠ 0
    · exact ⟨i0, h0⟩
    · push Not at h0
      refine ⟨i1, fun h1 => ?_⟩
      have hd0_ne : diff g i0 ≠ 0 := fun hz =>
        Fin.succ_ne_zero i0 (hginj (sub_eq_zero.mp hz))
      have hd1_ne : diff g i1 ≠ 0 := fun hz =>
        Fin.succ_ne_zero i1 (hginj (sub_eq_zero.mp hz))
      have hval_eq : ∀ x : ZMod M, x ≠ 0 → 2 • x = 0 → 2 * x.val = M := by
        intro x hx h2x
        have hlt := ZMod.val_lt x
        have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0v => hx (by rw [← ZMod.natCast_zmod_val x, h0v]; simp))
        have hdvd : M ∣ 2 * x.val := by
          apply (ZMod.natCast_eq_zero_iff (2 * x.val) M).mp
          push_cast; rw [ZMod.natCast_zmod_val]; simpa [two_nsmul, two_mul] using h2x
        obtain ⟨q, hq⟩ := hdvd
        have hq1 : q = 1 := by nlinarith
        rw [hq, hq1, mul_one]
      have hv0 := hval_eq (diff g i0) hd0_ne h0
      have hv1 := hval_eq (diff g i1) hd1_ne h1
      have heq_d : diff g i0 = diff g i1 := by
        rw [← ZMod.natCast_zmod_val (diff g i0), ← ZMod.natCast_zmod_val (diff g i1)]
        congr 1; omega
      have heq_g : g i0.succ = g i1.succ := by
        unfold diff at heq_d; exact sub_left_inj.mp heq_d
      have heq_i : i0 = i1 := Fin.succ_injective _ (hginj heq_g)
      have hval_i := congrArg Fin.val heq_i
      simp [i0, i1] at hval_i
  obtain ⟨i₀, hi₀_2⟩ := hex_non2
  -- Witness `w = diff g i₀ - ssum g (Finset.univ.erase i₀)` lies in `deltaFinset B (m+1) \ (-Σ_B)`.
  let S₀ : Finset (Fin m) := Finset.univ.erase i₀
  let w : ZMod M := diff g i₀ - ssum g S₀
  have hw_not_neg_sig : w ∉ (Finset.univ : Finset (Finset (Fin m))).image (fun S => -ssum g S) := by
    intro hmem
    obtain ⟨T, _, hTeq⟩ := Finset.mem_image.mp hmem
    -- `-ssum g T = diff g i₀ - ssum g S₀` => `diff g i₀ + ssum g T = ssum g S₀`
    have heq : diff g i₀ + ssum g T = ssum g S₀ := by
      have : diff g i₀ - ssum g S₀ = -ssum g T := hTeq.symm
      linear_combination this
    by_cases hiT : i₀ ∈ T
    · have hsplit : ssum g T = diff g i₀ + ssum g (T.erase i₀) := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
      rw [hsplit] at heq
      have h2eq : 2 • diff g i₀ + ssum g (T.erase i₀) = ssum g S₀ := by
        rw [two_nsmul]; linear_combination heq
      have hsub_er : T.erase i₀ ⊆ S₀ := by
        intro j hj; exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
      -- By `no_valid_relation`, `|T.erase i₀| ≥ |S₀|`, so `T.erase i₀ = S₀`, giving `2 • diff g i₀ = 0`!
      have hcard_ge : S₀.card ≤ (T.erase i₀).card := by
        by_contra hlt
        let d : Fin m → ℤ := fun j =>
          (if j = i₀ then 2 else 0) + (if j ∈ T.erase i₀ then 1 else 0) - (if j ∈ S₀ then 1 else 0)
        have hd_ge : ∀ j, -1 ≤ d j := fun j => by dsimp [d]; split_ifs <;> omega
        have hd_sum : ∑ j : Fin m, d j ≤ 1 := by
          have hcalc : ∑ j : Fin m, d j = 2 + ((T.erase i₀).card : ℤ) - (S₀.card : ℤ) := by
            simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
          omega
        have hd_val : ∑ j : Fin m, d j • diff g j = 0 := by
          have hcalc : ∑ j : Fin m, d j • diff g j =
              (2 : ℤ) • diff g i₀ + ssum g (T.erase i₀) - ssum g S₀ := by
            simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_ite_mem, Finset.univ_inter]
            rfl
          rw [hcalc, show (2 : ℤ) • diff g i₀ = 2 • diff g i₀ from natCast_zsmul _ 2, h2eq, sub_self]
        have hdi := no_valid_relation g hgval d hd_ge hd_sum hd_val i₀
        simp [d, S₀] at hdi
      have hTeqS : T.erase i₀ = S₀ := Finset.eq_of_subset_of_card_le hsub_er hcard_ge
      rw [hTeqS] at h2eq
      exact hi₀_2 (by linear_combination h2eq)
    · have hss : ssum g (insert i₀ T) = ssum g S₀ := by
        unfold ssum; rw [Finset.sum_insert hiT]; exact heq
      have hEq := ssum_injective g hgval hss
      have hi_in : i₀ ∈ S₀ := hEq ▸ Finset.mem_insert_self i₀ T
      exact Finset.notMem_erase i₀ Finset.univ hi_in
  have hw_in_delta : w ∈ deltaFinset B (m + 1) := by
    rw [mem_deltaFinset_iff]
    let mB : ZMod M → ℕ := fun x =>
      if x = g 0 then m - 1
      else if x = g i₀.succ then 2
      else 0
    have hmB_0 : mB (g 0) = m - 1 := by simp [mB]
    have hmB_succ : ∀ i : Fin m, mB (g i.succ) = if i = i₀ then 2 else 0 := by
      intro i
      have hne0 : g i.succ ≠ g 0 := fun h => Fin.succ_ne_zero i (hginj h)
      have heq_iff : g i.succ = g i₀.succ ↔ i = i₀ :=
        ⟨fun h => Fin.succ_injective _ (hginj h), fun h => by rw [h]⟩
      simp [mB, hne0, heq_iff]
    refine ⟨mB, ?_, ?_⟩
    · rw [hB_eq, Finset.sum_image (fun a _ b _ h => hginj h), Fin.sum_univ_succ, hmB_0]
      simp only [hmB_succ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      omega
    · rw [hB_eq, Finset.sum_image (fun a _ b _ h => hginj h),
        Finset.sum_image (fun a _ b _ h => hginj h),
        Fin.sum_univ_succ, Fin.sum_univ_succ, hmB_0]
      simp only [hmB_succ]
      have hL : ∑ i : Fin m, ((if i = i₀ then 2 else 0 : ℕ) : ZMod M) * g i.succ = 2 * g i₀.succ := by
        have h1 : ∀ i : Fin m, ((if i = i₀ then 2 else 0 : ℕ) : ZMod M) * g i.succ =
            if i = i₀ then 2 * g i.succ else 0 := by
          intro i; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_eq']
        simp
      have hR : ∑ i : Fin m, g i.succ = g i₀.succ + ∑ i ∈ S₀, g i.succ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hS₀_card : S₀.card = m - 1 := by
        simp [S₀]
      have hw_eq : w = g i₀.succ - ∑ i ∈ S₀, g i.succ + ((m - 1 : ℕ) : ZMod M) * g 0 - g 0 := by
        dsimp only [w]
        unfold ssum diff
        rw [Finset.sum_sub_distrib, Finset.sum_const, hS₀_card, nsmul_eq_mul]
        ring
      rw [hL, hR, hw_eq]
      ring
  -- Also `-Σ_B ⊆ deltaFinset B (m + 1)` (same proof as above via `valid_delta_card_ge_two_pow_pred`,
  -- or directly insert `w` into `-Σ_B`!).
  have hsub_neg : (Finset.univ : Finset (Finset (Fin m))).image (fun S => -ssum g S) ⊆
      deltaFinset B (m + 1) := by
    intro δ hδ
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hδ
    rw [mem_deltaFinset_iff]
    let mB : ZMod M → ℕ := fun x =>
      if x = g 0 then 1 + #S
      else if ∃ i : Fin m, i ∈ S ∧ g i.succ = x then 0
      else 1
    have hmB_0 : mB (g 0) = 1 + #S := by simp [mB]
    have hmB_succ : ∀ i : Fin m, mB (g i.succ) = if i ∈ S then 0 else 1 := by
      intro i
      have hne0 : g i.succ ≠ g 0 := fun h => Fin.succ_ne_zero i (hginj h)
      have hex : (∃ j : Fin m, j ∈ S ∧ g j.succ = g i.succ) ↔ i ∈ S :=
        ⟨fun ⟨j, hj, heq⟩ => Fin.succ_injective _ (hginj heq) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
      simp [mB, hne0, hex]
    refine ⟨mB, ?_, ?_⟩
    · rw [hB_eq, Finset.sum_image (fun a _ b _ h => hginj h), Fin.sum_univ_succ, hmB_0]
      simp only [hmB_succ]
      have hcnt : ∑ i : Fin m, (if i ∈ S then 0 else 1) = m - #S := by
        have h1 : (∑ i : Fin m, (if i ∈ S then 1 else 0)) +
            (∑ i : Fin m, (if i ∈ S then 0 else 1)) = m := by
          rw [← Finset.sum_add_distrib]
          calc ∑ i : Fin m, ((if i ∈ S then 1 else 0) + (if i ∈ S then 0 else 1))
              = ∑ _i : Fin m, 1 := Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
            _ = m := by simp
        have h2 : ∑ i : Fin m, (if i ∈ S then 1 else 0) = #S := by simp
        omega
      have hSle : #S ≤ m := by simpa using Finset.card_le_univ S
      omega
    · rw [hB_eq, Finset.sum_image (fun a _ b _ h => hginj h),
        Finset.sum_image (fun a _ b _ h => hginj h),
        Fin.sum_univ_succ, Fin.sum_univ_succ, hmB_0]
      simp only [hmB_succ]
      have hdiff_sum : ∑ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ -
          ∑ i : Fin m, g i.succ = -(∑ i ∈ S, g i.succ) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ - g i.succ =
            if i ∈ S then -g i.succ else 0 := by intro i; split_ifs <;> simp
        rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_neg_distrib]
      have hss_eq : ssum g S = ∑ i ∈ S, g i.succ - (#S : ZMod M) * g 0 := by
        unfold ssum diff
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [hss_eq]
      calc ((1 + #S : ℕ) : ZMod M) * g 0 + ∑ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ -
            (g 0 + ∑ i : Fin m, g i.succ)
          = (#S : ZMod M) * g 0 +
            (∑ i : Fin m, ((if i ∈ S then 0 else 1 : ℕ) : ZMod M) * g i.succ - ∑ i : Fin m, g i.succ) := by
            push_cast; ring
        _ = (#S : ZMod M) * g 0 + -(∑ i ∈ S, g i.succ) := by rw [hdiff_sum]
        _ = -(∑ i ∈ S, g i.succ - (#S : ZMod M) * g 0) := by ring
  have hsub_ins : insert w ((Finset.univ : Finset (Finset (Fin m))).image (fun S => -ssum g S)) ⊆
      deltaFinset B (m + 1) := Finset.insert_subset hw_in_delta hsub_neg
  have hinj_neg : Function.Injective (fun S : Finset (Fin m) => -ssum g S) :=
    neg_injective.comp (ssum_injective g hgval)
  have hcard_ins : (insert w ((Finset.univ : Finset (Finset (Fin m))).image (fun S => -ssum g S))).card =
      2 ^ m + 1 := by
    rw [Finset.card_insert_of_notMem hw_not_neg_sig,
      Finset.card_image_of_injective _ hinj_neg, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  exact hcard_ins ▸ Finset.card_le_card hsub_ins

/-- **Cross-Parity Deficit-Sum Packing Inequalities (Original Problem)**:
For any `M > 0` and any valid `A ⊆ ZMod (2 * M)` with `E = evenPart A`, `O = oddPart A`:
1. `#(deltaFinset E #E) + #(deltaFinset O #O) ≤ M + 1`.
2. For every `k ≠ 0` with `0 ≤ #E - 2k` and `0 ≤ #O + 2k`:
   `#(deltaFinset E (#E - 2k).toNat) + #(deltaFinset O (#O + 2k).toNat) ≤ M`. -/
theorem even_modulus_cross_parity_card_bounds {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A) :
    have : NeZero M := ⟨by omega⟩
    (#(deltaFinset (evenPart A) #(evenPart A)) + #(deltaFinset (oddPart A) #(oddPart A)) ≤ M + 1) ∧
    (∀ (k : ℤ), k ≠ 0 → 0 ≤ (#(evenPart A) : ℤ) - 2 * k → 0 ≤ (#(oddPart A) : ℤ) + 2 * k →
      #(deltaFinset (evenPart A) (#(evenPart A) - 2 * k).toNat) +
      #(deltaFinset (oddPart A) (#(oddPart A) + 2 * k).toNat) ≤ M) := by
  classical
  have : NeZero M := ⟨by omega⟩
  have hdisj := even_modulus_cross_parity_disjoint hM hval
  constructor
  · let S₁ := deltaFinset (evenPart A) #(evenPart A)
    let S₂ := (deltaFinset (oddPart A) #(oddPart A)).image (fun x => -x)
    have hcard2 : #S₂ = #(deltaFinset (oddPart A) #(oddPart A)) :=
      Finset.card_image_of_injective _ neg_injective
    have hinter : (S₁ ∩ S₂).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hx1 : IsAchievableDelta (evenPart A) #(evenPart A) x :=
        mem_deltaFinset_iff.mp (Finset.mem_inter.mp hx).1
      obtain ⟨x', hx', hxeq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
      have hx2 : IsAchievableDelta (oddPart A) #(oddPart A) (-x) := by
        have : -x = x' := by rw [← hxeq, neg_neg]
        rw [this]; exact mem_deltaFinset_iff.mp hx'
      have hx0 : x = 0 := hdisj.1 x hx1 hx2
      have hy1 : IsAchievableDelta (evenPart A) #(evenPart A) y :=
        mem_deltaFinset_iff.mp (Finset.mem_inter.mp hy).1
      obtain ⟨y', hy', hyeq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
      have hy2 : IsAchievableDelta (oddPart A) #(oddPart A) (-y) := by
        have : -y = y' := by rw [← hyeq, neg_neg]
        rw [this]; exact mem_deltaFinset_iff.mp hy'
      have hy0 : y = 0 := hdisj.1 y hy1 hy2
      rw [hx0, hy0]
    have hu := Finset.card_union_add_card_inter S₁ S₂
    have hle : (S₁ ∪ S₂).card ≤ M := by
      simpa [ZMod.card] using Finset.card_le_univ (S₁ ∪ S₂)
    change #S₁ + #(deltaFinset (oddPart A) #(oddPart A)) ≤ M + 1
    omega
  · intro k hk hEge hOge
    let S₁ := deltaFinset (evenPart A) (#(evenPart A) - 2 * k).toNat
    let S₂ := (deltaFinset (oddPart A) (#(oddPart A) + 2 * k).toNat).image (fun x => -x - (k : ZMod M))
    have hinj_shift : Function.Injective (fun x : ZMod M => -x - (k : ZMod M)) := fun a b h => by
      have : -a = -b := sub_left_inj.mp h
      exact neg_injective this
    have hcard2 : #S₂ = #(deltaFinset (oddPart A) (#(oddPart A) + 2 * k).toNat) :=
      Finset.card_image_of_injective _ hinj_shift
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro δ hδ1 hδ2
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hδ2
      have h1 : IsAchievableDelta (evenPart A) (#(evenPart A) - 2 * k).toNat (-x - (k : ZMod M)) :=
        mem_deltaFinset_iff.mp hδ1
      have h2 : IsAchievableDelta (oddPart A) (#(oddPart A) + 2 * k).toNat (-(-x - (k : ZMod M)) - (k : ZMod M)) := by
        have : -(-x - (k : ZMod M)) - (k : ZMod M) = x := by ring
        rw [this]; exact mem_deltaFinset_iff.mp hx
      exact hdisj.2 k hk hEge hOge (-x - (k : ZMod M)) ⟨h1, h2⟩
    have hle : (S₁ ∪ S₂).card ≤ M := by
      simpa [ZMod.card] using Finset.card_le_univ (S₁ ∪ S₂)
    rw [Finset.card_union_of_disjoint hdisj12, hcard2] at hle
    exact hle

/-- **Balanced-Parity Exponential-Sum Bound (Original Problem)**:
For any `M > 0` and any valid `A ⊆ ZMod (2 * M)` with balanced parity
`#(evenPart A) ≥ 3` and `#(oddPart A) ≥ 3`:
`2^(#E - 1) + 2^(#O - 1) + 1 ≤ M` (equivalently `2^#E + 2^#O + 2 ≤ 2 * M`). -/
theorem even_modulus_balanced_two_pow_sum_bound {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A)
    (ha : 3 ≤ #(evenPart A)) (hb : 3 ≤ #(oddPart A)) :
    2 ^ (#(evenPart A) - 1) + 2 ^ (#(oddPart A) - 1) + 1 ≤ M ∧
    2 ^ #(evenPart A) + 2 ^ #(oddPart A) + 2 ≤ 2 * M := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨_, hvE, hvO⟩ := even_modulus_valid_parity_decomposition hM hval
  have hE := valid_delta_card_ge_two_pow_pred_add_one hM ha rfl hvE
  have hO := valid_delta_card_ge_two_pow_pred_add_one hM hb rfl hvO
  have hpack := (even_modulus_cross_parity_card_bounds hM hval).1
  have h1 : 2 ^ (#(evenPart A) - 1) + 2 ^ (#(oddPart A) - 1) + 1 ≤ M := by omega
  have hpowE : 2 ^ #(evenPart A) = 2 * 2 ^ (#(evenPart A) - 1) := by
    calc 2 ^ #(evenPart A) = 2 ^ ((#(evenPart A) - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (#(evenPart A) - 1) := by rw [pow_succ]; ring
  have hpowO : 2 ^ #(oddPart A) = 2 * 2 ^ (#(oddPart A) - 1) := by
    calc 2 ^ #(oddPart A) = 2 ^ ((#(oddPart A) - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (#(oddPart A) - 1) := by rw [pow_succ]; ring
  exact ⟨h1, by omega⟩

end DeltaCardinalityBounds

section BinomialCrossParityBound

/-- **Cross-Parity Binomial Lower Bound (Original Problem)**:
Purely from `even_modulus_balanced_layer_inj` (without Bollobás or Fourier), every valid
`n`-subset `A ⊆ ZMod (2 * M)` satisfies `Nat.choose n r ≤ 2 * M` for all `0 ≤ r ≤ n`
(in particular `Nat.choose n (n / 2) ≤ 2 * M`). -/
theorem even_modulus_balanced_binom_bound {n M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hcard : #A = n) (hval : IsValidMod A) (r : ℕ) :
    Nat.choose n r ≤ 2 * M := by
  classical
  have : NeZero M := ⟨by omega⟩
  set E := evenPart A
  set O := oddPart A
  have hEO : #E + #O = n := by
    have := (even_modulus_valid_parity_decomposition hM hval).1
    dsimp only [E, O]; omega
  -- Pairs `(S, T) ∈ E.powerset ×ˢ O.powerset` with `#S + (#O - #T) = r` (equiv. `#S - #T = r - #O`).
  set AllPairs := (E.powerset ×ˢ O.powerset).filter fun ST => ST.1.card + (#O - ST.2.card) = r
  have hpart : ∀ p : ℕ, p < 2 →
      (AllPairs.filter fun ST => ST.1.card % 2 = p).card ≤ M := by
    intro p hp
    let φ : Finset (ZMod M) × Finset (ZMod M) → ZMod M := fun ST =>
      ∑ e ∈ ST.1, e - ∑ o ∈ ST.2, o - (((((ST.1.card : ℤ) - (p : ℤ)) / 2 : ℤ)) : ZMod M)
    have hinj : Set.InjOn φ (AllPairs.filter fun ST => ST.1.card % 2 = p) := by
      intro ST₁ h1 ST₂ h2 heq
      have h1a := Finset.mem_filter.mp h1
      have h2a := Finset.mem_filter.mp h2
      have h1b := Finset.mem_filter.mp h1a.1
      have h2b := Finset.mem_filter.mp h2a.1
      have h1m := Finset.mem_product.mp h1b.1
      have h2m := Finset.mem_product.mp h2b.1
      have hS₁E : ST₁.1 ⊆ E := Finset.mem_powerset.mp h1m.1
      have hT₁O : ST₁.2 ⊆ O := Finset.mem_powerset.mp h1m.2
      have hS₂E : ST₂.1 ⊆ E := Finset.mem_powerset.mp h2m.1
      have hT₂O : ST₂.2 ⊆ O := Finset.mem_powerset.mp h2m.2
      have hT₁le : ST₁.2.card ≤ #O := Finset.card_le_card hT₁O
      have hT₂le : ST₂.2.card ≤ #O := Finset.card_le_card hT₂O
      have hres := even_modulus_balanced_layer_inj hM hval ((r : ℤ) - (#O : ℤ)) p hp
        hS₁E hS₂E hT₁O hT₂O (by omega) (by omega) h1a.2 h2a.2 heq
      exact Prod.ext hres.1 hres.2
    have hle := Finset.card_le_univ ((AllPairs.filter fun ST => ST.1.card % 2 = p).image φ)
    rw [Finset.card_image_of_injOn hinj] at hle
    simpa [ZMod.card] using hle
  have hsplit : AllPairs.card =
      (AllPairs.filter fun ST => ST.1.card % 2 = 0).card +
      (AllPairs.filter fun ST => ST.1.card % 2 = 1).card := by
    have h1 := Finset.sum_filter_add_sum_filter_not AllPairs (fun ST => ST.1.card % 2 = 0) (fun _ => (1 : ℕ))
    have h2 : AllPairs.filter (fun ST => ¬ ST.1.card % 2 = 0) = AllPairs.filter (fun ST => ST.1.card % 2 = 1) := by
      ext ST; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, hp⟩ <;> exact ⟨h, by omega⟩
    rw [h2] at h1
    simpa using h1.symm
  -- Biject `AllPairs` with `(E.powerset ×ˢ O.powerset).filter (fun ST => ST.1.card + ST.2.card = r)`
  -- via `(S, T) ↦ (S, O \ T)`, whose cardinality is `∑ s ∈ range (r+1), C(#E, s) * C(#O, r - s) = C(n, r)`!
  have hcard_all : AllPairs.card = Nat.choose n r := by
    let flip : Finset (ZMod M) × Finset (ZMod M) → Finset (ZMod M) × Finset (ZMod M) :=
      fun ST => (ST.1, O \ ST.2)
    set SumPairs := (E.powerset ×ˢ O.powerset).filter fun ST => ST.1.card + ST.2.card = r
    have hbij : AllPairs.card = SumPairs.card := by
      refine Finset.card_bij (fun ST _ => flip ST) ?_ ?_ ?_
      · intro ST hST
        have hST' := Finset.mem_filter.mp hST
        have hm := Finset.mem_product.mp hST'.1
        have hTO : ST.2 ⊆ O := Finset.mem_powerset.mp hm.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1, Finset.mem_powerset.mpr Finset.sdiff_subset⟩, ?_⟩
        dsimp only [flip]
        rw [Finset.card_sdiff_of_subset hTO]
        exact hST'.2
      · intro ST₁ h1 ST₂ h2 heq
        have h1O : ST₁.2 ⊆ O := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).2
        have h2O : ST₂.2 ⊆ O := Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).2
        dsimp only [flip] at heq
        obtain ⟨hf1, hf2⟩ := Prod.mk.inj heq
        have hT : ST₁.2 = ST₂.2 := by
          rw [← Finset.sdiff_sdiff_eq_self h1O, ← Finset.sdiff_sdiff_eq_self h2O, hf2]
        exact Prod.ext hf1 hT
      · intro ST hST
        have hST' := Finset.mem_filter.mp hST
        have hm := Finset.mem_product.mp hST'.1
        have hTO : ST.2 ⊆ O := Finset.mem_powerset.mp hm.2
        refine ⟨(ST.1, O \ ST.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm.1,
          Finset.mem_powerset.mpr Finset.sdiff_subset⟩, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset hTO, Nat.sub_sub_self (Finset.card_le_card hTO)]
          exact hST'.2
        · dsimp only [flip]; rw [Finset.sdiff_sdiff_eq_self hTO]
    rw [hbij]
    -- Count `SumPairs` by summing over `k = ST.1.card ∈ Finset.range (r + 1)`
    have hsum : SumPairs.card = ∑ k ∈ Finset.range (r + 1), Nat.choose #E k * Nat.choose #O (r - k) := by
      have hdecomp : SumPairs = (Finset.range (r + 1)).biUnion fun k =>
          (E.powersetCard k) ×ˢ (O.powersetCard (r - k)) := by
        ext ST
        simp only [SumPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset,
          Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hSE, hTO⟩, hsum_r⟩
          exact ⟨ST.1.card, by omega, ⟨hSE, rfl⟩, ⟨hTO, by omega⟩⟩
        · rintro ⟨k, hk, ⟨hSE, hkc⟩, ⟨hTO, hrc⟩⟩
          exact ⟨⟨hSE, hTO⟩, by omega⟩
      rw [hdecomp, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ST h1 h2
        have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h1).1).2
        have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_product.mp h2).1).2
        exact hne (hc1.symm.trans hc2)
    rw [hsum, ← hEO, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose #E i * Nat.choose #O j) r]
  have h0 := hpart 0 (by decide)
  have h1 := hpart 1 (by decide)
  omega

/-- Corollary: `Nat.choose n (n / 2) ≤ 2 * M` for every valid `n`-subset of `ZMod (2 * M)`. -/
theorem even_modulus_balanced_central_binom_bound {n M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hcard : #A = n) (hval : IsValidMod A) :
    Nat.choose n (n / 2) ≤ 2 * M :=
  even_modulus_balanced_binom_bound hM hcard hval (n / 2)

end BinomialCrossParityBound

section TypeAHalfTurnBollobas

variable {m M : ℕ}

/-- Half-turn collision set in `Σ(g)` for `g : Fin (m + 1) → ZMod (2 * M)`:
`ℋ(g) = {S ⊆ Fin m : ∃ T, ssum g S + M = ssum g T}`. -/
def HalfTurnHitSubsets (g : Fin (m + 1) → ZMod (2 * M)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S => ∃ T : Finset (Fin m), ssum g S + (M : ZMod (2 * M)) = ssum g T

/-- Disjoint half-turn difference pairs at layer `d = |A| - |B|`:
`ℱ_M(g, d) = {(A, B) : Disjoint A B, ssum g A - ssum g B = M, |A| - |B| = d}`. -/
def HalfTurnDiffPairs (g : Fin (m + 1) → ZMod (2 * M)) (d : ℤ) :
    Finset (Finset (Fin m) × Finset (Fin m)) :=
  (Finset.univ ×ˢ Finset.univ).filter fun p =>
    Disjoint p.1 p.2 ∧
    ssum g p.1 - ssum g p.2 = (M : ZMod (2 * M)) ∧
    (p.1.card : ℤ) - (p.2.card : ℤ) = d

private lemma two_mul_eq_iff_sub_eq_M {M : ℕ} (hM : 0 < M) (x y : ZMod (2 * M)) :
    2 • x = 2 • y ↔ x = y ∨ x + (M : ZMod (2 * M)) = y := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have h2M_zero : (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := by
    have h := ZMod.natCast_self (2 * M)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h; exact h
  constructor
  · intro h2
    have hdiff0 : (2 : ZMod (2 * M)) * (y - x) = 0 := by
      have : (2 : ZMod (2 * M)) * x = (2 : ZMod (2 * M)) * y := by simpa [two_nsmul, two_mul] using h2
      linear_combination -this
    have hdvd : (2 * M) ∣ 2 * (y - x).val := by
      apply (ZMod.natCast_eq_zero_iff (2 * (y - x).val) (2 * M)).mp
      push_cast; rw [ZMod.natCast_zmod_val]; exact hdiff0
    obtain ⟨q, hq⟩ := hdvd
    have hlt := ZMod.val_lt (y - x)
    have hq_lt : q < 2 := by nlinarith
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left
      have hv0 : (y - x).val = 0 := by omega
      have h0 : y - x = 0 := by rw [← ZMod.natCast_zmod_val (y - x), hv0]; simp
      exact (sub_eq_zero.mp h0).symm
    · right
      have hvM : (y - x).val = M := by omega
      have hMeq : y - x = (M : ZMod (2 * M)) := by rw [← ZMod.natCast_zmod_val (y - x), hvM]
      linear_combination -hMeq
  · rintro (rfl | h)
    · rfl
    · rw [← h, smul_add, two_nsmul, two_nsmul]; linear_combination -h2M_zero

/-- **Exact Doubling–Half-Turn Identity (`2 * |2 • Σ| + |ℋ| = 2^(m + 1)`)**:
For any `M > 0` and any valid tuple `g : Fin (m + 1) → ZMod (2 * M)`:
`2 * (Finset.univ.image (fun S => 2 • ssum g S)).card + (HalfTurnHitSubsets g).card = 2 ^ (m + 1)`,
and consequently `2 ^ (m + 1) ≤ 2 * M + (HalfTurnHitSubsets g).card`. -/
theorem even_modulus_two_sigma_card_identity (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g) :
    2 * ((Finset.univ : Finset (Finset (Fin m))).image (fun S => 2 • ssum g S)).card +
      (HalfTurnHitSubsets g).card = 2 ^ (m + 1) ∧
    2 ^ (m + 1) ≤ 2 * M + (HalfTurnHitSubsets g).card := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  set Img := (Finset.univ : Finset (Finset (Fin m))).image (fun S => 2 • ssum g S)
  set H := HalfTurnHitSubsets g
  have hM_ne : (M : ZMod (2 * M)) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff M (2 * M)).mp h0
    have := Nat.le_of_dvd hM hdvd
    omega
  -- Every fiber of `S ↦ 2 • ssum g S` on `Img` has size `2` if its elements are in `H`, else `1`.
  let isHit : ZMod (2 * M) → Prop := fun y => ∃ S : Finset (Fin m), 2 • ssum g S = y ∧ S ∈ H
  have hfib : ∀ y ∈ Img,
      (Finset.univ.filter fun S : Finset (Fin m) => 2 • ssum g S = y).card +
      (if isHit y then 0 else 1) = 2 := by
    intro y hy
    obtain ⟨S₀, _, rfl⟩ := Finset.mem_image.mp hy
    by_cases hS₀H : S₀ ∈ H
    · have hex : isHit (2 • ssum g S₀) := ⟨S₀, rfl, hS₀H⟩
      simp only [hex, ↓reduceIte, add_zero]
      obtain ⟨T₀, hT₀⟩ := (Finset.mem_filter.mp hS₀H).2
      have hne : S₀ ≠ T₀ := by
        intro hEq; subst hEq; exact hM_ne (by linear_combination hT₀)
      have hset : (Finset.univ.filter fun S : Finset (Fin m) => 2 • ssum g S = 2 • ssum g S₀) = {S₀, T₀} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [two_mul_eq_iff_sub_eq_M hM]
        constructor
        · rintro (h | h)
          · exact Or.inl (ssum_injective g hg h)
          · right
            have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
              have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
              push_cast at this; linear_combination this
            have hss : ssum g S = ssum g T₀ := by linear_combination h + hT₀ - hM2
            exact ssum_injective g hg hss
        · rintro (rfl | rfl)
          · exact Or.inl rfl
          · right
            have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
              have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
              push_cast at this; linear_combination this
            linear_combination -hT₀ + hM2
      rw [hset, Finset.card_pair hne]
    · have hnot : ¬ isHit (2 • ssum g S₀) := by
        rintro ⟨S, h2, hSH⟩
        rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp h2 with h | h
        · exact hS₀H (ssum_injective g hg h ▸ hSH)
        · have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
            have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
            push_cast at this; linear_combination this
          exact hS₀H (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, S, by linear_combination -h + hM2⟩)
      simp only [hnot, ↓reduceIte]
      have hset : (Finset.univ.filter fun S : Finset (Fin m) => 2 • ssum g S = 2 • ssum g S₀) = {S₀} := by
        ext S
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [two_mul_eq_iff_sub_eq_M hM]
        constructor
        · rintro (h | h)
          · exact ssum_injective g hg h
          · exfalso
            have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
              have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
              push_cast at this; linear_combination this
            exact hS₀H (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, S, by linear_combination -h + hM2⟩)
        · rintro rfl; exact Or.inl rfl
      rw [hset, Finset.card_singleton]
  -- Count `Finset.univ \ H` by bijecting with non-H elements of `Img`!
  have hsum_all : ∑ y ∈ Img, (Finset.univ.filter fun S : Finset (Fin m) => 2 • ssum g S = y).card = 2 ^ m := by
    rw [← Finset.card_eq_sum_card_image (fun S : Finset (Fin m) => 2 • ssum g S) Finset.univ]
    simp
  have hsum_nonH : ∑ y ∈ Img, (if isHit y then 0 else 1) = 2 ^ m - H.card := by
    have hcomp : (Finset.univ \ H).card = 2 ^ m - H.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_finset,
        Fintype.card_fin]
    rw [← hcomp]
    have hfilt : ∑ y ∈ Img, (if isHit y then 0 else 1) = (Img.filter fun y => ¬ isHit y).card := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
    rw [hfilt]
    symm
    refine Finset.card_bij (fun S _ => 2 • ssum g S) ?_ ?_ ?_
    · intro S hS
      have hSnot : S ∉ H := (Finset.mem_sdiff.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, Finset.mem_univ S, rfl⟩, ?_⟩
      rintro ⟨S', h2, hS'H⟩
      rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp h2 with h | h
      · exact hSnot (ssum_injective g hg h ▸ hS'H)
      · have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
          have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
          push_cast at this; linear_combination this
        exact hSnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, S', by linear_combination -h + hM2⟩)
    · intro S₁ h1 S₂ h2 heq
      rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp heq with h | h
      · exact ssum_injective g hg h
      · exfalso; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ S₁, S₂, h⟩)
    · intro y hy
      obtain ⟨hyImg, hnot⟩ := Finset.mem_filter.mp hy
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hyImg
      exact ⟨S, Finset.mem_sdiff.mpr ⟨Finset.mem_univ S, fun hSH => hnot ⟨S, rfl, hSH⟩⟩, rfl⟩
  have hsum_two : ∑ y ∈ Img, ((Finset.univ.filter fun S : Finset (Fin m) => 2 • ssum g S = y).card +
      (if isHit y then 0 else 1)) = 2 * Img.card := by
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, hsum_all, hsum_nonH] at hsum_two
  have hHle : H.card ≤ 2 ^ m := by
    have := Finset.card_le_univ H; simpa using this
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hid : 2 * Img.card + H.card = 2 ^ (m + 1) := by omega
  -- Finally, `Img ⊆ {x : ZMod (2 * M) | x.val % 2 = 0}` which has size `M`!
  have hImg_le_M : Img.card ≤ M := by
    have hsub : Img ⊆ (Finset.range M).image (fun k : ℕ => ((2 * k : ℕ) : ZMod (2 * M))) := by
      intro y hy
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hy
      have h2v : (2 • ssum g S).val % 2 = 0 := by
        have hcast : 2 • ssum g S = ((2 * (ssum g S).val : ℕ) : ZMod (2 * M)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, two_nsmul]; ring
        rw [hcast, ZMod.val_natCast]
        have hmod : (2 * (ssum g S).val) % (2 * M) = 2 * ((ssum g S).val % M) :=
          Nat.mul_mod_mul_left 2 (ssum g S).val M
        omega
      have hlt : (2 • ssum g S).val / 2 < M := by have := ZMod.val_lt (2 • ssum g S); omega
      refine Finset.mem_image.mpr ⟨(2 • ssum g S).val / 2, Finset.mem_range.mpr hlt, ?_⟩
      have h2 : 2 * ((2 • ssum g S).val / 2) = (2 • ssum g S).val := by omega
      rw [h2, ZMod.natCast_zmod_val]
    calc Img.card ≤ ((Finset.range M).image (fun k : ℕ => ((2 * k : ℕ) : ZMod (2 * M)))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range M).card := Finset.card_image_le
      _ = M := Finset.card_range M
  exact ⟨hid, by omega⟩

/-- Under `NoTwoTorsionDiff` (Type-A), every half-turn difference pair `(A, B) ∈ HalfTurnDiffPairs g d`
has `|A| + |B| ≥ 2`, and on layer `d = 0` has `|A| = |B| ≥ 2` (no `(1, 1)` pairs). -/
theorem even_modulus_typeA_halfturn_card_ge_two (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M))
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (d : ℤ) {p : Finset (Fin m) × Finset (Fin m)} (hp : p ∈ HalfTurnDiffPairs g d) :
    2 ≤ p.1.card + p.2.card ∧ (d = 0 → 2 ≤ p.1.card ∧ p.1.card = p.2.card) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hM_ne : (M : ZMod (2 * M)) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff M (2 * M)).mp h0); omega
  have h2M : (2 : ZMod (2 * M)) * (M : ZMod (2 * M)) = 0 := by
    have h := ZMod.natCast_self (2 * M)
    rw [Nat.cast_mul, Nat.cast_ofNat] at h; exact h
  have ⟨hdisj, heq, hdiff⟩ := (Finset.mem_filter.mp hp).2
  have hge2 : 2 ≤ p.1.card + p.2.card := by
    by_contra hlt
    have hcases : (p.1.card = 0 ∧ p.2.card = 0) ∨ (p.1.card = 1 ∧ p.2.card = 0) ∨
        (p.1.card = 0 ∧ p.2.card = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Finset.card_eq_zero.mp h1, Finset.card_eq_zero.mp h2] at heq
      simp [ssum] at heq; exact hM_ne heq.symm
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
      rw [hi, Finset.card_eq_zero.mp h2] at heq
      simp only [ssum, Finset.sum_singleton, Finset.sum_empty, sub_zero] at heq
      have h2i : 2 • diff g i = 0 := by rw [heq, two_nsmul, ← two_mul]; exact h2M
      exact hno2 i.succ 0 (Fin.succ_ne_zero i) h2i
    · obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h2
      rw [Finset.card_eq_zero.mp h1, hi] at heq
      simp only [ssum, Finset.sum_singleton, Finset.sum_empty, zero_sub] at heq
      have h2i : 2 • diff g i = 0 := by
        have : diff g i = -(M : ZMod (2 * M)) := by linear_combination -heq
        rw [this, two_nsmul, ← two_mul]; linear_combination -h2M
      exact hno2 i.succ 0 (Fin.succ_ne_zero i) h2i
  refine ⟨hge2, fun hd0 => ?_⟩
  subst hd0
  have heqc : p.1.card = p.2.card := by omega
  refine ⟨?_, heqc⟩
  by_contra hlt2
  have h1 : p.1.card = 1 := by omega
  have h2 : p.2.card = 1 := by omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h2
  have huv : u ≠ v := fun h =>
    Finset.disjoint_left.mp hdisj (hu ▸ Finset.mem_singleton_self u) (hv ▸ h ▸ Finset.mem_singleton_self u)
  rw [hu, hv, ssum, ssum, Finset.sum_singleton, Finset.sum_singleton] at heq
  have h2uv : 2 • (g u.succ - g v.succ) = 0 := by
    have hsub : g u.succ - g v.succ = diff g u - diff g v := by unfold diff; abel
    rw [hsub, heq, two_nsmul, ← two_mul]; exact h2M
  exact hno2 u.succ v.succ (Fin.succ_injective _ |>.ne huv) h2uv

/-- **Two-Layer Half-Turn Bollobás Theorem**:
For any `M > 0`, any valid tuple `g : Fin (m + 1) → ZMod (2 * M)`, and any `d : ℤ`,
`HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1)` is a symmetric Bollobás two-family:
`∑ p ∈ HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1), 1 / C(|p.1| + |p.2|, |p.1|) ≤ 1`. -/
theorem even_modulus_typeA_halfturn_two_layer_bollobas (_hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g) (d : ℤ) :
    ∑ p ∈ HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1),
      (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 1 := by
  classical
  set ℱ := HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1)
  refine bollobas_two_families m (Finset.univ : Finset (Fin m)) (by simp) ℱ
    (fun p hp => by
      refine ⟨Finset.subset_univ _, Finset.subset_univ _, ?_⟩
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2.1)
    (fun p hp q hq hne => ?_)
  -- Prove `¬ Disjoint p.1 q.2`!
  intro hdisj12
  have hmem : ∀ r ∈ ℱ, Disjoint r.1 r.2 ∧ ssum g r.1 - ssum g r.2 = (M : ZMod (2 * M)) ∧
      ((r.1.card : ℤ) - (r.2.card : ℤ) = d ∨ (r.1.card : ℤ) - (r.2.card : ℤ) = d + 1) := by
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · have h' := (Finset.mem_filter.mp h).2; exact ⟨h'.1, h'.2.1, Or.inl h'.2.2⟩
    · have h' := (Finset.mem_filter.mp h).2; exact ⟨h'.1, h'.2.1, Or.inr h'.2.2⟩
  obtain ⟨hpD, hpEq, hpL⟩ := hmem p hp
  obtain ⟨hqD, hqEq, hqL⟩ := hmem q hq
  -- From `ssum g p.1 - ssum g p.2 = M = ssum g q.1 - ssum g q.2`, we get
  -- `ssum g q.1 + ssum g p.2 - ssum g p.1 - ssum g q.2 = 0`!
  let v : Fin m → ℤ := fun x =>
    (if x ∈ q.1 then 1 else 0) + (if x ∈ p.2 then 1 else 0) -
    (if x ∈ p.1 then 1 else 0) - (if x ∈ q.2 then 1 else 0)
  have hv_ge : ∀ x, -1 ≤ v x := by
    intro x
    dsimp only [v]
    by_cases hx1 : x ∈ p.1
    · have hnot2 : x ∉ q.2 := Finset.disjoint_left.mp hdisj12 hx1
      simp only [hx1, hnot2, ↓reduceIte]; split_ifs <;> omega
    · simp only [hx1, ↓reduceIte]; split_ifs <;> omega
  have hv_sum : ∑ x : Fin m, v x ≤ 1 := by
    have hcalc : ∑ x : Fin m, v x = (q.1.card : ℤ) + (p.2.card : ℤ) - (p.1.card : ℤ) - (q.2.card : ℤ) := by
      simp only [v, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    omega
  have hv_val : ∑ x : Fin m, v x • diff g x = 0 := by
    have hcalc : ∑ x : Fin m, v x • diff g x = ssum g q.1 + ssum g p.2 - ssum g p.1 - ssum g q.2 := by
      simp only [v, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, one_zsmul, Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    rw [hcalc]
    linear_combination hqEq - hpEq
  have hv0 := no_valid_relation g hg v hv_ge hv_sum hv_val
  -- From `v x = 0` for all `x`, deduce `p.1 = q.1` and `p.2 = q.2`!
  apply hne
  apply Prod.ext
  · ext x
    have hx := hv0 x; dsimp only [v] at hx
    constructor
    · intro hxp1
      have hxp2 : x ∉ p.2 := Finset.disjoint_left.mp hpD hxp1
      have hxq2 : x ∉ q.2 := Finset.disjoint_left.mp hdisj12 hxp1
      by_contra hnot
      simp [hxp1, hxp2, hxq2, hnot] at hx
    · intro hxq1
      have hxq2 : x ∉ q.2 := Finset.disjoint_left.mp hqD hxq1
      by_contra hnot
      simp [hxq1, hxq2, hnot] at hx
      split_ifs at hx <;> omega
  · ext x
    have hx := hv0 x; dsimp only [v] at hx
    constructor
    · intro hxp2
      have hxp1 : x ∉ p.1 := Finset.disjoint_right.mp hpD hxp2
      by_contra hnot
      simp [hxp2, hxp1, hnot] at hx
      split_ifs at hx <;> omega
    · intro hxq2
      have hxq1 : x ∉ q.1 := Finset.disjoint_right.mp hqD hxq2
      have hxp1 : x ∉ p.1 := Finset.disjoint_right.mp hdisj12 hxq2
      by_contra hnot
      simp [hxq2, hxq1, hxp1, hnot] at hx

private lemma choose_even_le_three_eighths_aux : ∀ s : ℕ, 2 ≤ s → 8 * Nat.choose (2 * s) s ≤ 3 * 2 ^ (2 * s) := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hs) with rfl | hk
    · decide
    · have hih := ih hk
      have hstep : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
        have h3 : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) := by
          rw [Nat.choose_succ_succ]
        have h4 : (k + 1) * Nat.choose (2 * k) (k + 1) = k * Nat.choose (2 * k) k := by
          have := Nat.choose_succ_right_eq (2 * k) k
          have hsub : 2 * k - k = k := by omega
          rw [hsub] at this; linarith
        have h6 : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
          have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
          have hsub : 2 * k + 1 - k = k + 1 := by omega
          rw [hsub] at this; exact this.symm
        have h2k2 : Nat.choose (2 * (k + 1)) (k + 1) = Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
        nlinarith
      have hpow : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; ring
      nlinarith

private lemma choose_odd_le_three_eighths_aux : ∀ s : ℕ, 1 ≤ s → 8 * Nat.choose (2 * s + 1) s ≤ 3 * 2 ^ (2 * s + 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs with rfl | hs2
  · decide
  · have he := choose_even_le_three_eighths_aux s hs2
    have hsym : Nat.choose (2 * s + 1) s = Nat.choose (2 * s) s + Nat.choose (2 * s) (s - 1) := by
      cases s with
      | zero => omega
      | succ t => rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
    have hle : Nat.choose (2 * s) (s - 1) ≤ Nat.choose (2 * s) s := by
      simpa [Nat.mul_div_right s (by decide : 0 < 2)] using Nat.choose_le_middle (s - 1) (2 * s)
    have hpow : 2 ^ (2 * s + 1) = 2 * 2 ^ (2 * s) := by rw [pow_succ]; ring
    omega

private lemma choose_le_three_eighths_pow_local (a b : ℕ) (hge3 : 3 ≤ a + b) :
    8 * Nat.choose (a + b) a ≤ 3 * 2 ^ (a + b) := by
  rcases Nat.even_or_odd (a + b) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have h2s : a + b = 2 * s := by omega
    rw [h2s]
    have hmax : Nat.choose (2 * s) a ≤ Nat.choose (2 * s) s := by
      simpa [Nat.mul_div_right s (by decide : 0 < 2)] using Nat.choose_le_middle a (2 * s)
    have hmid := choose_even_le_three_eighths_aux s (by omega)
    omega
  · have h2s : a + b = 2 * s + 1 := by omega
    rw [h2s]
    have hmax : Nat.choose (2 * s + 1) a ≤ Nat.choose (2 * s + 1) s := by
      simpa [show (2 * s + 1) / 2 = s by omega] using Nat.choose_le_middle a (2 * s + 1)
    have hmid := choose_odd_le_three_eighths_aux s (by omega)
    omega

/-- **Two-Layer `{0, 1}` Type-A Half-Turn Density Bound (`≤ 3/8`)**:
For any `M > 0` and any valid Type-A tuple `g : Fin (m + 1) → ZMod (2 * M)`, the combined set of
layer-`0` and layer-`1` half-turn collisions
`{S ⊆ Fin m : ∃ T, (|T| = |S| ∨ |T| = |S| + 1) ∧ ssum g S + M = ssum g T}`
has size at most `(3 / 8) * 2^m`. -/
theorem even_modulus_typeA_halfturn_two_layer_01_density (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) :
    8 * (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), (T.card = S.card ∨ T.card = S.card + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T).card ≤
    3 * 2 ^ m := by
  classical
  set H01 := Finset.univ.filter fun S : Finset (Fin m) =>
    ∃ T : Finset (Fin m), (T.card = S.card ∨ T.card = S.card + 1) ∧
      ssum g S + (M : ZMod (2 * M)) = ssum g T
  set F01 := HalfTurnDiffPairs g 0 ∪ HalfTurnDiffPairs g 1
  have hcov : H01 ⊆ F01.biUnion fun p => Finset.univ.filter fun S : Finset (Fin m) =>
      p.2 ⊆ S ∧ Disjoint p.1 S := by
    intro S hS
    obtain ⟨T, hSTc, hSTeq⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_biUnion.mpr ⟨(T \ S, S \ T), ?_, ?_⟩
    · have hdisj : Disjoint (T \ S) (S \ T) :=
        Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hss : ssum g (T \ S) - ssum g (S \ T) = (M : ZMod (2 * M)) := by
        have hT : ssum g T = ssum g (T ∩ S) + ssum g (T \ S) := by
          unfold ssum
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
            show (T ∩ S) ∪ (T \ S) = T by ext z; simp]
        have hS' : ssum g S = ssum g (T ∩ S) + ssum g (S \ T) := by
          unfold ssum
          rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
            show (S ∩ T) ∪ (S \ T) = S by ext z; simp]
        linear_combination hT.symm + hS' - hSTeq
      have h1 := Finset.card_sdiff_add_card_inter T S
      have h2 := Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm] at h2
      rcases hSTc with hEq | hSucc
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdisj, hss, ?_⟩)
        dsimp only; omega
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdisj, hss, ?_⟩)
        dsimp only; omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.sdiff_subset,
        Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 h2⟩
  have hsubcube : ∀ p ∈ F01,
      (Finset.univ.filter fun S : Finset (Fin m) => p.2 ⊆ S ∧ Disjoint p.1 S).card =
      2 ^ (m - p.1.card - p.2.card) := by
    intro p hp
    have hD : Disjoint p.1 p.2 := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2.1
    let R := Finset.univ \ (p.1 ∪ p.2)
    have hRc : R.card = m - p.1.card - p.2.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hD,
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hRc, ← Finset.card_powerset R]
    refine Finset.card_bij (fun S _ => S \ p.2) ?_ ?_ ?_
    · intro S hS
      have ⟨h2S, h1S⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powerset]
      intro z hz
      have ⟨hzS, hzp2⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
      rw [Finset.mem_union]; rintro (h1 | h2)
      · exact Finset.disjoint_left.mp h1S h1 hzS
      · exact hzp2 h2
    · intro S₁ h1 S₂ h2 heq
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h1).2.1,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h2).2.1, heq]
    · intro Q hQ
      have hQR : Q ⊆ R := Finset.mem_powerset.mp hQ
      refine ⟨Q ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
        Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun z hz1 hzQ =>
          (Finset.mem_sdiff.mp (hQR hzQ)).2 (Finset.mem_union_left _ hz1), hD⟩⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hzQ hz2 =>
        (Finset.mem_sdiff.mp (hQR hzQ)).2 (Finset.mem_union_right _ hz2))
  have hH01_le : (H01.card : ℝ) ≤ ∑ p ∈ F01, (2 : ℝ) ^ (m - p.1.card - p.2.card) := by
    have hnat : H01.card ≤ ∑ p ∈ F01, 2 ^ (m - p.1.card - p.2.card) := by
      calc H01.card ≤ (F01.biUnion fun p => Finset.univ.filter fun S : Finset (Fin m) =>
            p.2 ⊆ S ∧ Disjoint p.1 S).card := Finset.card_le_card hcov
        _ ≤ ∑ p ∈ F01, (Finset.univ.filter fun S : Finset (Fin m) => p.2 ⊆ S ∧ Disjoint p.1 S).card :=
            Finset.card_biUnion_le
        _ = ∑ p ∈ F01, 2 ^ (m - p.1.card - p.2.card) := Finset.sum_congr rfl hsubcube
    exact_mod_cast hnat
  have hbol01 : ∑ p ∈ F01, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 1 :=
    even_modulus_typeA_halfturn_two_layer_bollobas hM g hg 0
  have hsum_le : ∑ p ∈ F01, (2 : ℝ) ^ (m - p.1.card - p.2.card) ≤
      (3 / 8 : ℝ) * (2 : ℝ) ^ m * ∑ p ∈ F01, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hD : Disjoint p.1 p.2 := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have hsum_ge3 : 3 ≤ p.1.card + p.2.card := by
      rcases Finset.mem_union.mp hp with h0 | h1
      · have hge2 := (even_modulus_typeA_halfturn_card_ge_two hM g hno2 0 h0).2 rfl
        omega
      · have hge2 := (even_modulus_typeA_halfturn_card_ge_two hM g hno2 1 h1).1
        have hdiff1 := (Finset.mem_filter.mp h1).2.2.2
        omega
    have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
        3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
      exact_mod_cast choose_le_three_eighths_pow_local p.1.card p.2.card hsum_ge3
    have hpm : p.1.card + p.2.card ≤ m := by
      have hc := Finset.card_le_univ (p.1 ∪ p.2)
      rw [Finset.card_union_of_disjoint hD, Fintype.card_fin] at hc; exact hc
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card) := by
      rw [← pow_add]; congr 1; omega
    have hch_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    rw [mul_one_div, le_div_iff₀ hch_pos, hpow]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m - p.1.card - p.2.card) by positivity]
  have hR : (8 : ℝ) * (H01.card : ℝ) ≤ 3 * (2 : ℝ) ^ m := by
    have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    nlinarith
  exact_mod_cast hR

/-- **Layer-0 Type-A Half-Turn Density Bound (`≤ 3/8`)**:
Direct corollary of `even_modulus_typeA_halfturn_two_layer_01_density`. -/
theorem even_modulus_typeA_halfturn_layer0_density (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) :
    8 * (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), S.card = T.card ∧ ssum g S + (M : ZMod (2 * M)) = ssum g T).card ≤
    3 * 2 ^ m := by
  classical
  have hsub : (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), S.card = T.card ∧ ssum g S + (M : ZMod (2 * M)) = ssum g T) ⊆
    (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), (T.card = S.card ∨ T.card = S.card + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) := by
    intro S hS
    obtain ⟨T, hTc, hTeq⟩ := (Finset.mem_filter.mp hS).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ S, T, Or.inl hTc.symm, hTeq⟩
  have hle := Finset.card_le_card hsub
  have h01 := even_modulus_typeA_halfturn_two_layer_01_density hM g hg hno2
  omega

/-- **Bollobás Saturation Rigidity for `(2, 0)` Half-Turn Pairs**:
If there exists a `(2, 0)` half-turn pair `(A₀, ∅) ∈ HalfTurnDiffPairs g 2` (i.e., `|A₀| = 2`
and `ssum g A₀ = M`), then its Bollobás weight is `1 / C(2, 2) = 1`, which saturates both
`ℱ_M^(1) ∪ ℱ_M^(2)` and `ℱ_M^(2) ∪ ℱ_M^(3)`. Consequently:
1. `HalfTurnDiffPairs g 1 = ∅`,
2. `HalfTurnDiffPairs g 3 = ∅`,
3. `HalfTurnDiffPairs g 2 = {(A₀, ∅)}` (unique). -/
theorem even_modulus_typeA_halfturn_pair20_rigidity (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g)
    {A₀ : Finset (Fin m)} (hA₀ : (A₀, ∅) ∈ HalfTurnDiffPairs g 2) :
    HalfTurnDiffPairs g 1 = ∅ ∧
    HalfTurnDiffPairs g 3 = ∅ ∧
    HalfTurnDiffPairs g 2 = {(A₀, ∅)} := by
  classical
  have hwtA₀ : (1 : ℝ) / (Nat.choose (A₀.card + (∅ : Finset (Fin m)).card) A₀.card : ℝ) = 1 := by
    simp
  have hsat : ∀ d : ℤ, (A₀, ∅) ∈ HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1) →
      ∀ q ∈ HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1), q = (A₀, ∅) := by
    intro d hmem q hq
    by_contra hne
    have hbol := even_modulus_typeA_halfturn_two_layer_bollobas hM g hg d
    have hpair_sub : ({(A₀, ∅), q} : Finset _) ⊆ HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem
      · rw [Finset.mem_singleton.mp hx']; exact hq
    have hsum_ge : ∑ p ∈ ({(A₀, ∅), q} : Finset _),
        (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 1 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hpair_sub (fun _ _ _ => by positivity)) hbol
    rw [Finset.sum_pair (Ne.symm hne), hwtA₀] at hsum_ge
    have hpos : (0 : ℝ) < (1 : ℝ) / (Nat.choose (q.1.card + q.2.card) q.1.card : ℝ) := by
      have : (0 : ℝ) < (Nat.choose (q.1.card + q.2.card) q.1.card : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
      positivity
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hEq := hsat 1 (Finset.mem_union_right _ hA₀) q (Finset.mem_union_left _ hq)
    subst hEq
    have h1 := (Finset.mem_filter.mp hq).2.2.2
    have h2 := (Finset.mem_filter.mp hA₀).2.2.2
    omega
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro q hq
    have hEq := hsat 2 (Finset.mem_union_left _ hA₀) q (Finset.mem_union_right _ hq)
    subst hEq
    have h3 := (Finset.mem_filter.mp hq).2.2.2
    have h2 := (Finset.mem_filter.mp hA₀).2.2.2
    omega
  · ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq; exact hsat 2 (Finset.mem_union_left _ hA₀) q (Finset.mem_union_left _ hq)
    · rintro rfl; exact hA₀

private lemma choose_diff_two_le_quarter_aux : ∀ k : ℕ, 4 * Nat.choose (2 * k + 2) k ≤ 2 ^ (2 * k + 2) := by
  intro k
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep : (k + 1) * (k + 3) * Nat.choose (2 * (k + 1) + 2) (k + 1) =
        2 * (k + 2) * (2 * k + 3) * Nat.choose (2 * k + 2) k := by
      have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) = (k + 2) * Nat.choose (2 * k + 2) k := by
        have := Nat.choose_succ_right_eq (2 * k + 2) k
        have hsub : 2 * k + 2 - k = k + 2 := by omega
        rw [hsub] at this; linarith
      have h2 : Nat.choose (2 * k + 3) (k + 1) = Nat.choose (2 * k + 2) k + Nat.choose (2 * k + 2) (k + 1) := by
        rw [Nat.choose_succ_succ]
      have h5 : Nat.choose (2 * (k + 1) + 2) (k + 1) =
          Nat.choose (2 * k + 3) k + Nat.choose (2 * k + 3) (k + 1) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, Nat.choose_succ_succ]
      have h6 : (k + 1) * Nat.choose (2 * k + 3) (k + 1) = (k + 3) * Nat.choose (2 * k + 3) k := by
        have := Nat.choose_succ_right_eq (2 * k + 3) k
        have hsub : 2 * k + 3 - k = k + 3 := by omega
        rw [hsub] at this; linarith
      have h7 : (k + 1) * Nat.choose (2 * k + 3) (k + 1) = (2 * k + 3) * Nat.choose (2 * k + 2) k := by
        nlinarith
      calc (k + 1) * (k + 3) * Nat.choose (2 * (k + 1) + 2) (k + 1)
          = (k + 1) * ((k + 3) * Nat.choose (2 * k + 3) k) +
            (k + 3) * ((k + 1) * Nat.choose (2 * k + 3) (k + 1)) := by rw [h5]; ring
        _ = (k + 1) * ((k + 1) * Nat.choose (2 * k + 3) (k + 1)) +
            (k + 3) * ((k + 1) * Nat.choose (2 * k + 3) (k + 1)) := by rw [← h6]
        _ = 2 * (k + 2) * ((k + 1) * Nat.choose (2 * k + 3) (k + 1)) := by ring
        _ = 2 * (k + 2) * (2 * k + 3) * Nat.choose (2 * k + 2) k := by rw [h7]; ring
    have hpow : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add]; ring
    have hcoeff : 2 * (k + 2) * (2 * k + 3) ≤ 4 * ((k + 1) * (k + 3)) := by nlinarith
    have hmul : (k + 1) * (k + 3) * (4 * Nat.choose (2 * (k + 1) + 2) (k + 1)) ≤
        (k + 1) * (k + 3) * 2 ^ (2 * (k + 1) + 2) := by
      calc (k + 1) * (k + 3) * (4 * Nat.choose (2 * (k + 1) + 2) (k + 1))
          = 4 * ((k + 1) * (k + 3) * Nat.choose (2 * (k + 1) + 2) (k + 1)) := by ring
        _ = 2 * (k + 2) * (2 * k + 3) * (4 * Nat.choose (2 * k + 2) k) := by rw [hstep]; ring
        _ ≤ 4 * ((k + 1) * (k + 3)) * 2 ^ (2 * k + 2) := Nat.mul_le_mul hcoeff ih
        _ = (k + 1) * (k + 3) * 2 ^ (2 * (k + 1) + 2) := by rw [hpow]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma choose_le_of_le_half (n : ℕ) : ∀ j k : ℕ, j ≤ k → 2 * k ≤ n →
    Nat.choose n j ≤ Nat.choose n k := by
  intro j k hjk hk
  induction hjk with
  | refl => exact le_rfl
  | @step m hjm ih =>
    have h1 := ih (by omega)
    have h2 : Nat.choose n m ≤ Nat.choose n (m + 1) := by
      have heq := Nat.choose_succ_right_eq n m
      have hle : m + 1 ≤ n - m := by omega
      have hmul : Nat.choose n m * (m + 1) ≤ Nat.choose n m * (n - m) :=
        Nat.mul_le_mul_left _ hle
      rw [← heq] at hmul
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    exact le_trans h1 h2

private lemma choose_le_quarter_pow_of_diff_ge_two (a b : ℕ) (h : b + 2 ≤ a) :
    4 * Nat.choose (a + b) a ≤ 2 ^ (a + b) := by
  have hsym : Nat.choose (a + b) a = Nat.choose (a + b) b := by
    have := Nat.choose_symm (Nat.le_add_right a b)
    have hsub : a + b - a = b := by omega
    rw [hsub] at this; exact this.symm
  rw [hsym]
  rcases Nat.even_or_odd (a + b) with ⟨s, hs⟩ | ⟨s, hs⟩
  · have h2s : a + b = 2 * s := by omega
    have hs1 : 1 ≤ s := by omega
    rw [h2s]
    have hle : Nat.choose (2 * s) b ≤ Nat.choose (2 * s) (s - 1) :=
      choose_le_of_le_half (2 * s) b (s - 1) (by omega) (by omega)
    have hq := choose_diff_two_le_quarter_aux (s - 1)
    rw [show 2 * (s - 1) + 2 = 2 * s by omega] at hq
    omega
  · have h2s : a + b = 2 * s + 1 := by omega
    have hs1 : 1 ≤ s := by omega
    rw [h2s]
    have hle : Nat.choose (2 * s + 1) b ≤ Nat.choose (2 * s + 1) (s - 1) :=
      choose_le_of_le_half (2 * s + 1) b (s - 1) (by omega) (by omega)
    have hq := choose_diff_two_le_quarter_aux (s - 1)
    rw [show 2 * (s - 1) + 2 = 2 * s by omega] at hq
    have hpow : 2 ^ (2 * s + 1) = 2 * 2 ^ (2 * s) := by rw [pow_succ]; ring
    rcases eq_or_lt_of_le hs1 with rfl | hs2
    · have hb0 : b = 0 := by omega
      subst hb0; decide
    · have hpas : Nat.choose (2 * s + 1) (s - 1) =
          Nat.choose (2 * s) (s - 2) + Nat.choose (2 * s) (s - 1) := by
        obtain ⟨t, ht⟩ : ∃ t, s - 1 = t + 1 := ⟨s - 2, by omega⟩
        rw [ht, Nat.choose_succ_succ]
        have : s - 2 = t := by omega
        rw [this]
      have hmon : Nat.choose (2 * s) (s - 2) ≤ Nat.choose (2 * s) (s - 1) :=
        choose_le_of_le_half (2 * s) (s - 2) (s - 1) (by omega) (by omega)
      omega

/-- **High-Layer Two-Layer Half-Turn Density Bound (`≤ 1/4` for all `d ≥ 2`)**:
Unconditionally (even without `NoTwoTorsionDiff`), for every `M > 0`, every valid tuple
`g : Fin (m + 1) → ZMod (2 * M)`, and every `d : ℤ` with `2 ≤ d`:
`4 * |{S : ∃ T, (|T| - |S| ∈ {d, d + 1}) ∧ ssum g S + M = ssum g T}| ≤ 2^m`. -/
theorem even_modulus_halfturn_two_layer_ge2_density (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g) (d : ℤ) (hd : 2 ≤ d) :
    4 * (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = d ∨ (T.card : ℤ) - (S.card : ℤ) = d + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T).card ≤
    2 ^ m := by
  classical
  set Hd := Finset.univ.filter fun S : Finset (Fin m) =>
    ∃ T : Finset (Fin m),
      ((T.card : ℤ) - (S.card : ℤ) = d ∨ (T.card : ℤ) - (S.card : ℤ) = d + 1) ∧
      ssum g S + (M : ZMod (2 * M)) = ssum g T
  set Fd := HalfTurnDiffPairs g d ∪ HalfTurnDiffPairs g (d + 1)
  have hcov : Hd ⊆ Fd.biUnion fun p => Finset.univ.filter fun S : Finset (Fin m) =>
      p.2 ⊆ S ∧ Disjoint p.1 S := by
    intro S hS
    obtain ⟨T, hSTc, hSTeq⟩ := (Finset.mem_filter.mp hS).2
    refine Finset.mem_biUnion.mpr ⟨(T \ S, S \ T), ?_, ?_⟩
    · have hdisj : Disjoint (T \ S) (S \ T) :=
        Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hss : ssum g (T \ S) - ssum g (S \ T) = (M : ZMod (2 * M)) := by
        have hT : ssum g T = ssum g (T ∩ S) + ssum g (T \ S) := by
          unfold ssum
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
            show (T ∩ S) ∪ (T \ S) = T by ext z; simp]
        have hS' : ssum g S = ssum g (T ∩ S) + ssum g (S \ T) := by
          unfold ssum
          rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2),
            show (S ∩ T) ∪ (S \ T) = S by ext z; simp]
        linear_combination hT.symm + hS' - hSTeq
      have h1 := Finset.card_sdiff_add_card_inter T S
      have h2 := Finset.card_sdiff_add_card_inter S T
      rw [Finset.inter_comm] at h2
      rcases hSTc with hEq | hSucc
      · refine Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdisj, hss, ?_⟩)
        dsimp only; omega
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hdisj, hss, ?_⟩)
        dsimp only; omega
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, Finset.sdiff_subset,
        Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 h2⟩
  have hsubcube : ∀ p ∈ Fd,
      (Finset.univ.filter fun S : Finset (Fin m) => p.2 ⊆ S ∧ Disjoint p.1 S).card =
      2 ^ (m - p.1.card - p.2.card) := by
    intro p hp
    have hD : Disjoint p.1 p.2 := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2.1
    let R := Finset.univ \ (p.1 ∪ p.2)
    have hRc : R.card = m - p.1.card - p.2.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hD,
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [← hRc, ← Finset.card_powerset R]
    refine Finset.card_bij (fun S _ => S \ p.2) ?_ ?_ ?_
    · intro S hS
      have ⟨h2S, h1S⟩ := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powerset]
      intro z hz
      have ⟨hzS, hzp2⟩ := Finset.mem_sdiff.mp hz
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩
      rw [Finset.mem_union]; rintro (h1 | h2)
      · exact Finset.disjoint_left.mp h1S h1 hzS
      · exact hzp2 h2
    · intro S₁ h1 S₂ h2 heq
      rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h1).2.1,
          ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp h2).2.1, heq]
    · intro Q hQ
      have hQR : Q ⊆ R := Finset.mem_powerset.mp hQ
      refine ⟨Q ∪ p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right,
        Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun z hz1 hzQ =>
          (Finset.mem_sdiff.mp (hQR hzQ)).2 (Finset.mem_union_left _ hz1), hD⟩⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right (Finset.disjoint_left.mpr fun z hzQ hz2 =>
        (Finset.mem_sdiff.mp (hQR hzQ)).2 (Finset.mem_union_right _ hz2))
  have hHd_le : (Hd.card : ℝ) ≤ ∑ p ∈ Fd, (2 : ℝ) ^ (m - p.1.card - p.2.card) := by
    have hnat : Hd.card ≤ ∑ p ∈ Fd, 2 ^ (m - p.1.card - p.2.card) := by
      calc Hd.card ≤ (Fd.biUnion fun p => Finset.univ.filter fun S : Finset (Fin m) =>
            p.2 ⊆ S ∧ Disjoint p.1 S).card := Finset.card_le_card hcov
        _ ≤ ∑ p ∈ Fd, (Finset.univ.filter fun S : Finset (Fin m) => p.2 ⊆ S ∧ Disjoint p.1 S).card :=
            Finset.card_biUnion_le
        _ = ∑ p ∈ Fd, 2 ^ (m - p.1.card - p.2.card) := Finset.sum_congr rfl hsubcube
    exact_mod_cast hnat
  have hbold : ∑ p ∈ Fd, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 1 :=
    even_modulus_typeA_halfturn_two_layer_bollobas hM g hg d
  have hsum_le : ∑ p ∈ Fd, (2 : ℝ) ^ (m - p.1.card - p.2.card) ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ m * ∑ p ∈ Fd, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hD : Disjoint p.1 p.2 := by
      rcases Finset.mem_union.mp hp with h | h <;> exact (Finset.mem_filter.mp h).2.1
    have hdiff_ge2 : p.2.card + 2 ≤ p.1.card := by
      rcases Finset.mem_union.mp hp with h | h
      · have := (Finset.mem_filter.mp h).2.2.2; omega
      · have := (Finset.mem_filter.mp h).2.2.2; omega
    have hch : (4 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
        (2 : ℝ) ^ (p.1.card + p.2.card) := by
      exact_mod_cast choose_le_quarter_pow_of_diff_ge_two p.1.card p.2.card hdiff_ge2
    have hpm : p.1.card + p.2.card ≤ m := by
      have hc := Finset.card_le_univ (p.1 ∪ p.2)
      rw [Finset.card_union_of_disjoint hD, Fintype.card_fin] at hc; exact hc
    have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card) := by
      rw [← pow_add]; congr 1; omega
    have hch_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    rw [mul_one_div, le_div_iff₀ hch_pos, hpow]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m - p.1.card - p.2.card) by positivity]
  have hR : (4 : ℝ) * (Hd.card : ℝ) ≤ (2 : ℝ) ^ m := by
    have h2m : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
    nlinarith
  exact_mod_cast hR

private lemma halfturn_layer_symm_card (_hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g) (d : ℤ) :
    (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = d ∨ (T.card : ℤ) - (S.card : ℤ) = d + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T).card =
    (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = -d - 1 ∨ (T.card : ℤ) - (S.card : ℤ) = -d) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T).card := by
  classical
  have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
    have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
    push_cast at this; linear_combination this
  refine Finset.card_bij
    (fun S hS => Classical.choose (Finset.mem_filter.mp hS).2) ?_ ?_ ?_
  · intro S hS
    have hspec := Classical.choose_spec (Finset.mem_filter.mp hS).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, S, ?_, ?_⟩
    · rcases hspec.1 with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    · linear_combination -hspec.2 + hM2
  · intro S₁ h1 S₂ h2 heq
    have h1s := Classical.choose_spec (Finset.mem_filter.mp h1).2
    have h2s := Classical.choose_spec (Finset.mem_filter.mp h2).2
    have hss : ssum g S₁ = ssum g S₂ := by
      have : ssum g S₁ + (M : ZMod (2 * M)) = ssum g S₂ + (M : ZMod (2 * M)) := by
        rw [h1s.2, heq, ← h2s.2]
      linear_combination this
    exact ssum_injective g hg hss
  · intro T hT
    obtain ⟨S, hSTc, hSTeq⟩ := (Finset.mem_filter.mp hT).2
    have hSin : S ∈ Finset.univ.filter fun S' : Finset (Fin m) =>
        ∃ T' : Finset (Fin m),
          ((T'.card : ℤ) - (S'.card : ℤ) = d ∨ (T'.card : ℤ) - (S'.card : ℤ) = d + 1) ∧
          ssum g S' + (M : ZMod (2 * M)) = ssum g T' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, T, ?_, by linear_combination -hSTeq + hM2⟩
      rcases hSTc with h | h
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    refine ⟨S, hSin, ?_⟩
    have hspec := Classical.choose_spec (Finset.mem_filter.mp hSin).2
    exact ssum_injective g hg (by linear_combination -hspec.2 - hSTeq + hM2)

/-- **Two-Layer `{-1, 0}` Type-A Half-Turn Density Bound (`≤ 3/8`)**:
Symmetry counterpart to `even_modulus_typeA_halfturn_two_layer_01_density`. -/
theorem even_modulus_typeA_halfturn_two_layer_neg10_density (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) :
    8 * (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), (S.card = T.card ∨ S.card = T.card + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T).card ≤
    3 * 2 ^ m := by
  classical
  have h1 : (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), (S.card = T.card ∨ S.card = T.card + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) =
    (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = -1 ∨ (T.card : ℤ) - (S.card : ℤ) = 0) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨T, h, heq⟩ <;> exact ⟨T, by omega, heq⟩
  have h2 : (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m), (T.card = S.card ∨ T.card = S.card + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) =
    (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = 0 ∨ (T.card : ℤ) - (S.card : ℤ) = 0 + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨T, h, heq⟩ <;> exact ⟨T, by omega, heq⟩
  rw [h1]
  have hsym := halfturn_layer_symm_card hM g hg 0
  have h01 := even_modulus_typeA_halfturn_two_layer_01_density hM g hg hno2
  rw [h2] at h01
  simpa using hsym ▸ h01

/-- **Negative High-Layer Two-Layer Half-Turn Density Bound (`≤ 1/4` for all `d ≤ -3`)**:
Symmetry counterpart to `even_modulus_halfturn_two_layer_ge2_density`. -/
theorem even_modulus_halfturn_two_layer_le_neg3_density (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g) (d : ℤ) (hd : d ≤ -3) :
    4 * (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = d ∨ (T.card : ℤ) - (S.card : ℤ) = d + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T).card ≤
    2 ^ m := by
  have hsym := halfturn_layer_symm_card hM g hg (-d - 1)
  have hpos := even_modulus_halfturn_two_layer_ge2_density hM g hg (-d - 1) (by omega)
  have heq : (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = d ∨ (T.card : ℤ) - (S.card : ℤ) = d + 1) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) =
    (Finset.univ.filter fun S : Finset (Fin m) =>
      ∃ T : Finset (Fin m),
        ((T.card : ℤ) - (S.card : ℤ) = -(-d - 1) - 1 ∨ (T.card : ℤ) - (S.card : ℤ) = -(-d - 1)) ∧
        ssum g S + (M : ZMod (2 * M)) = ssum g T) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨T, h, heq⟩ <;> exact ⟨T, by omega, heq⟩
  rw [heq, ← hsym]
  exact hpos

end TypeAHalfTurnBollobas

section EvenSubgroupUnionIdentity

variable {m M : ℕ}

/-- Doubling-hit subsets `D(g) = {S ⊆ Fin m : ∃ T, 2 • ssum g S = ssum g T}`. -/
def DoublingHitSubsets (g : Fin (m + 1) → ZMod (2 * M)) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S => ∃ T : Finset (Fin m), 2 • ssum g S = ssum g T

/-- Even subset sums `Σ_even(g) = {ssum g S : (ssum g S).val % 2 = 0}`. -/
def EvenSigma (g : Fin (m + 1) → ZMod (2 * M)) : Finset (ZMod (2 * M)) :=
  (Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 0).image (ssum g)

/-- Doubled subset-sum image `2 • Σ(g) = {2 • ssum g S : S ⊆ Fin m}`. -/
def TwoSigma (g : Fin (m + 1) → ZMod (2 * M)) : Finset (ZMod (2 * M)) :=
  Finset.univ.image fun S : Finset (Fin m) => 2 • ssum g S

private lemma zmod_two_mul_add_val_mod_two (hM : 0 < M) (x y : ZMod (2 * M)) :
    (x + y).val % 2 = (x.val + y.val) % 2 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  rw [ZMod.val_add]
  exact Nat.mod_mod_of_dvd (x.val + y.val) ⟨M, rfl⟩

private lemma zmod_two_smul_val_mod_two (hM : 0 < M) (x : ZMod (2 * M)) :
    (2 • x).val % 2 = 0 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  rw [two_nsmul, zmod_two_mul_add_val_mod_two hM]
  omega

private lemma even_subgroup_card_le_M (hM : 0 < M) (X : Finset (ZMod (2 * M)))
    (hX : ∀ x ∈ X, x.val % 2 = 0) : X.card ≤ M := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hsub : X ⊆ (Finset.range M).image (fun k : ℕ => ((2 * k : ℕ) : ZMod (2 * M))) := by
    intro y hy
    have h2v := hX y hy
    have hlt : y.val / 2 < M := by have := ZMod.val_lt y; omega
    refine Finset.mem_image.mpr ⟨y.val / 2, Finset.mem_range.mpr hlt, ?_⟩
    have h2 : 2 * (y.val / 2) = y.val := by omega
    rw [h2, ZMod.natCast_zmod_val]
  calc X.card ≤ ((Finset.range M).image (fun k : ℕ => ((2 * k : ℕ) : ZMod (2 * M)))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range M).card := Finset.card_image_le
    _ = M := Finset.card_range M

/-- **Exact Parity Balance of Subset Sums in `ZMod (2 * M)`**:
Whenever `g : Fin (m + 1) → ZMod (2 * M)` has at least one odd difference `diff g i₀`,
exactly half of all subset sums are even and half are odd:
`2 * #{S : (ssum g S).val % 2 = 0} = 2^m` and `2 * #{S : (ssum g S).val % 2 = 1} = 2^m`. -/
theorem even_modulus_even_odd_subset_sum_balanced (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M))
    (hodd : ∃ i₀ : Fin m, (diff g i₀).val % 2 = 1) :
    2 * (Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 0).card = 2 ^ m ∧
    2 * (Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 1).card = 2 ^ m := by
  classical
  obtain ⟨i₀, hi₀⟩ := hodd
  set ESub := Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 0
  set OSub := Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 1
  let toggle : Finset (Fin m) → Finset (Fin m) := fun S =>
    if i₀ ∈ S then S.erase i₀ else insert i₀ S
  have hinv : ∀ S : Finset (Fin m), toggle (toggle S) = S := by
    intro S; dsimp only [toggle]
    by_cases h : i₀ ∈ S
    · simp [h, Finset.insert_erase h]
    · simp [h, Finset.erase_insert h]
  have hflip : ∀ S : Finset (Fin m), (ssum g (toggle S)).val % 2 = 1 - (ssum g S).val % 2 := by
    intro S; dsimp only [toggle]
    by_cases h : i₀ ∈ S
    · simp only [h, ↓reduceIte]
      have hsp : ssum g S = diff g i₀ + ssum g (S.erase i₀) := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ h]
      have hmod := zmod_two_mul_add_val_mod_two hM (diff g i₀) (ssum g (S.erase i₀))
      rw [← hsp] at hmod
      omega
    · simp only [h, ↓reduceIte]
      have hsp : ssum g (insert i₀ S) = diff g i₀ + ssum g S := by
        unfold ssum; rw [Finset.sum_insert h]
      have hmod := zmod_two_mul_add_val_mod_two hM (diff g i₀) (ssum g S)
      rw [← hsp] at hmod
      omega
  have heq : ESub.card = OSub.card := by
    refine Finset.card_bij (fun S _ => toggle S) ?_ ?_ ?_
    · intro S hS
      have h0 := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hflip S, h0]
    · intro S₁ _ S₂ _ h
      have := congrArg toggle h
      rwa [hinv, hinv] at this
    · intro T hT
      have h1 := (Finset.mem_filter.mp hT).2
      refine ⟨toggle T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv T⟩
      rw [hflip T, h1]
  have hsum : ESub.card + OSub.card = 2 ^ m := by
    have hdisj : Disjoint ESub OSub := by
      rw [Finset.disjoint_left]; intro S h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    have hunion : ESub ∪ OSub = Finset.univ := by
      ext S; simp only [ESub, OSub, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  omega

/-- **Exact Even-Subgroup Doubling–Half-Turn Union Identity**:
For any `M > 0` and any valid `g : Fin (m + 1) → ZMod (2 * M)` with at least one odd difference:
1. `2 * |(Σ_even) ∪ (2 • Σ)| + |D| + |D ∪ ℋ| = 3 * 2^m`,
2. `3 * 2^m ≤ 2 * M + |D| + |D ∪ ℋ|`,
3. `2^(m + 1) ≤ 2 * M + |D|`. -/
theorem even_modulus_even_union_two_sigma_identity (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g)
    (hodd : ∃ i₀ : Fin m, (diff g i₀).val % 2 = 1) :
    2 * (EvenSigma g ∪ TwoSigma g).card +
      (DoublingHitSubsets g).card +
      (DoublingHitSubsets g ∪ HalfTurnHitSubsets g).card = 3 * 2 ^ m ∧
    3 * 2 ^ m ≤ 2 * M + (DoublingHitSubsets g).card +
      (DoublingHitSubsets g ∪ HalfTurnHitSubsets g).card ∧
    2 ^ (m + 1) ≤ 2 * M + (DoublingHitSubsets g).card := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  set D := DoublingHitSubsets g
  set H := HalfTurnHitSubsets g
  set Es := EvenSigma g
  set Ts := TwoSigma g
  have hM_ne : (M : ZMod (2 * M)) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd hM ((ZMod.natCast_eq_zero_iff M (2 * M)).mp h0); omega
  have hM2 : (M : ZMod (2 * M)) + (M : ZMod (2 * M)) = 0 := by
    have : ((2 * M : ℕ) : ZMod (2 * M)) = 0 := ZMod.natCast_self (2 * M)
    push_cast at this; linear_combination this
  have hEs_card : 2 * Es.card = 2 ^ m := by
    have hinj := ssum_injective g hg
    have hc : Es.card = (Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 0).card :=
      Finset.card_image_of_injective _ hinj
    rw [hc]
    exact (even_modulus_even_odd_subset_sum_balanced hM g hodd).1
  have hTs_id : 2 * Ts.card + H.card = 2 ^ (m + 1) :=
    (even_modulus_two_sigma_card_identity hM g hg).1
  -- Identify `Es ∩ Ts = D.image (fun S => 2 • ssum g S)`.
  have hinter_eq : Es ∩ Ts = D.image (fun S => 2 • ssum g S) := by
    ext y
    simp only [Es, Ts, D, EvenSigma, TwoSigma, DoublingHitSubsets,
      Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨T, _, rfl⟩, ⟨S, hST⟩⟩
      exact ⟨S, ⟨T, hST⟩, hST⟩
    · rintro ⟨S, ⟨T, hST⟩, rfl⟩
      refine ⟨⟨T, ?_, hST.symm⟩, ⟨S, rfl⟩⟩
      rw [← hST]; exact zmod_two_smul_val_mod_two hM (ssum g S)
  -- Fiber count on `D`: `2 * #(D.image (2 • ssum g ·)) + #(D ∩ H) = 2 * #D`.
  have hinter_id : 2 * (Es ∩ Ts).card + (D ∩ H).card = 2 * D.card := by
    rw [hinter_eq]
    set I := D.image (fun S => 2 • ssum g S)
    let isHitD : ZMod (2 * M) → Prop := fun y => ∃ S ∈ D, 2 • ssum g S = y ∧ S ∈ H
    have hfib : ∀ y ∈ I,
        (D.filter fun S => 2 • ssum g S = y).card + (if isHitD y then 0 else 1) = 2 := by
      intro y hy
      obtain ⟨S₀, hS₀D, rfl⟩ := Finset.mem_image.mp hy
      by_cases hS₀H : S₀ ∈ H
      · have hex : isHitD (2 • ssum g S₀) := ⟨S₀, hS₀D, rfl, hS₀H⟩
        simp only [hex, ↓reduceIte, add_zero]
        obtain ⟨T₀, hT₀⟩ := (Finset.mem_filter.mp hS₀H).2
        have hT₀D : T₀ ∈ D := by
          obtain ⟨U, hU⟩ := (Finset.mem_filter.mp hS₀D).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ T₀, U, ?_⟩
          have h2eq : 2 • ssum g T₀ = 2 • ssum g S₀ :=
            ((two_mul_eq_iff_sub_eq_M hM (ssum g S₀) (ssum g T₀)).mpr (Or.inr hT₀)).symm
          rw [h2eq, hU]
        have hne : S₀ ≠ T₀ := by
          intro hEq; subst hEq; exact hM_ne (by linear_combination hT₀)
        have hset : (D.filter fun S => 2 • ssum g S = 2 • ssum g S₀) = {S₀, T₀} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h2⟩
            rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp h2 with h | h
            · exact Or.inl (ssum_injective g hg h)
            · exact Or.inr (ssum_injective g hg (by linear_combination h + hT₀ - hM2))
          · rintro (rfl | rfl)
            · exact ⟨hS₀D, rfl⟩
            · exact ⟨hT₀D, ((two_mul_eq_iff_sub_eq_M hM _ _).mpr (Or.inr hT₀)).symm⟩
        rw [hset, Finset.card_pair hne]
      · have hnot : ¬ isHitD (2 • ssum g S₀) := by
          rintro ⟨S, _, h2, hSH⟩
          rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp h2 with h | h
          · exact hS₀H (ssum_injective g hg h ▸ hSH)
          · exact hS₀H (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, S, by linear_combination -h + hM2⟩)
        simp only [hnot, ↓reduceIte]
        have hset : (D.filter fun S => 2 • ssum g S = 2 • ssum g S₀) = {S₀} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h2⟩
            rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp h2 with h | h
            · exact ssum_injective g hg h
            · exfalso
              exact hS₀H (Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, S, by linear_combination -h + hM2⟩)
          · rintro rfl; exact ⟨hS₀D, rfl⟩
        rw [hset, Finset.card_singleton]
    have hsum_all : ∑ y ∈ I, (D.filter fun S => 2 • ssum g S = y).card = D.card := by
      rw [← Finset.card_eq_sum_card_image (fun S => 2 • ssum g S) D]
    have hsum_nonH : ∑ y ∈ I, (if isHitD y then 0 else 1) = D.card - (D ∩ H).card := by
      have hcomp : (D \ (D ∩ H)).card = D.card - (D ∩ H).card :=
        Finset.card_sdiff_of_subset Finset.inter_subset_left
      rw [← hcomp]
      have hfilt : ∑ y ∈ I, (if isHitD y then 0 else 1) = (I.filter fun y => ¬ isHitD y).card := by
        rw [Finset.card_filter]; refine Finset.sum_congr rfl fun y _ => by split_ifs <;> rfl
      rw [hfilt]
      symm
      refine Finset.card_bij (fun S _ => 2 • ssum g S) ?_ ?_ ?_
      · intro S hS
        have hSD : S ∈ D := (Finset.mem_sdiff.mp hS).1
        have hSnotH : S ∉ H := fun hSH => (Finset.mem_sdiff.mp hS).2 (Finset.mem_inter.mpr ⟨hSD, hSH⟩)
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨S, hSD, rfl⟩, ?_⟩
        rintro ⟨S', _, h2, hS'H⟩
        rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp h2 with h | h
        · exact hSnotH (ssum_injective g hg h ▸ hS'H)
        · exact hSnotH (Finset.mem_filter.mpr ⟨Finset.mem_univ S, S', by linear_combination -h + hM2⟩)
      · intro S₁ h1 S₂ h2 heq
        have h1D : S₁ ∈ D := (Finset.mem_sdiff.mp h1).1
        have h1notH : S₁ ∉ H := fun h => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mpr ⟨h1D, h⟩)
        rcases (two_mul_eq_iff_sub_eq_M hM _ _).mp heq with h | h
        · exact ssum_injective g hg h
        · exfalso; exact h1notH (Finset.mem_filter.mpr ⟨Finset.mem_univ S₁, S₂, h⟩)
      · intro y hy
        obtain ⟨hyI, hnot⟩ := Finset.mem_filter.mp hy
        obtain ⟨S, hSD, rfl⟩ := Finset.mem_image.mp hyI
        exact ⟨S, Finset.mem_sdiff.mpr ⟨hSD, fun h => hnot ⟨S, hSD, rfl, (Finset.mem_inter.mp h).2⟩⟩, rfl⟩
    have hsum_two : ∑ y ∈ I, ((D.filter fun S => 2 • ssum g S = y).card + (if isHitD y then 0 else 1)) =
        2 * I.card := by
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [Finset.sum_add_distrib, hsum_all, hsum_nonH] at hsum_two
    have hle : (D ∩ H).card ≤ D.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hu_card := Finset.card_union_add_card_inter Es Ts
  have hDH_card := Finset.card_union_add_card_inter D H
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hid : 2 * (Es ∪ Ts).card + D.card + (D ∪ H).card = 3 * 2 ^ m := by omega
  have hU_le_M : (Es ∪ Ts).card ≤ M := by
    refine even_subgroup_card_le_M hM (Es ∪ Ts) fun x hx => ?_
    rcases Finset.mem_union.mp hx with hE | hT
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hE
      exact (Finset.mem_filter.mp hS).2
    · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
      exact zmod_two_smul_val_mod_two hM (ssum g S)
  have hDH_le : (D ∪ H).card ≤ 2 ^ m := by
    have := Finset.card_le_univ (D ∪ H); simpa using this
  exact ⟨hid, by omega, by omega⟩

/-- **Double-Weight Excess Bound for `2 • Σ \ Σ` in `ZMod (2 * M)` (All Cases)**:
For every `M > 0` and every valid tuple `g : Fin (m + 1) → ZMod (2 * M)` (with no parity
assumption):
1. Either `2^(m + 1) ≤ 2 * M` (all-even differences), or every element of `(2 • Σ) \ Σ`
   contributes weight `2` to `2 * M - 2^m`: `2^m + 2 * |(2 • Σ) \ Σ| ≤ 2 * M`.
2. Unconditionally, `2^(m + 1) ≤ 2 * M + |DoublingHitSubsets g|`. -/
theorem even_modulus_doubling_excess_double_weight (hM : 0 < M)
    (g : Fin (m + 1) → ZMod (2 * M)) (hg : ValidTuple g) :
    (2 ^ (m + 1) ≤ 2 * M ∨ 2 ^ m + 2 * (TwoSigma g \ SigmaSet g).card ≤ 2 * M) ∧
    2 ^ (m + 1) ≤ 2 * M + (DoublingHitSubsets g).card := by
  classical
  by_cases hodd : ∃ i₀ : Fin m, (diff g i₀).val % 2 = 1
  · have hres := even_modulus_even_union_two_sigma_identity hM g hg hodd
    have hEs_card : 2 * (EvenSigma g).card = 2 ^ m := by
      have hc : (EvenSigma g).card =
          (Finset.univ.filter fun S : Finset (Fin m) => (ssum g S).val % 2 = 0).card :=
        Finset.card_image_of_injective _ (ssum_injective g hg)
      rw [hc]; exact (even_modulus_even_odd_subset_sum_balanced hM g hodd).1
    have hsdiff : TwoSigma g \ SigmaSet g = TwoSigma g \ EvenSigma g := by
      ext y
      simp only [Finset.mem_sdiff, TwoSigma, SigmaSet, EvenSigma, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨S, rfl⟩, hnot⟩
        exact ⟨⟨S, rfl⟩, fun ⟨T, _, hEq⟩ => hnot ⟨T, hEq⟩⟩
      · rintro ⟨⟨S, rfl⟩, hnot⟩
        refine ⟨⟨S, rfl⟩, fun ⟨T, hEq⟩ => hnot ⟨T, ?_, hEq⟩⟩
        rw [hEq]; exact zmod_two_smul_val_mod_two hM (ssum g S)
    have hu : (EvenSigma g ∪ TwoSigma g).card =
        (EvenSigma g).card + (TwoSigma g \ EvenSigma g).card := by
      rw [← Finset.union_sdiff_self_eq_union,
        Finset.card_union_of_disjoint Finset.disjoint_sdiff]
    have hU_le_M : (EvenSigma g ∪ TwoSigma g).card ≤ M := by
      refine even_subgroup_card_le_M hM _ fun x hx => ?_
      rcases Finset.mem_union.mp hx with hE | hT
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hE
        exact (Finset.mem_filter.mp hS).2
      · obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hT
        exact zmod_two_smul_val_mod_two hM (ssum g S)
    refine ⟨Or.inr ?_, hres.2.2⟩
    rw [hsdiff]; omega
  · push Not at hodd
    have hall_even : ∀ S : Finset (Fin m), (ssum g S).val % 2 = 0 := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [ssum]
      | @insert a s ha ih =>
        have hsp : ssum g (insert a s) = diff g a + ssum g s := by
          unfold ssum; rw [Finset.sum_insert ha]
        rw [hsp, zmod_two_mul_add_val_mod_two hM]
        have ha0 : (diff g a).val % 2 = 0 := by have := hodd a; omega
        omega
    have hSig_le_M : (SigmaSet g).card ≤ M := by
      refine even_subgroup_card_le_M hM (SigmaSet g) fun x hx => ?_
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hx
      exact hall_even S
    have hSig_card : (SigmaSet g).card = 2 ^ m := by
      rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    exact ⟨Or.inl (by omega), by omega⟩

end EvenSubgroupUnionIdentity

end MinModulusGap.EvenBounds
