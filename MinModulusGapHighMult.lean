import MinModulusGap

/-!
# High-Multiplicity Disjointness Framework & Exact `(3/2)·2^(n-1)` Sharpness Ceiling

This file formalizes two foundational pillars toward pushing the lower bound for Fonollosa's
minimum modulus gap conjecture (`arXiv:2607.08366`) from `Ω(2^(n-1) / √(n-1))` to a constant
factor `(1 + c) · 2^(n-1)`:

1. **High-Multiplicity Disjointness Theorem (`highMult_disjoint_upperLayer`)**:
   For every finite abelian group `G`, every valid `(m + 1)`-tuple `g : Fin (m + 1) → G`, and
   every threshold `r : ℕ`, the upper-layer subset sums
   `UpperLayer g r = {Φ(S) : r ≤ |S|}`
   and the high-multiplicity multiset sums
   `HighMultSums g r = {∑ j, k j • a_j : ∑ k ≤ r + 1 ∧ ∃ j, 2 ≤ k j}`
   are **strictly disjoint**, yielding the unconditional packing inequality
   `|UpperLayer g r| + |HighMultSums g r| ≤ |G|`.
   In particular, the multi-direction double-shift union
   `DoubleShiftUnion g r = ⋃_{i} (2 a_i + {Φ(S) : i ∉ S, |S| + 1 ≤ r})`
   lies inside `HighMultSums g r` and is strictly disjoint from `UpperLayer g r`, giving
   `|UpperLayer g r| + |DoubleShiftUnion g r| ≤ |G|`.

2. **Exact `(3/2)·2^(n-1)` Algebraic Ceiling (`sharp_three_halves_non_elem2`)**:
   For every `n ≥ 2`, the finite abelian group `G = ZMod 3 × (Fin (n - 2) → ZMod 2)` has exact
   order `3 * 2^(n - 2) = (3/2) · 2^(n - 1)`, is **not** elementary-2 (`∃ x : G, 2 • x ≠ 0`),
   and carries an explicit `ValidTuple g : Fin n → G`. Thus `c = 1/2` is the **exact sharpest
   possible constant** for general non-elementary-2 finite abelian groups.
-/

open Finset
open scoped BigOperators

namespace MinModulusGap

section HighMultiplicityDisjointness

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Upper-layer subset sums `P_{≥ r} = {Φ(S) : r ≤ |S|}`. -/
def UpperLayer (g : Fin (m + 1) → G) (r : ℕ) : Finset G :=
  (Finset.univ.filter (fun S : Finset (Fin m) => r ≤ S.card)).image (ssum g)

/-- High-multiplicity multiset sums `M_r`: sums `∑ j, k j • diff g j` with total weight
`∑ j, k j ≤ r + 1` and at least one repeated coordinate `2 ≤ k j`. -/
def HighMultSums (g : Fin (m + 1) → G) (r : ℕ) : Finset G :=
  let coeffs : Finset (Fin m → ℕ) :=
    (Fintype.piFinset (fun _ : Fin m => Finset.range (r + 2))).filter fun k =>
      ∑ j : Fin m, k j ≤ r + 1 ∧ ∃ j : Fin m, 2 ≤ k j
  coeffs.image (fun k => ∑ j : Fin m, k j • diff g j)

/-- Multi-direction double-shift union
`U₂(r) = ⋃_{i : Fin m} {2 • diff g i + ssum g S | i ∉ S, |S| + 1 ≤ r}`. -/
def DoubleShiftUnion (g : Fin (m + 1) → G) (r : ℕ) : Finset G :=
  Finset.univ.biUnion fun i : Fin m =>
    ((HalfSubsets i).filter (fun S => S.card + 1 ≤ r)).image (fun S => 2 • diff g i + ssum g S)

omit [Fintype G] in
/-- **High-Multiplicity Disjointness Theorem**:
For any valid `(m + 1)`-tuple `g` and any `r : ℕ`, `UpperLayer g r` and `HighMultSums g r`
are strictly disjoint. -/
theorem highMult_disjoint_upperLayer (g : Fin (m + 1) → G) (hg : ValidTuple g) (r : ℕ) :
    Disjoint (UpperLayer g r) (HighMultSums g r) := by
  rw [Finset.disjoint_left]
  intro x hxU hxM
  rw [UpperLayer, Finset.mem_image] at hxU
  obtain ⟨S, hS, rfl⟩ := hxU
  have hrS : r ≤ S.card := (Finset.mem_filter.mp hS).2
  rw [HighMultSums, Finset.mem_image] at hxM
  obtain ⟨k, hk, hkeq⟩ := hxM
  have ⟨hk_sum, j₀, hj₀⟩ := (Finset.mem_filter.mp hk).2
  let d : Fin m → ℤ := fun j => (k j : ℤ) - if j ∈ S then 1 else 0
  have hd_ge : ∀ j : Fin m, (-1 : ℤ) ≤ d j := by
    intro j; dsimp [d]; split_ifs <;> omega
  have hd_sum : ∑ j : Fin m, d j ≤ 1 := by
    have h1 : ∑ j : Fin m, d j = (∑ j : Fin m, (k j : ℤ)) - (S.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib]
    have hk_sumZ : (∑ j : Fin m, (k j : ℤ)) ≤ (r : ℤ) + 1 := by
      have : ((∑ j : Fin m, k j : ℕ) : ℤ) ≤ ((r + 1 : ℕ) : ℤ) := by exact_mod_cast hk_sum
      simpa [Nat.cast_sum] using this
    omega
  have hd_rel : ∑ j : Fin m, d j • diff g j = 0 := by
    have h1 : ∑ j : Fin m, d j • diff g j =
        (∑ j : Fin m, k j • diff g j) - ssum g S := by
      simp only [d, sub_smul, Finset.sum_sub_distrib, natCast_zsmul, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_mem, Finset.univ_inter, ssum]
    rw [h1, hkeq, sub_self]
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel j₀
  dsimp [d] at hd0
  split_ifs at hd0 <;> omega

omit [Fintype G] in
/-- The multi-direction double-shift union `DoubleShiftUnion g r` is contained in
`HighMultSums g r`. -/
theorem doubleShiftUnion_subset_highMult (g : Fin (m + 1) → G) (r : ℕ) :
    DoubleShiftUnion g r ⊆ HighMultSums g r := by
  intro x hx
  rw [DoubleShiftUnion, Finset.mem_biUnion] at hx
  obtain ⟨i, _, hx_img⟩ := hx
  rw [Finset.mem_image] at hx_img
  obtain ⟨S, hS, rfl⟩ := hx_img
  rw [Finset.mem_filter] at hS
  obtain ⟨hS_half, hS_card⟩ := hS
  have hiS : i ∉ S := (Finset.mem_filter.mp hS_half).2
  let k : Fin m → ℕ := fun j => (if j = i then 2 else 0) + if j ∈ S then 1 else 0
  rw [HighMultSums, Finset.mem_image]
  refine ⟨k, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨?_, ?_, ⟨i, by simp [k]⟩⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      dsimp [k]
      by_cases hji : j = i
      · subst hji; simp [hiS]; omega
      · simp [hji]; split_ifs <;> omega
    · have hsum : ∑ j : Fin m, k j = 2 + S.card := by
        simp [k, Finset.sum_add_distrib]
      omega
  · simp only [k, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, ssum]

/-- **High-Multiplicity Packing Inequality**:
`|UpperLayer g r| + |HighMultSums g r| ≤ |G|`. -/
theorem card_upperLayer_add_highMult_le (g : Fin (m + 1) → G) (hg : ValidTuple g) (r : ℕ) :
    (UpperLayer g r).card + (HighMultSums g r).card ≤ Fintype.card G := by
  have hdisj := highMult_disjoint_upperLayer g hg r
  calc (UpperLayer g r).card + (HighMultSums g r).card
      = (UpperLayer g r ∪ HighMultSums g r).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ Fintype.card G := Finset.card_le_univ _

/-- **Double-Shift Union Packing Inequality**:
`|UpperLayer g r| + |DoubleShiftUnion g r| ≤ |G|`. -/
theorem card_upperLayer_add_doubleShiftUnion_le (g : Fin (m + 1) → G) (hg : ValidTuple g) (r : ℕ) :
    (UpperLayer g r).card + (DoubleShiftUnion g r).card ≤ Fintype.card G := by
  have hsub := doubleShiftUnion_subset_highMult g r
  have hle := card_upperLayer_add_highMult_le g hg r
  have hc := Finset.card_le_card hsub
  omega

omit [Fintype G] in
/-- Half-cube lower bound on `UpperLayer g (m / 2)`:
for every `m ≥ 1`, `2 ^ (m - 1) ≤ (UpperLayer g (m / 2)).card`. -/
theorem card_upperLayer_mid_ge_half_pow (hm : 1 ≤ m) (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    2 ^ (m - 1) ≤ (UpperLayer g (m / 2)).card := by
  classical
  have himg : (UpperLayer g (m / 2)).card =
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => m / 2 ≤ S.card)).card := by
    rw [UpperLayer, Finset.card_image_of_injective _ (ssum_injective g hg)]
  rw [himg]
  let A := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => m / 2 ≤ S.card)
  let B := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card < m / 2)
  have hpart : A.card + B.card = 2 ^ m := by
    have h1 := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Finset (Fin m))) (fun S => m / 2 ≤ S.card) (fun _ => (1 : ℕ))
    have hnot : (Finset.univ : Finset (Finset (Fin m))).filter (fun S => ¬ (m / 2 ≤ S.card)) = B := by
      ext S; simp [B, not_le]
    rw [hnot] at h1
    simpa [A, Fintype.card_finset, Fintype.card_fin] using h1
  have hBA : B.card ≤ A.card := by
    have hsub : B.image compl ⊆ A := by
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨S, hS, rfl⟩ := hT
      have hSlt : S.card < m / 2 := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcc : Sᶜ.card = m - S.card := by
        simpa [Fintype.card_fin] using Finset.card_compl S
      omega
    have hinj : Function.Injective (compl : Finset (Fin m) → Finset (Fin m)) :=
      compl_injective
    calc B.card = (B.image compl).card := (Finset.card_image_of_injective B hinj).symm
      _ ≤ A.card := Finset.card_le_card hsub
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  change 2 ^ (m - 1) ≤ A.card
  omega

/-- **Reduction to Double-Shift Union Coverage**:
For `m ≥ 1`, `2^(m - 1) + |DoubleShiftUnion g (m / 2)| ≤ |G|`.
In particular, proving `|DoubleShiftUnion g (m / 2)| ≥ (1/2 + c) · 2^m` immediately yields
`|G| ≥ (1 + c) · 2^m`. -/
theorem half_pow_add_doubleShiftUnion_le_card (hm : 1 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    2 ^ (m - 1) + (DoubleShiftUnion g (m / 2)).card ≤ Fintype.card G := by
  have h1 := card_upperLayer_mid_ge_half_pow hm g hg
  have h2 := card_upperLayer_add_doubleShiftUnion_le g hg (m / 2)
  omega

/-- The set of doubled differences `A₂ = {2 • diff g i | i : Fin m}`. -/
def DoubleDiffs (g : Fin (m + 1) → G) : Finset G :=
  Finset.univ.image (fun i : Fin m => 2 • diff g i)

/-- Lower-layer subset sums `P_{< r} = {Φ(S) : |S| + 1 ≤ r}`. -/
def LowerLayer (g : Fin (m + 1) → G) (r : ℕ) : Finset G :=
  (Finset.univ.filter (fun S : Finset (Fin m) => S.card + 1 ≤ r)).image (ssum g)

omit [Fintype G] in
/-- **Pure Sumset Containment**:
Even without the `i ∉ S` restriction, the full sumset `A₂ + P_{< r}` (where elements with
`i ∈ S` have multiplicity `k i = 3 ≥ 2` and total weight `|S| + 2 ≤ r + 1`) is contained
in `HighMultSums g r`. -/
theorem doubleDiffs_add_lowerLayer_subset_highMult (g : Fin (m + 1) → G) (r : ℕ) :
    Finset.image₂ (· + ·) (DoubleDiffs g) (LowerLayer g r) ⊆ HighMultSums g r := by
  intro x hx
  rw [Finset.mem_image₂] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rw [DoubleDiffs, Finset.mem_image] at ha
  obtain ⟨i, _, rfl⟩ := ha
  rw [LowerLayer, Finset.mem_image] at hb
  obtain ⟨S, hS, rfl⟩ := hb
  have hScard : S.card + 1 ≤ r := (Finset.mem_filter.mp hS).2
  let k : Fin m → ℕ := fun j => (if j = i then 2 else 0) + if j ∈ S then 1 else 0
  rw [HighMultSums, Finset.mem_image]
  refine ⟨k, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨?_, ?_, ⟨i, by simp [k]⟩⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      dsimp [k]
      by_cases hji : j = i
      · subst hji
        by_cases hjS : j ∈ S
        · have h1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hjS⟩
          simp [hjS]; omega
        · simp [hjS]; omega
      · simp [hji]; split_ifs <;> omega
    · have hsum : ∑ j : Fin m, k j = 2 + S.card := by
        simp [k, Finset.sum_add_distrib]
      omega
  · simp only [k, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter, ssum]

/-- **Pure Sumset Packing Inequality**:
For every valid `(m + 1)`-tuple `g` and every threshold `r`,
`|UpperLayer g r| + |A₂ + P_{< r}| ≤ |G|`. -/
theorem card_upperLayer_add_sumset_le (g : Fin (m + 1) → G) (hg : ValidTuple g) (r : ℕ) :
    (UpperLayer g r).card +
      (Finset.image₂ (· + ·) (DoubleDiffs g) (LowerLayer g r)).card ≤ Fintype.card G := by
  have hsub := doubleDiffs_add_lowerLayer_subset_highMult g r
  have hle := card_upperLayer_add_highMult_le g hg r
  have hc := Finset.card_le_card hsub
  omega

/-- **Reduction to Pure Sumset Expansion**:
For `m ≥ 1`, `2^(m - 1) + |A₂ + P_{< m / 2}| ≤ |G|`. -/
theorem half_pow_add_sumset_le_card (hm : 1 ≤ m) (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    2 ^ (m - 1) + (Finset.image₂ (· + ·) (DoubleDiffs g) (LowerLayer g (m / 2))).card ≤
      Fintype.card G := by
  have h1 := card_upperLayer_mid_ge_half_pow hm g hg
  have h2 := card_upperLayer_add_sumset_le g hg (m / 2)
  omega

omit [Fintype G] [DecidableEq G] in
/-- **Pairwise Overlap Case (1,1) Vanishing**:
In a cross-direction collision `2 • a_i + Φ(S) = 2 • a_j + Φ(T)` with `i ≠ j`, `i ∉ S`, `j ∉ T`,
we cannot simultaneously have `j ∈ S` and `i ∈ T`. -/
theorem doubleShift_overlap_no_case11 (g : Fin (m + 1) → G) (hg : ValidTuple g)
    {i j : Fin m} (hij : i ≠ j) {S T : Finset (Fin m)} (hiS : i ∉ S) (hjT : j ∉ T)
    (heq : 2 • diff g i + ssum g S = 2 • diff g j + ssum g T) :
    ¬ (j ∈ S ∧ i ∈ T) := by
  classical
  rintro ⟨hjS, hiT⟩
  have hS : ssum g S = diff g j + ssum g (S.erase j) := by
    unfold ssum; rw [← Finset.add_sum_erase _ _ hjS]
  have hT : ssum g T = diff g i + ssum g (T.erase i) := by
    unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
  rw [hS, hT, two_smul, two_smul] at heq
  have hcancel : diff g i + ssum g (S.erase j) = diff g j + ssum g (T.erase i) := by
    have h1 : (diff g i + diff g j) + (diff g i + ssum g (S.erase j)) =
        (diff g i + diff g j) + (diff g j + ssum g (T.erase i)) := by
      calc (diff g i + diff g j) + (diff g i + ssum g (S.erase j))
          = diff g i + diff g i + (diff g j + ssum g (S.erase j)) := by abel
        _ = diff g j + diff g j + (diff g i + ssum g (T.erase i)) := heq
        _ = (diff g i + diff g j) + (diff g j + ssum g (T.erase i)) := by abel
    exact add_left_cancel h1
  have hi_er : i ∉ S.erase j := fun h => hiS (Finset.mem_of_mem_erase h)
  have hj_er : j ∉ T.erase i := fun h => hjT (Finset.mem_of_mem_erase h)
  have hss : ssum g (insert i (S.erase j)) = ssum g (insert j (T.erase i)) := by
    unfold ssum
    rw [Finset.sum_insert hi_er, Finset.sum_insert hj_er]
    exact hcancel
  have hset := ssum_injective g hg hss
  have hi_in : i ∈ insert j (T.erase i) := by
    rw [← hset]; exact Finset.mem_insert_self i _
  rcases Finset.mem_insert.mp hi_in with h | h
  · exact hij h
  · exact (Finset.mem_erase.mp h).1 rfl

omit [Fintype G] [DecidableEq G] in
/-- **Pairwise Overlap Case (1,0) Level-Drop**:
In a cross-direction collision `2 • a_i + Φ(S) = 2 • a_j + Φ(T)` with `i ≠ j`, `i ∉ S`, `j ∉ T`,
`j ∈ S`, and `i ∉ T`, cardinality must drop by at least 2: `|T| + 2 ≤ |S|`. -/
theorem doubleShift_overlap_case10_level_drop (g : Fin (m + 1) → G) (hg : ValidTuple g)
    {i j : Fin m} (hij : i ≠ j) {S T : Finset (Fin m)} (hiS : i ∉ S) (hjT : j ∉ T)
    (hjS : j ∈ S) (hiT : i ∉ T)
    (heq : 2 • diff g i + ssum g S = 2 • diff g j + ssum g T) :
    T.card + 2 ≤ S.card := by
  classical
  have hS : ssum g S = diff g j + ssum g (S.erase j) := by
    unfold ssum; rw [← Finset.add_sum_erase _ _ hjS]
  rw [hS, two_smul ℕ (diff g j)] at heq
  have hcancel : 2 • diff g i + ssum g (S.erase j) = diff g j + ssum g T := by
    have h1 : diff g j + (2 • diff g i + ssum g (S.erase j)) =
        diff g j + (diff g j + ssum g T) := by
      calc diff g j + (2 • diff g i + ssum g (S.erase j))
          = 2 • diff g i + (diff g j + ssum g (S.erase j)) := by abel
        _ = diff g j + diff g j + ssum g T := heq
        _ = diff g j + (diff g j + ssum g T) := by abel
    exact add_left_cancel h1
  have hins : ssum g (insert j T) = diff g j + ssum g T := by
    unfold ssum; rw [Finset.sum_insert hjT]
  rw [← hins] at hcancel
  have hi_er : i ∉ S.erase j := fun h => hiS (Finset.mem_of_mem_erase h)
  have hi_ins : i ∉ insert j T := by
    intro h
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hij h1
    · exact hiT h2
  have hdrop := level_drop g hg i hi_er hi_ins hcancel
  rw [Finset.card_insert_of_notMem hjT, Finset.card_erase_of_mem hjS] at hdrop
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hjS⟩
  omega

/-- The `k`-fold doubled subset sums `Q_k = {2 • Φ(T) : |T| = k} ⊆ k • A₂`. -/
def DoubleSubsetSums (g : Fin (m + 1) → G) (k : ℕ) : Finset G :=
  (Finset.univ.filter (fun T : Finset (Fin m) => T.card = k)).image (fun T => 2 • ssum g T)

/-- Lower-layer subset sums up to cardinality `b`: `P_{≤ b} = {Φ(S) : |S| ≤ b}`. -/
def LowerLayerLe (g : Fin (m + 1) → G) (b : ℕ) : Finset G :=
  (Finset.univ.filter (fun S : Finset (Fin m) => S.card ≤ b)).image (ssum g)

omit [Fintype G] in
/-- **`k`-Fold Sumset Containment (`Q_k + P_{≤ b} ⊆ HighMultSums g r`)**:
For every `k ≥ 1` and `b : ℕ` with `2 * k + b ≤ r + 1`, the `k`-fold sumset
`DoubleSubsetSums g k + LowerLayerLe g b` is contained in `HighMultSums g r`. -/
theorem kFold_doubleSums_add_lowerLayer_subset_highMult (g : Fin (m + 1) → G) {k b r : ℕ}
    (hk : 1 ≤ k) (hkb : 2 * k + b ≤ r + 1) :
    Finset.image₂ (· + ·) (DoubleSubsetSums g k) (LowerLayerLe g b) ⊆ HighMultSums g r := by
  intro x hx
  rw [Finset.mem_image₂] at hx
  obtain ⟨q, hq, p, hp, rfl⟩ := hx
  rw [DoubleSubsetSums, Finset.mem_image] at hq
  obtain ⟨T, hT, rfl⟩ := hq
  have hTcard : T.card = k := (Finset.mem_filter.mp hT).2
  rw [LowerLayerLe, Finset.mem_image] at hp
  obtain ⟨S, hS, rfl⟩ := hp
  have hScard : S.card ≤ b := (Finset.mem_filter.mp hS).2
  let c : Fin m → ℕ := fun j => (if j ∈ T then 2 else 0) + if j ∈ S then 1 else 0
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j₀, hj₀⟩ := hTne
  rw [HighMultSums, Finset.mem_image]
  refine ⟨c, ?_, ?_⟩
  · refine Finset.mem_filter.mpr ⟨?_, ?_, ⟨j₀, by simp [c, hj₀]⟩⟩
    · rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      dsimp [c]
      by_cases hjT : j ∈ T
      · by_cases hjS : j ∈ S
        · have hS1 : 1 ≤ S.card := Finset.one_le_card.mpr ⟨j, hjS⟩
          simp [hjT, hjS]; omega
        · simp [hjT, hjS]; omega
      · simp [hjT]; split_ifs <;> omega
    · have hsum : ∑ j : Fin m, c j = 2 * T.card + S.card := by
        simp [c, Finset.sum_add_distrib, Finset.sum_ite_mem]; ring
      omega
  · simp only [c, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, one_smul,
      Finset.sum_ite_mem, Finset.univ_inter, ssum, Finset.smul_sum]

/-- **`k`-Fold Sumset Packing Inequality**:
For every `k ≥ 1` and `2 * k + b ≤ r + 1`,
`|UpperLayer g r| + |Q_k + P_{≤ b}| ≤ |G|`. -/
theorem card_upperLayer_add_kFold_sumset_le (g : Fin (m + 1) → G) (hg : ValidTuple g)
    {k b r : ℕ} (hk : 1 ≤ k) (hkb : 2 * k + b ≤ r + 1) :
    (UpperLayer g r).card +
      (Finset.image₂ (· + ·) (DoubleSubsetSums g k) (LowerLayerLe g b)).card ≤
      Fintype.card G := by
  have hsub := kFold_doubleSums_add_lowerLayer_subset_highMult g hk hkb
  have hle := card_upperLayer_add_highMult_le g hg r
  have hc := Finset.card_le_card hsub
  omega

/-- **Half-Cube `k`-Fold Sumset Packing Inequality**:
For `1 ≤ m`, `1 ≤ k`, and `2 * k + b ≤ m / 2 + 1`,
`2^(m - 1) + |Q_k + P_{≤ b}| ≤ |G|`. -/
theorem half_pow_add_kFold_sumset_le_card (hm : 1 ≤ m) (g : Fin (m + 1) → G) (hg : ValidTuple g)
    {k b : ℕ} (hk : 1 ≤ k) (hkb : 2 * k + b ≤ m / 2 + 1) :
    2 ^ (m - 1) +
      (Finset.image₂ (· + ·) (DoubleSubsetSums g k) (LowerLayerLe g b)).card ≤
      Fintype.card G := by
  have h1 := card_upperLayer_mid_ge_half_pow hm g hg
  have h2 := card_upperLayer_add_kFold_sumset_le g hg hk hkb
  omega

omit [DecidableEq G] in
/-- In any odd-order finite abelian group `G`, multiplication by `2` is injective. -/
private lemma two_smul_injective_of_odd_card (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun x : G => 2 • x) := by
  obtain ⟨t, ht⟩ := hodd
  intro x y hxy
  dsimp only at hxy
  have h2z : 2 • (x - y) = 0 := by rw [smul_sub, hxy, sub_self]
  have hcard0 : Fintype.card G • (x - y) = 0 := by
    obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := x - y)
    rw [hq, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
  rw [ht, add_nsmul, one_nsmul, mul_nsmul, h2z, smul_zero, zero_add] at hcard0
  exact sub_eq_zero.mp hcard0

/-- **Exact Binomial Size of `DoubleSubsetSums` in Odd-Order Groups**:
In any odd-order finite abelian group `G`, `|Q_k| = Nat.choose m k` for every `k : ℕ`. -/
theorem card_doubleSubsetSums_odd_order (hodd : Odd (Fintype.card G))
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (k : ℕ) :
    (DoubleSubsetSums g k).card = Nat.choose m k := by
  have hinj : Function.Injective (fun T : Finset (Fin m) => 2 • ssum g T) :=
    (two_smul_injective_of_odd_card hodd).comp (ssum_injective g hg)
  rw [DoubleSubsetSums, Finset.card_image_of_injective _ hinj]
  have hpc := Finset.card_powersetCard k (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at hpc
  rw [← hpc]
  congr 1
  ext T
  simp [Finset.mem_powersetCard]

omit [DecidableEq G] in
/-- **Infinite-Family Constant-Factor `(3/2)·2^(n-1)` Theorem**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
if `G` admits a 2-torsion quotient reduction `(V, h)` of length `1 ≤ t ≤ 5` with `|V| = 2^(n - t)`
and no order-2 differences in `G ⧸ V` (for instance, every valid tuple with at least `n - 5`
independent order-2 differences, or any `n ≤ 5`), then either `|G| = 2^(n - 1)` with
`∀ x : G, 2 • x = 0`, or **`3 * 2 ^ (n - 2) ≤ |G|`** (`|G| ≥ (3/2) · 2^(n - 1)`),
matching the exact algebraic ceiling of `sharp_three_halves_non_elem2`. -/
theorem two_torsion_reduced_three_halves_gap {n : ℕ} (hn : 2 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g)
    {t : ℕ} (ht1 : 1 ≤ t) (ht5 : t ≤ 5) (htn : t ≤ n)
    (V : AddSubgroup G) (h : Fin t → G ⧸ V)
    (hV_card : Nat.card V = 2 ^ (n - t))
    (hh_val : ValidTuple h)
    (hh_no2 : ∀ i j : Fin t, i ≠ j → 2 • (h i - h j) ≠ 0) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      3 * 2 ^ (n - 2) ≤ Fintype.card G := by
  classical
  have : Fintype (G ⧸ V) := Fintype.ofFinite (G ⧸ V)
  have hLag : Fintype.card G = Fintype.card (G ⧸ V) * 2 ^ (n - t) := by
    have h1 : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
      simpa [AddSubgroup.index_eq_card] using V.index_mul_card
    rw [hV_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    exact h1.symm
  by_cases hEq : Fintype.card G = 2 ^ (n - 1)
  · left
    refine ⟨hEq, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hEq ⊢
    have hbij : Function.Bijective (ssum g) :=
      (Fintype.bijective_iff_injective_and_card (ssum g)).mpr
        ⟨ssum_injective g hg, by rw [Fintype.card_finset, Fintype.card_fin, hEq]⟩
    intro x
    obtain ⟨S, rfl⟩ := hbij.surjective x
    unfold ssum
    rw [Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact diff_two_smul_eq_zero_of_card_eq g hg hEq j
  · right
    interval_cases t
    · -- `t = 1`: `|G / V| ≥ 2`, so `|G| ≥ 2 * 2^(n - 1) ≥ 3 * 2^(n - 2)`.
      have hq_ge2 : 2 ≤ Fintype.card (G ⧸ V) := by
        have hpos : 0 < Fintype.card (G ⧸ V) := Fintype.card_pos
        by_contra hlt
        have hq1 : Fintype.card (G ⧸ V) = 1 := by omega
        rw [hq1, one_mul] at hLag
        exact hEq hLag
      have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      rw [hLag, hpow]
      nlinarith
    · -- `t = 2`: `|G / V| ≥ 3`, so `|G| ≥ 3 * 2^(n - 2)`.
      have hq3 := no_two_torsion_diff_two_ge_three h hh_val hh_no2
      rw [hLag]
      exact Nat.mul_le_mul_right _ hq3
    · -- `t = 3`: `|G / V| ≥ 7`, so `|G| ≥ 7 * 2^(n - 3) ≥ 6 * 2^(n - 3) = 3 * 2^(n - 2)`.
      have hq7 := no_two_torsion_diff_three_ge_seven h hh_val hh_no2
      have hpow : 2 ^ (n - 2) = 2 * 2 ^ (n - 3) := by
        conv_lhs => rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
      rw [hLag, hpow]
      nlinarith
    · -- `t = 4`: `|G / V| ≥ 2^3 + 6 = 14`, so `|G| ≥ 14 * 2^(n - 4) ≥ 12 * 2^(n - 4) = 3 * 2^(n - 2)`.
      have hq14 : 14 ≤ Fintype.card (G ⧸ V) := by
        simpa using no_two_torsion_diff_linear_gap 4 (by decide) h hh_val hh_no2
      have hpow : 2 ^ (n - 2) = 4 * 2 ^ (n - 4) := by
        have : n - 2 = (n - 4) + 2 := by omega
        rw [this, pow_add]; ring
      rw [hLag, hpow]
      nlinarith
    · -- `t = 5`: `|G / V| ≥ 2^4 + 8 = 24`, so `|G| ≥ 24 * 2^(n - 5) = 3 * 2^(n - 2)`!
      have hq24 : 24 ≤ Fintype.card (G ⧸ V) := by
        simpa using no_two_torsion_diff_linear_gap 5 (by decide) h hh_val hh_no2
      have hpow : 2 ^ (n - 2) = 8 * 2 ^ (n - 5) := by
        have : n - 2 = (n - 5) + 3 := by omega
        rw [this, pow_add]; ring
      rw [hLag, hpow]
      nlinarith

end HighMultiplicityDisjointness

section ExactThreeHalvesSharpness

/-- Explicit valid `n`-tuple in `G = ZMod 3 × (Fin (n - 2) → ZMod 2)` for every `n ≥ 2`:
`g 0 = (0, 0)`, `g 1 = (1, 0)`, `g (j + 2) = (0, e_j)`. -/
def threeHalvesTuple (n : ℕ) (hn : 2 ≤ n) :
    Fin n → ZMod 3 × (Fin (n - 2) → ZMod 2) := fun i =>
  if _h0 : i.val = 0 then (0, 0)
  else if _h1 : i.val = 1 then (1, 0)
  else (0, Pi.single ⟨i.val - 2, by omega⟩ (1 : ZMod 2))

/-- **HEADLINE THEOREM (Exact `(3/2)·2^(n-1)` Algebraic Ceiling for Non-Elementary-2 Groups)**:
For every `n ≥ 2`, the finite abelian group `G = ZMod 3 × (Fin (n - 2) → ZMod 2)` satisfies:
1. `|G| = 3 * 2 ^ (n - 2)` (i.e. `|G| = (3/2) · 2^(n - 1)`),
2. `G` is **not** elementary-2 (`∃ x : G, 2 • x ≠ 0`), and
3. `threeHalvesTuple n hn` is a valid `n`-tuple (`ValidTuple (threeHalvesTuple n hn)`).

Thus no universal lower bound for general non-elementary-2 finite abelian groups can exceed
`(3/2) · 2^(n - 1)`. -/
theorem sharp_three_halves_non_elem2 (n : ℕ) (hn : 2 ≤ n) :
    Fintype.card (ZMod 3 × (Fin (n - 2) → ZMod 2)) = 3 * 2 ^ (n - 2) ∧
    (∃ x : ZMod 3 × (Fin (n - 2) → ZMod 2), 2 • x ≠ 0) ∧
    ValidTuple (threeHalvesTuple n hn) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  · refine ⟨((1 : ZMod 3), 0), ?_⟩
    intro h
    have hfst : 2 • (1 : ZMod 3) = 0 := congrArg Prod.fst h
    revert hfst
    decide
  · intro k hk_sum hk_val
    let idx0 : Fin n := ⟨0, by omega⟩
    let idx1 : Fin n := ⟨1, by omega⟩
    -- 1. First coordinate (`ZMod 3`): `k 1 ≡ 1 (mod 3)`, so `1 ≤ k 1`.
    have h1_mod3 : (k idx1 : ZMod 3) = (1 : ZMod 3) := by
      have hfst := congrArg Prod.fst hk_val
      have hlhs : (∑ i : Fin n, k i • threeHalvesTuple n hn i).1 = (k idx1 : ZMod 3) := by
        rw [Prod.fst_sum]
        have hterm : ∀ i : Fin n, (k i • threeHalvesTuple n hn i).1 =
            if i = idx1 then (k i : ZMod 3) else 0 := by
          intro i
          by_cases h0 : i.val = 0
          · have hne : i ≠ idx1 := fun h => by
              have := congrArg Fin.val h; dsimp [idx1] at this; omega
            simp [threeHalvesTuple, h0, hne]
          · by_cases h1 : i.val = 1
            · have heq : i = idx1 := Fin.ext h1
              simp [threeHalvesTuple, heq, idx1]
            · have hne : i ≠ idx1 := fun h => by
                have := congrArg Fin.val h; dsimp [idx1] at this; omega
              simp [threeHalvesTuple, h0, h1, hne]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        simp
      have hrhs : (∑ i : Fin n, threeHalvesTuple n hn i).1 = (1 : ZMod 3) := by
        rw [Prod.fst_sum]
        have hterm : ∀ i : Fin n, (threeHalvesTuple n hn i).1 =
            if i = idx1 then (1 : ZMod 3) else 0 := by
          intro i
          by_cases h0 : i.val = 0
          · have hne : i ≠ idx1 := fun h => by
              have := congrArg Fin.val h; dsimp [idx1] at this; omega
            simp [threeHalvesTuple, h0, hne]
          · by_cases h1 : i.val = 1
            · have heq : i = idx1 := Fin.ext h1
              simp [threeHalvesTuple, heq, idx1]
            · have hne : i ≠ idx1 := fun h => by
                have := congrArg Fin.val h; dsimp [idx1] at this; omega
              simp [threeHalvesTuple, h0, h1, hne]
        rw [Finset.sum_congr rfl fun i _ => hterm i]
        simp
      rw [hlhs, hrhs] at hfst
      exact hfst
    have hk1_ge1 : 1 ≤ k idx1 := by
      by_contra h0
      have hk0 : k idx1 = 0 := by omega
      rw [hk0] at h1_mod3
      revert h1_mod3; decide
    have hk1_cases : k idx1 = 1 ∨ 4 ≤ k idx1 := by
      have hmod : k idx1 % 3 = 1 := by
        have h := congrArg ZMod.val h1_mod3
        simpa [ZMod.val_natCast, ZMod.val_one] using h
      omega
    -- 2. Second coordinate (`Fin (n - 2) → ZMod 2`): for every `i ≥ 2`, `k i` is odd.
    have hki_odd : ∀ i : Fin n, 2 ≤ i.val → k i = 1 ∨ 3 ≤ k i := by
      intro i hi2
      let j : Fin (n - 2) := ⟨i.val - 2, by omega⟩
      have hsnd := congrFun (congrArg Prod.snd hk_val) j
      have hlhs : (∑ r : Fin n, k r • threeHalvesTuple n hn r).2 j = (k i : ZMod 2) := by
        rw [Prod.snd_sum, Finset.sum_apply]
        have hterm : ∀ r : Fin n, (k r • threeHalvesTuple n hn r).2 j =
            if r = i then (k r : ZMod 2) else 0 := by
          intro r
          by_cases h0 : r.val = 0
          · have hne : r ≠ i := fun h => by subst h; omega
            simp [threeHalvesTuple, h0, hne]
          · by_cases h1 : r.val = 1
            · have hne : r ≠ i := fun h => by subst h; omega
              simp [threeHalvesTuple, h1, hne]
            · by_cases hri : r = i
              · subst hri
                simp [threeHalvesTuple, h0, h1, j, Pi.single_eq_same]
              · have hne_j : (⟨r.val - 2, by omega⟩ : Fin (n - 2)) ≠ j := by
                  intro heq
                  apply hri
                  apply Fin.ext
                  have hv := congrArg Fin.val heq
                  dsimp [j] at hv
                  omega
                simp [threeHalvesTuple, h0, h1, hri, Pi.single_eq_of_ne hne_j.symm]
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        simp
      have hrhs : (∑ r : Fin n, threeHalvesTuple n hn r).2 j = (1 : ZMod 2) := by
        rw [Prod.snd_sum, Finset.sum_apply]
        have hterm : ∀ r : Fin n, (threeHalvesTuple n hn r).2 j =
            if r = i then (1 : ZMod 2) else 0 := by
          intro r
          by_cases h0 : r.val = 0
          · have hne : r ≠ i := fun h => by subst h; omega
            simp [threeHalvesTuple, h0, hne]
          · by_cases h1 : r.val = 1
            · have hne : r ≠ i := fun h => by subst h; omega
              simp [threeHalvesTuple, h1, hne]
            · by_cases hri : r = i
              · subst hri
                simp [threeHalvesTuple, h0, h1, j, Pi.single_eq_same]
              · have hne_j : (⟨r.val - 2, by omega⟩ : Fin (n - 2)) ≠ j := by
                  intro heq
                  apply hri
                  apply Fin.ext
                  have hv := congrArg Fin.val heq
                  dsimp [j] at hv
                  omega
                simp [threeHalvesTuple, h0, h1, hri, Pi.single_eq_of_ne hne_j.symm]
        rw [Finset.sum_congr rfl fun r _ => hterm r]
        simp
      rw [hlhs, hrhs] at hsnd
      have hmod : k i % 2 = 1 := by
        have h := congrArg ZMod.val hsnd
        simpa [ZMod.val_natCast, ZMod.val_one] using h
      omega
    -- 3. Every `i ≥ 1` has `k i ≥ 1`; if any `i ≥ 1` had `k i ≥ 3`, total sum `≥ n + 1 > n`.
    have hge1 : ∀ i : Fin n, i ≠ idx0 → 1 ≤ k i := by
      intro i hi0
      by_cases hi1 : i.val = 1
      · have heq : i = idx1 := Fin.ext hi1
        rw [heq]; exact hk1_ge1
      · have hi2 : 2 ≤ i.val := by
          have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          omega
        rcases hki_odd i hi2 with h | h <;> omega
    have hall_pos_eq1 : ∀ i : Fin n, i ≠ idx0 → k i = 1 := by
      intro i hi0
      by_contra hne1
      have hge3 : 3 ≤ k i := by
        by_cases hi1 : i.val = 1
        · have heq : i = idx1 := Fin.ext hi1
          rw [heq] at hne1 ⊢
          rcases hk1_cases with h | h
          · exact absurd h hne1
          · omega
        · have hi2 : 2 ≤ i.val := by
            have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
            omega
          rcases hki_odd i hi2 with h | h
          · exact absurd h hne1
          · exact h
      have hrest : ∑ r ∈ (Finset.univ.erase idx0).erase i, 1 ≤
          ∑ r ∈ (Finset.univ.erase idx0).erase i, k r := by
        refine Finset.sum_le_sum fun r hr => hge1 r ?_
        exact (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      have hi_mem : i ∈ Finset.univ.erase idx0 :=
        Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
      have hsum_ge : n + 1 ≤ ∑ r : Fin n, k r := by
        have h1 : ∑ r : Fin n, k r = k idx0 +
            (k i + ∑ r ∈ (Finset.univ.erase idx0).erase i, k r) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx0)]
          rw [← Finset.add_sum_erase _ _ hi_mem]
        have hcard : ((Finset.univ.erase idx0).erase i).card + 2 = n := by
          have c1 := Finset.card_erase_add_one hi_mem
          have c2 := Finset.card_erase_add_one (Finset.mem_univ idx0)
          simp only [Finset.card_univ, Fintype.card_fin] at c2
          omega
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hrest
        omega
      omega
    -- 4. Finally `k 0 = 1` from `∑ k = n`.
    intro i
    by_cases hi0 : i = idx0
    · rw [hi0]
      have h1 : ∑ r : Fin n, k r = k idx0 +
          ∑ r ∈ Finset.univ.erase idx0, k r :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have hrest : ∑ r ∈ Finset.univ.erase idx0, k r = n - 1 := by
        calc ∑ r ∈ Finset.univ.erase idx0, k r
            = ∑ _r ∈ Finset.univ.erase idx0, (1 : ℕ) :=
              Finset.sum_congr rfl fun r hr => hall_pos_eq1 r (Finset.mem_erase.mp hr).1
          _ = (Finset.univ.erase idx0).card := by simp
          _ = n - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    · exact hall_pos_eq1 i hi0

end ExactThreeHalvesSharpness

end MinModulusGap
