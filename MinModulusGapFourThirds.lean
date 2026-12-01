import MinModulusGapFiveFourths

/-!
# Unconditional `(4/3) · 2^(n - 1)` Constant-Factor Lower Bound via Multi-Direction Coupling

This module upgrades the `v3.0.0` `(5/4) · 2^(n - 1)` constant-factor bound in
`MinModulusGapFiveFourths.lean` to an unconditional **`(4/3) · 2^(n - 1)`** lower bound for every
non-elementary-2 finite abelian group (`n ≥ 2`), every odd-order finite abelian group (`n ≥ 2`),
and every cyclic group `ZMod N` under verbatim `IsValidMod` (`n ≥ 3`):

* `no_two_torsion_diff_four_thirds_gap`:
  `4 * 2^(n - 1) ≤ 3 * Fintype.card G` under `NoTwoTorsionDiff` (`n ≥ 2`).
* `non_elem2_abelian_four_thirds_gap`:
  either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0`, or `4 * 2^(n - 1) ≤ 3 * |G|`.
* `cyclic_min_modulus_four_thirds_gap` / `cyclic_min_modulus_four_thirds_real`:
  `4 * 2^(n - 1) ≤ 3 * N` (equivalently `(4 / 3 : ℝ) * 2^(n - 1) ≤ N`) for all `n ≥ 3`.
* `odd_order_abelian_four_thirds_gap`:
  `4 * 2^(n - 1) ≤ 3 * |G|` for all odd-order finite abelian groups (`n ≥ 2`).

## Key New Ingredients Beyond `v3.0.0`

1. **Joint Bollobás Family (`CD1Pairs g i ∪ A1pPairs g i`)**:
   `CD1Pairs` (shift `2 a_i`, `|A| - |B| ∈ {0, 1}`) and `A1pPairs` (shift `3 a_i`, `|B| = |A| + 1`)
   are disjoint and mutually cross-intersecting, so they share a **single** Bollobás budget `≤ 1`.
2. **Sharpened Master Inequalities (`master_ineq_A'`, `master_ineq_B'`)**:
   Separating `SameLayerSubsets` (`C`) from `D1Subsets` (`D1`) reduces the weight of `D1` from `2`
   to `1`, eliminating `(0, 1)`, `(2, 1)/(1, 2)`, and `|CD1Pairs22| ≤ 2` directly above `4/3`.
3. **Super-Age2 Theorem (`super_age2_mem`) + `Fin 6` Certified `(2, 2)` Triple Audit**:
   Every `(A, B) ∈ CD1Pairs g i` forces `{S ∈ HalfSubsets i | Disjoint S B ∧ ¬ A ⊆ S}` into
   `Age2Subsets g i` (size `(2^|A| - 1) · 2^(m - 1 - |A| - |B|)`). Every valid `(2, 2)` triple on
   `Fin 6` either forces `|Age2| ≥ (11/32) · 2^(m - 1)` (`master_ineq_B'` ⇒ `4/3`) or forces
   `|CD1Pairs33| ≤ 4` (`master_ineq_A'` ⇒ `683/512 > 4/3`).
4. **Universal Multi-Direction Shortest-Path Potential `wDist` + `(i → v)` Coupling**:
   When every direction has a `(1, 1)` pair (`2 a_i + a_u = a_v`, `2 a_v + a_w = a_z`), `wDist`
   simultaneously witnesses `Δ_i ≤ -2` on all of `Q_11(i)` (`2 a_i + Φ(S) = 2 a_v + Φ(S \ {u, v})`),
   reduced Joint Bollobás bounds `Q_01(i)` by `7/64`, and `Q_00(v)` bounds `|Q_11 ∩ Σ| ≤ (3/16)·2^(m-1)`,
   yielding `|G| ≥ (171 / 128) · 2^m > (4 / 3) · 2^m`.
-/

open scoped BigOperators
open Finset

namespace MinModulusGap

section FourThirdsBound

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-! ### Section 1: Sharpened Master Inequalities and Joint Bollobás Family -/

/-- **Sharpened Master Inequality A'**: separating `SameLayerSubsets` (`C`) from `D1Subsets` (`D1`)
gives weight `1` (instead of `2`) on `|D1|`:
`2^m ≤ 2|C| + |D1| + |A1p| + 2(|G| - 2^m)`. -/
lemma master_ineq_A' (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    2 ^ m ≤ 2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card +
      2 * (Fintype.card G - 2 ^ m) := by
  have hpart := five_way_partition_card g hg i
  have hcd1 := card_cd1_eq g hg i
  have hpot := weighted_orbit_pot_le_excess g hg i
  have hdisj := disjoint_holes_le_excess g hg i
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos i).ne'
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Sharpened Master Inequality B'**: keeping `|Age2|` with weight `2` and eliminating `|A1p|`:
`2^m + 2|Age2| ≤ 2|C| + |D1| + 3(|G| - 2^m)`. -/
lemma master_ineq_B' (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    2 ^ m + 2 * (Age2Subsets g i).card ≤
      2 * (SameLayerSubsets g i).card + (D1Subsets g i).card +
        3 * (Fintype.card G - 2 ^ m) := by
  have hpart := five_way_partition_card g hg i
  have hcd1 := card_cd1_eq g hg i
  have hpot := weighted_orbit_pot_le_excess g hg i
  have hdisj := disjoint_holes_le_excess g hg i
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos i).ne'
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- Same-layer (`|A| = |B|`) pairs in `CD1Pairs g i`. -/
def CD1PairsC (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (CD1Pairs g i).filter fun p => p.1.card = p.2.card

/-- Drop-1 (`|A| = |B| + 1`) pairs in `CD1Pairs g i`. -/
def CD1PairsD1 (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (CD1Pairs g i).filter fun p => p.1.card = p.2.card + 1

/-- `(3, 3)` pairs in `CD1Pairs g i`. -/
def CD1Pairs33 (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (CD1Pairs g i).filter fun p => p.1.card = 3 ∧ p.2.card = 3

/-- The joint cross-intersecting Bollobás family `CD1Pairs g i ∪ A1pPairs g i`. -/
def JointPairs (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  CD1Pairs g i ∪ A1pPairs g i

/-- Pair weight in `master_ineq_A'`: `2` on same-layer pairs (`|A| = |B|`) and `1` on
`D1` / `A1p` pairs (`|A| ≠ |B|`). -/
def pairWt (p : Finset (Fin m) × Finset (Fin m)) : ℕ :=
  if p.1.card = p.2.card then 2 else 1

omit [Fintype G] in
lemma cd1Pairs_eq_union_C_D1 (g : Fin (m + 1) → G) (i : Fin m) :
    CD1Pairs g i = CD1PairsC g i ∪ CD1PairsD1 g i := by
  ext p
  simp only [CD1PairsC, CD1PairsD1, Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hp
    have hcard := (Finset.mem_filter.mp hp).2.2.2
    have hle1 : p.2.card ≤ p.1.card := hcard.1
    have hle2 : p.1.card ≤ p.2.card + 1 := hcard.2.1
    by_cases heq : p.1.card = p.2.card
    · left; exact ⟨hp, heq⟩
    · right; exact ⟨hp, by omega⟩
  · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp

omit [Fintype G] in
lemma cd1PairsC_disjoint_D1 (g : Fin (m + 1) → G) (i : Fin m) :
    Disjoint (CD1PairsC g i) (CD1PairsD1 g i) := by
  rw [Finset.disjoint_left]
  intro p hC hD
  have h1 := (Finset.mem_filter.mp hC).2
  have h2 := (Finset.mem_filter.mp hD).2
  omega

omit [Fintype G] in
lemma cd1Pairs_disjoint_a1pPairs (g : Fin (m + 1) → G) (i : Fin m) :
    Disjoint (CD1Pairs g i) (A1pPairs g i) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hc1 := (Finset.mem_filter.mp h1).2.2.2.1
  have hc2 := (Finset.mem_filter.mp h2).2.2.1
  omega

omit [Fintype G] in
/-- Cross-intersection `A₁ ∩ B₂ ≠ ∅` for `p₁ ∈ CD1Pairs g i` and `p₂ ∈ A1pPairs g i`. -/
lemma cd1_a1p_cross_nonempty (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p₁ p₂ : Finset (Fin m) × Finset (Fin m)}
    (hp₁ : p₁ ∈ CD1Pairs g i) (hp₂ : p₂ ∈ A1pPairs g i) :
    ¬ Disjoint p₁.1 p₂.2 := by
  intro hdisj
  simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁
  simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₂
  have hiA1 : i ∉ p₁.1 := fun hi => (Finset.mem_erase.mp (hp₁.1.1 hi)).1 rfl
  have hiB2 : i ∉ p₂.2 := fun hi => (Finset.mem_erase.mp (hp₂.1.2 hi)).1 rfl
  let d : Fin m → ℤ := fun k =>
    (if k = i then 1 else 0) + (if k ∈ p₂.1 then 1 else 0) + (if k ∈ p₁.2 then 1 else 0) -
      (if k ∈ p₁.1 then 1 else 0) - (if k ∈ p₂.2 then 1 else 0)
  have hd_ge : ∀ k : Fin m, (-1 : ℤ) ≤ d k := by
    intro k
    by_cases h1 : k ∈ p₁.1
    · have h2 : k ∉ p₂.2 := Finset.disjoint_left.mp hdisj h1
      dsimp [d]; simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
    · dsimp [d]; simp only [h1, ↓reduceIte]; split_ifs <;> omega
  have hd_sum : ∑ k : Fin m, d k ≤ 1 := by
    have hsum : ∑ k : Fin m, d k =
        1 + (p₂.1.card : ℤ) + (p₁.2.card : ℤ) - (p₁.1.card : ℤ) - (p₂.2.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    omega
  have hd_rel : ∑ k : Fin m, d k • diff g k = 0 := by
    have h1 : ∑ k : Fin m, d k • diff g k =
        diff g i + ssum g p₂.1 + ssum g p₁.2 - ssum g p₁.1 - ssum g p₂.2 := by
      simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, ssum]
    rw [h1]
    have h3eq : 3 • diff g i + ssum g p₂.1 = ssum g p₂.2 := hp₂.2.2.2
    have h2eq : 2 • diff g i + ssum g p₁.1 = ssum g p₁.2 := hp₁.2.2.2.2.2
    have hsub : diff g i + ssum g p₂.1 + ssum g p₁.2 - ssum g p₁.1 - ssum g p₂.2 =
        (3 • diff g i + ssum g p₂.1 - ssum g p₂.2) -
        (2 • diff g i + ssum g p₁.1 - ssum g p₁.2) := by
      have h32 : 3 • diff g i - 2 • diff g i = diff g i := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, add_sub_cancel_right]
      calc diff g i + ssum g p₂.1 + ssum g p₁.2 - ssum g p₁.1 - ssum g p₂.2
          = (3 • diff g i - 2 • diff g i) + ssum g p₂.1 + ssum g p₁.2 - ssum g p₁.1 - ssum g p₂.2 := by
              rw [h32]
        _ = (3 • diff g i + ssum g p₂.1 - ssum g p₂.2) -
            (2 • diff g i + ssum g p₁.1 - ssum g p₁.2) := by abel
    rw [hsub, h3eq, h2eq, sub_self, sub_self, sub_self]
  have hdi := no_valid_relation g hg d hd_ge hd_sum hd_rel i
  have hiA2 : i ∉ p₂.1 := fun hi => (Finset.mem_erase.mp (hp₂.1.1 hi)).1 rfl
  have hiB1 : i ∉ p₁.2 := fun hi => (Finset.mem_erase.mp (hp₁.1.2 hi)).1 rfl
  dsimp [d] at hdi
  simp [hiA1, hiB2, hiA2, hiB1] at hdi

omit [Fintype G] in
/-- Cross-intersection `A₂ ∩ B₁ ≠ ∅` for `p₂ ∈ A1pPairs g i` and `p₁ ∈ CD1Pairs g i`. -/
lemma a1p_cd1_cross_nonempty (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p₁ p₂ : Finset (Fin m) × Finset (Fin m)}
    (hp₁ : p₁ ∈ CD1Pairs g i) (hp₂ : p₂ ∈ A1pPairs g i) :
    ¬ Disjoint p₂.1 p₁.2 := by
  intro hdisj
  simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₁
  simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp₂
  have hiA2 : i ∉ p₂.1 := fun hi => (Finset.mem_erase.mp (hp₂.1.1 hi)).1 rfl
  have hiB1 : i ∉ p₁.2 := fun hi => (Finset.mem_erase.mp (hp₁.1.2 hi)).1 rfl
  let d : Fin m → ℤ := fun k =>
    (if k ∈ p₁.1 then 1 else 0) + (if k ∈ p₂.2 then 1 else 0) -
      (if k = i then 1 else 0) - (if k ∈ p₂.1 then 1 else 0) - (if k ∈ p₁.2 then 1 else 0)
  have hd_ge : ∀ k : Fin m, (-1 : ℤ) ≤ d k := by
    intro k
    by_cases hki : k = i
    · subst hki; dsimp [d]; simp only [hiA2, hiB1, ↓reduceIte]; split_ifs <;> omega
    · by_cases h1 : k ∈ p₂.1
      · have h2 : k ∉ p₁.2 := Finset.disjoint_left.mp hdisj h1
        dsimp [d]; simp only [hki, h1, h2, ↓reduceIte]; split_ifs <;> omega
      · dsimp [d]; simp only [hki, h1, ↓reduceIte]; split_ifs <;> omega
  have hd_sum : ∑ k : Fin m, d k ≤ 1 := by
    have hsum : ∑ k : Fin m, d k =
        (p₁.1.card : ℤ) + (p₂.2.card : ℤ) - 1 - (p₂.1.card : ℤ) - (p₁.2.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    omega
  have hd_rel : ∑ k : Fin m, d k • diff g k = 0 := by
    have h1 : ∑ k : Fin m, d k • diff g k =
        ssum g p₁.1 + ssum g p₂.2 - diff g i - ssum g p₂.1 - ssum g p₁.2 := by
      simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, ssum]
    rw [h1]
    have h3eq : 3 • diff g i + ssum g p₂.1 = ssum g p₂.2 := hp₂.2.2.2
    have h2eq : 2 • diff g i + ssum g p₁.1 = ssum g p₁.2 := hp₁.2.2.2.2.2
    have hsub : ssum g p₁.1 + ssum g p₂.2 - diff g i - ssum g p₂.1 - ssum g p₁.2 =
        (2 • diff g i + ssum g p₁.1 - ssum g p₁.2) -
        (3 • diff g i + ssum g p₂.1 - ssum g p₂.2) := by
      have h32 : 3 • diff g i - 2 • diff g i = diff g i := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, add_sub_cancel_right]
      calc ssum g p₁.1 + ssum g p₂.2 - diff g i - ssum g p₂.1 - ssum g p₁.2
          = ssum g p₁.1 + ssum g p₂.2 - (3 • diff g i - 2 • diff g i) - ssum g p₂.1 - ssum g p₁.2 := by
              rw [h32]
        _ = (2 • diff g i + ssum g p₁.1 - ssum g p₁.2) -
            (3 • diff g i + ssum g p₂.1 - ssum g p₂.2) := by abel
    rw [hsub, h2eq, h3eq, sub_self, sub_self, sub_self]
  have hdi := no_valid_relation g hg d hd_ge hd_sum hd_rel i
  have hiA1 : i ∉ p₁.1 := fun hi => (Finset.mem_erase.mp (hp₁.1.1 hi)).1 rfl
  have hiB2 : i ∉ p₂.2 := fun hi => (Finset.mem_erase.mp (hp₂.1.2 hi)).1 rfl
  dsimp [d] at hdi
  simp [hiA1, hiB2, hiA2, hiB1] at hdi

omit [Fintype G] in
/-- **Joint Bollobás Inequality**: `CD1Pairs g i ∪ A1pPairs g i` is a single cross-intersecting
Bollobás family on `Fin m \ {i}`, so their reciprocal binomial weights sum to at most `1`. -/
lemma jointPairs_bollobas (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    ∑ p ∈ JointPairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤ 1 := by
  let U := Finset.univ.erase i
  refine bollobas_two_families U.card U rfl (JointPairs g i) ?_ ?_
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
    · simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    rcases Finset.mem_union.mp hp₁ with h1 | h1 <;> rcases Finset.mem_union.mp hp₂ with h2 | h2
    · simp only [CD1Pairs, Finset.mem_filter] at h1 h2
      exact shiftPairs_cross_nonempty g hg (2 • diff g i) h1.2.1 h2.2.1
        h1.2.2.2.2.2 h2.2.2.2.2.2 (by omega) hne
    · exact cd1_a1p_cross_nonempty g hg i h1 h2
    · exact a1p_cd1_cross_nonempty g hg i h2 h1
    · simp only [A1pPairs, Finset.mem_filter] at h1 h2
      exact shiftPairs_cross_nonempty g hg (3 • diff g i) h1.2.1 h2.2.1
        h1.2.2.2 h2.2.2.2 (by omega) hne

omit [Fintype G] in
lemma card_sameLayer_le_sum_subcubes (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    (SameLayerSubsets g i).card ≤ ∑ p ∈ CD1PairsC g i, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  refine card_subsets_le_sum_subcubes g i (2 • diff g i) (SameLayerSubsets g i) (CD1PairsC g i)
    (Finset.filter_subset _ _) ?_ ?_
  · intro p hp
    have hcd := (Finset.mem_filter.mp hp).1
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hcd
    exact ⟨hcd.1.1, hcd.1.2, hcd.2.1⟩
  · intro S hS
    have hShalf : S ∈ HalfSubsets i := (Finset.mem_filter.mp hS).1
    have hlay := (Finset.mem_filter.mp hS).2
    rw [HalfLayer, Finset.mem_image] at hlay
    obtain ⟨T, hT, hTeq⟩ := hlay
    have hThalf : T ∈ HalfSubsets i := (Finset.mem_filter.mp hT).1
    have hTc : T.card = S.card := (Finset.mem_filter.mp hT).2
    refine ⟨T, hThalf, hTeq.symm, ?_⟩
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hS_subU : S \ T ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ _⟩
    have hT_subU : T \ S ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ _⟩
    have hST_card : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have hTS_card : (T \ S).card + (S ∩ T).card = T.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
    have hST_ne : S ≠ T := by
      intro hEq; subst hEq
      have : 2 • diff g i + ssum g S = 0 + ssum g S := by simpa using hTeq.symm
      exact h2a (add_right_cancel this)
    have h1le : 1 ≤ (S \ T).card := by
      by_contra h0
      have hST0 : S \ T = ∅ := Finset.card_eq_zero.mp (by omega)
      have hTS_emp : T \ S = ∅ := Finset.card_eq_zero.mp (by omega)
      exact hST_ne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hST0)
        (Finset.sdiff_eq_empty_iff_subset.mp hTS_emp))
    refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hS_subU, hT_subU⟩,
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
      h1le, by omega, by omega, ssum_sdiff_eq g (2 • diff g i) hTeq.symm⟩

omit [Fintype G] in
lemma card_d1_le_sum_subcubes (g : Fin (m + 1) → G) (i : Fin m) :
    (D1Subsets g i).card ≤ ∑ p ∈ CD1PairsD1 g i, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  refine card_subsets_le_sum_subcubes g i (2 • diff g i) (D1Subsets g i) (CD1PairsD1 g i)
    (Finset.filter_subset _ _) ?_ ?_
  · intro p hp
    have hcd := (Finset.mem_filter.mp hp).1
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hcd
    exact ⟨hcd.1.1, hcd.1.2, hcd.2.1⟩
  · intro S hS
    obtain ⟨hShalf, T, hThalf, hTeq, hC⟩ := Finset.mem_filter.mp hS
    refine ⟨T, hThalf, hTeq, ?_⟩
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hS_subU : S \ T ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ _⟩
    have hT_subU : T \ S ⊆ Finset.univ.erase i := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ _⟩
    have hST_card : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
    have hTS_card : (T \ S).card + (S ∩ T).card = T.card := by
      rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
    refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hS_subU, hT_subU⟩,
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
      by omega, by omega, by omega, ssum_sdiff_eq g (2 • diff g i) hTeq⟩

omit [Fintype G] in
/-- Weighted subcube bound matching `master_ineq_A'`:
`2 * |SameLayer| + |D1| + |A1p| ≤ ∑ p ∈ JointPairs g i, pairWt p * 2^(m - 1 - (|A| + |B|))`. -/
lemma weighted_joint_le_sum_subcubes (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card ≤
      ∑ p ∈ JointPairs g i, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  have hC := card_sameLayer_le_sum_subcubes g i h2a
  have hD1 := card_d1_le_sum_subcubes g i
  have hA1 := card_a1p_le_sum_subcubes g i
  have hsum :
      ∑ p ∈ JointPairs g i, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) =
        2 * (∑ p ∈ CD1PairsC g i, 2 ^ (m - 1 - (p.1.card + p.2.card))) +
        (∑ p ∈ CD1PairsD1 g i, 2 ^ (m - 1 - (p.1.card + p.2.card))) +
        (∑ p ∈ A1pPairs g i, 2 ^ (m - 1 - (p.1.card + p.2.card))) := by
    rw [JointPairs, Finset.sum_union (cd1Pairs_disjoint_a1pPairs g i),
      cd1Pairs_eq_union_C_D1 g i, Finset.sum_union (cd1PairsC_disjoint_D1 g i),
      Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        have heq := (Finset.mem_filter.mp hp).2
        simp [pairWt, heq]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p.1.card ≠ p.2.card := by have := (Finset.mem_filter.mp hp).2; omega
        simp [pairWt, hne]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1.card ≠ p.2.card := by have := (Finset.mem_filter.mp hp).2.2.1; omega
      simp [pairWt, hne]
  omega

omit [Fintype G] in
/-- Weighted subcube bound matching `master_ineq_B'`:
`2 * |SameLayer| + |D1| ≤ ∑ p ∈ CD1Pairs g i, pairWt p * 2^(m - 1 - (|A| + |B|))`. -/
lemma weighted_cd1_le_sum_subcubes (g : Fin (m + 1) → G) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    2 * (SameLayerSubsets g i).card + (D1Subsets g i).card ≤
      ∑ p ∈ CD1Pairs g i, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  have hC := card_sameLayer_le_sum_subcubes g i h2a
  have hD1 := card_d1_le_sum_subcubes g i
  have hsum :
      ∑ p ∈ CD1Pairs g i, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) =
        2 * (∑ p ∈ CD1PairsC g i, 2 ^ (m - 1 - (p.1.card + p.2.card))) +
        (∑ p ∈ CD1PairsD1 g i, 2 ^ (m - 1 - (p.1.card + p.2.card))) := by
    rw [cd1Pairs_eq_union_C_D1 g i, Finset.sum_union (cd1PairsC_disjoint_D1 g i), Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      simp [pairWt, (Finset.mem_filter.mp hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p.1.card ≠ p.2.card := by have := (Finset.mem_filter.mp hp).2; omega
      simp [pairWt, hne]
  omega

/-! #### Binomial Ratio Inequalities for Weighted Joint Bollobás -/

private lemma choose_even_step (s : ℕ) :
    (s + 1) * Nat.choose (2 * (s + 1)) (s + 1) = (4 * s + 2) * Nat.choose (2 * s) s := by
  have h1 : (s + 1) * Nat.choose (2 * s + 2) (s + 1) = (2 * s + 2) * Nat.choose (2 * s + 1) s := by
    have := Nat.add_one_mul_choose_eq (2 * s + 1) s
    linarith
  have h2 : (s + 1) * Nat.choose (2 * s + 1) (s + 1) = (2 * s + 1) * Nat.choose (2 * s) s := by
    have := Nat.add_one_mul_choose_eq (2 * s) s
    linarith
  have hsym : Nat.choose (2 * s + 1) (s + 1) = Nat.choose (2 * s + 1) s := by
    rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1)]
    congr 1; omega
  rw [hsym] at h2
  have hmul : (s + 1) * ((s + 1) * Nat.choose (2 * (s + 1)) (s + 1)) =
      (s + 1) * ((4 * s + 2) * Nat.choose (2 * s) s) := by
    have h2s : 2 * (s + 1) = 2 * s + 2 := by omega
    rw [h2s, h1]
    calc (s + 1) * ((2 * s + 2) * Nat.choose (2 * s + 1) s)
        = (2 * s + 2) * ((s + 1) * Nat.choose (2 * s + 1) s) := by ring
      _ = (2 * s + 2) * ((2 * s + 1) * Nat.choose (2 * s) s) := by rw [h2]
      _ = (s + 1) * ((4 * s + 2) * Nat.choose (2 * s) s) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s + 1) hmul

private lemma choose_even_mono (s : ℕ) :
    Nat.choose (2 * (s + 1)) (s + 1) ≤ 4 * Nat.choose (2 * s) s := by
  have h := choose_even_step s
  nlinarith

/-- For all `s ≥ 2`: `8 * C(2s, s) ≤ 3 * 4^s` (i.e. `C(2s, s) / 4^s ≤ 3/8`). -/
lemma choose_even_le_three_eighths : ∀ s : ℕ, 2 ≤ s → 8 * Nat.choose (2 * s) s ≤ 3 * 2 ^ (2 * s)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by decide
  | s + 3, _ => by
    have ih := choose_even_le_three_eighths (s + 2) (by omega)
    have hstep := choose_even_mono (s + 2)
    rw [show s + 2 + 1 = s + 3 by omega] at hstep
    have hpow : 2 ^ (2 * (s + 3)) = 4 * 2 ^ (2 * (s + 2)) := by
      rw [show 2 * (s + 3) = 2 * (s + 2) + 2 by omega, pow_add]; ring
    rw [hpow]; omega

/-- For all `s ≥ 3`: `16 * C(2s, s) ≤ 5 * 4^s` (i.e. `C(2s, s) / 4^s ≤ 5/16`). -/
lemma choose_even_le_five_sixteenths : ∀ s : ℕ, 3 ≤ s → 16 * Nat.choose (2 * s) s ≤ 5 * 2 ^ (2 * s)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | s + 4, _ => by
    have ih := choose_even_le_five_sixteenths (s + 3) (by omega)
    have hstep := choose_even_mono (s + 3)
    rw [show s + 3 + 1 = s + 4 by omega] at hstep
    have hpow : 2 ^ (2 * (s + 4)) = 4 * 2 ^ (2 * (s + 3)) := by
      rw [show 2 * (s + 4) = 2 * (s + 3) + 2 by omega, pow_add]; ring
    rw [hpow]; omega

/-- For all `s ≥ 4`: `256 * C(2s, s) ≤ 70 * 4^s` (i.e. `C(2s, s) / 4^s ≤ 70/256`). -/
lemma choose_even_le_seventy_256 : ∀ s : ℕ, 4 ≤ s → 256 * Nat.choose (2 * s) s ≤ 70 * 2 ^ (2 * s)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | s + 5, _ => by
    have ih := choose_even_le_seventy_256 (s + 4) (by omega)
    have hstep := choose_even_mono (s + 4)
    rw [show s + 4 + 1 = s + 5 by omega] at hstep
    have hpow : 2 ^ (2 * (s + 5)) = 4 * 2 ^ (2 * (s + 4)) := by
      rw [show 2 * (s + 5) = 2 * (s + 4) + 2 by omega, pow_add]; ring
    rw [hpow]; omega

/-- For all `s ≥ 1`: `2 * C(2s + 1, s) = C(2s + 2, s + 1)`. -/
private lemma two_mul_choose_odd (s : ℕ) :
    2 * Nat.choose (2 * s + 1) s = Nat.choose (2 * (s + 1)) (s + 1) := by
  have h1 : Nat.choose (2 * s + 2) (s + 1) =
      Nat.choose (2 * s + 1) s + Nat.choose (2 * s + 1) (s + 1) := Nat.choose_succ_succ (2 * s + 1) s
  have hsym : Nat.choose (2 * s + 1) (s + 1) = Nat.choose (2 * s + 1) s := by
    rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1)]
    congr 1; omega
  rw [show 2 * (s + 1) = 2 * s + 2 by omega, h1, hsym]; omega

/-- For all `s ≥ 0`: `2 * C(2s + 1, s) ≤ 2^(2s + 1)`. -/
lemma choose_odd_le_half (s : ℕ) : 2 * Nat.choose (2 * s + 1) s ≤ 2 ^ (2 * s + 1) := by
  have hsum := Nat.sum_range_choose (2 * s + 1)
  have hsym : Nat.choose (2 * s + 1) (s + 1) = Nat.choose (2 * s + 1) s := by
    rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1)]; congr 1; omega
  have h1 : Nat.choose (2 * s + 1) s + Nat.choose (2 * s + 1) (s + 1) ≤
      ∑ k ∈ Finset.range (2 * s + 2), Nat.choose (2 * s + 1) k := by
    have hs1 : s ∈ Finset.range (2 * s + 2) := Finset.mem_range.mpr (by omega)
    have hs2 : s + 1 ∈ Finset.range (2 * s + 2) := Finset.mem_range.mpr (by omega)
    have hsub : ({s, s + 1} : Finset ℕ) ⊆ Finset.range (2 * s + 2) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc Nat.choose (2 * s + 1) s + Nat.choose (2 * s + 1) (s + 1)
        = ∑ k ∈ ({s, s + 1} : Finset ℕ), Nat.choose (2 * s + 1) k := by
            rw [Finset.sum_pair (by omega : s ≠ s + 1)]
      _ ≤ ∑ k ∈ Finset.range (2 * s + 2), Nat.choose (2 * s + 1) k :=
            Finset.sum_le_sum_of_subset hsub
  rw [hsym, hsum] at h1
  omega

/-- For all `s ≥ 1`: `8 * C(2s + 1, s) ≤ 3 * 2^(2s + 1)` (i.e. `C(2s+1, s) / (2 * 2^(2s+1)) ≤ 3/16`). -/
lemma choose_odd_le_three_eighths (s : ℕ) (hs : 1 ≤ s) :
    8 * Nat.choose (2 * s + 1) s ≤ 3 * 2 ^ (2 * s + 1) := by
  have h2 := two_mul_choose_odd s
  have he := choose_even_le_three_eighths (s + 1) (by omega)
  have hpow : 2 ^ (2 * (s + 1)) = 2 * 2 ^ (2 * s + 1) := by
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pow_succ']
  omega

/-- For all `s ≥ 2`: `16 * C(2s + 1, s) ≤ 5 * 2^(2s + 1)` (i.e. `C(2s+1, s) / (2 * 2^(2s+1)) ≤ 5/32`). -/
lemma choose_odd_le_five_sixteenths (s : ℕ) (hs : 2 ≤ s) :
    16 * Nat.choose (2 * s + 1) s ≤ 5 * 2 ^ (2 * s + 1) := by
  have h2 := two_mul_choose_odd s
  have he := choose_even_le_five_sixteenths (s + 1) (by omega)
  have hpow : 2 ^ (2 * (s + 1)) = 2 * 2 ^ (2 * s + 1) := by
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, pow_succ']
  omega

/-! #### Immediate Four-Thirds Corollaries from Joint Bollobás + Master A'/B' -/

/-- **Case 2a (`(1, 0)` pair)**: `∃ p ∈ CD1Pairs g i, p.1.card + p.2.card ≤ 1` ⇒ `|G| ≥ (3/2) · 2^m`. -/
lemma case_one_zero_three_halves (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 2 ≤ m)
    (h10 : ∃ p ∈ CD1Pairs g i, p.1.card + p.2.card ≤ 1) :
    3 * 2 ^ m ≤ 2 * Fintype.card G := by
  obtain ⟨p, hp, hple1⟩ := h10
  have hAge2 := card_age2_ge_of_cd1_pair g hg i hp
  have hdisj := disjoint_holes_le_excess g hg i
  have hcard := card_ge_two_pow g hg
  have hp1 : 1 ≤ p.1.card := (Finset.mem_filter.mp hp).2.2.1
  have hsum1 : p.1.card + p.2.card = 1 := by omega
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  rw [hsum1, show m - 1 - 1 = m - 2 by omega] at hAge2
  omega

/-- **Case 3 (`(0, 1)` pair, i.e. `3 a_i = a_u`)**:
By Joint Bollobás (`Lemma 1`), `p₀ = (∅, {u}) ∈ A1pPairs` forces `CD1Pairs = ∅` and
`A1pPairs = {p₀}`, giving `|A1p| ≤ 2^(m - 2)` and hence `|G| ≥ (11/8) · 2^m > (4/3) · 2^m`! -/
lemma case_zero_one_three_eighths (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 2 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (h01 : ∃ p ∈ A1pPairs g i, p.1.card = 0) :
    11 * 2 ^ m ≤ 8 * Fintype.card G := by
  obtain ⟨p₀, hp₀, hp₀_0⟩ := h01
  have hA0 : p₀.1 = ∅ := Finset.card_eq_zero.mp hp₀_0
  have hB1 : p₀.2.card = 1 := by
    have := (Finset.mem_filter.mp hp₀).2.2.1; omega
  -- `CD1Pairs g i = ∅` because `p₀.1 = ∅` is disjoint from every `p.2`.
  have hCD_emp : CD1Pairs g i = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    exact a1p_cd1_cross_nonempty g hg i hp hp₀ (by rw [hA0]; exact Finset.disjoint_empty_left _)
  -- `A1pPairs g i = {p₀}` because any other `p ∈ A1pPairs` must satisfy `¬ Disjoint p₀.1 p.2`.
  have hA1_sub : A1pPairs g i ⊆ {p₀} := by
    intro p hp
    rw [Finset.mem_singleton]
    by_contra hne
    have h1 := Finset.mem_filter.mp hp₀
    have h2 := Finset.mem_filter.mp hp
    have hcross := shiftPairs_cross_nonempty g hg (3 • diff g i) h1.2.1 h2.2.1
      h1.2.2.2 h2.2.2.2 (by omega) (Ne.symm hne)
    exact hcross (by rw [hA0]; exact Finset.disjoint_empty_left _)
  have hJoint_sub : JointPairs g i ⊆ {p₀} := by
    rw [JointPairs, hCD_emp, Finset.empty_union]; exact hA1_sub
  have hw := weighted_joint_le_sum_subcubes g i h2a
  have hle : ∑ p ∈ JointPairs g i, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) ≤
      pairWt p₀ * 2 ^ (m - 1 - (p₀.1.card + p₀.2.card)) := by
    calc ∑ p ∈ JointPairs g i, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card))
        ≤ ∑ p ∈ ({p₀} : Finset _), pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) :=
          Finset.sum_le_sum_of_subset hJoint_sub
      _ = pairWt p₀ * 2 ^ (m - 1 - (p₀.1.card + p₀.2.card)) := Finset.sum_singleton _ _
  have hwt0 : pairWt p₀ = 1 := by simp [pairWt, hp₀_0, hB1]
  rw [hwt0, hp₀_0, hB1, one_mul, zero_add, show m - 1 - 1 = m - 2 by omega] at hle
  have hA' := master_ineq_A' g hg i
  have hcard := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  omega

omit [Fintype G] in
/-- Helper: every `p ∈ JointPairs g i` satisfies `p.1.card + p.2.card ≤ m - 1`. -/
lemma jointPairs_card_le (g : Fin (m + 1) → G) (i : Fin m)
    {p : Finset (Fin m) × Finset (Fin m)} (hp : p ∈ JointPairs g i) :
    p.1.card + p.2.card ≤ m - 1 := by
  have hsub : p.1 ⊆ Finset.univ.erase i ∧ p.2 ⊆ Finset.univ.erase i ∧ Disjoint p.1 p.2 := by
    rcases Finset.mem_union.mp hp with h | h
    · simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h
      exact ⟨h.1.1, h.1.2, h.2.1⟩
    · simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h
      exact ⟨h.1.1, h.1.2, h.2.1⟩
  have hU : (Finset.univ.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  calc p.1.card + p.2.card = (p.1 ∪ p.2).card := (Finset.card_union_of_disjoint hsub.2.2).symm
    _ ≤ (Finset.univ.erase i).card := Finset.card_le_card (Finset.union_subset hsub.1 hsub.2.1)
    _ = m - 1 := hU

omit [Fintype G] in
/-- Helper: every `p ∈ JointPairs g i` has `|A| = |B|`, `|A| = |B| + 1`, or `|B| = |A| + 1`. -/
lemma jointPairs_card_cases (g : Fin (m + 1) → G) (i : Fin m)
    {p : Finset (Fin m) × Finset (Fin m)} (hp : p ∈ JointPairs g i) :
    p.1.card = p.2.card ∨ p.1.card = p.2.card + 1 ∨ p.2.card = p.1.card + 1 := by
  rcases Finset.mem_union.mp hp with h | h
  · have hc := (Finset.mem_filter.mp h).2.2.2
    omega
  · have hc := (Finset.mem_filter.mp h).2.2.1
    omega

/-- **Case 4 (`(2, 1)` in `CD1Pairs` or `(1, 2)` in `A1pPairs`)**:
Using the single Joint Bollobás budget `≤ 1` and `master_ineq_A'`, the `(2, 1)`/`(1, 2)` pair uses
weight `1/3` for density `1/16`, while every remaining pair has ratio `≤ 3/8`, giving
`2|C| + |D1| + |A1p| ≤ (5/8) · 2^(m-1)` and hence `|G| ≥ (43/32) · 2^m > (4/3) · 2^m`. -/
lemma case_21_or_12_four_thirds (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ JointPairs g i, 3 ≤ p.1.card + p.2.card)
    (h3 : ∃ p ∈ JointPairs g i, p.1.card + p.2.card = 3) :
    43 * 2 ^ m ≤ 32 * Fintype.card G := by
  obtain ⟨p₀, hp₀, hp₀_3⟩ := h3
  have hwt := weighted_joint_le_sum_subcubes g i h2a
  have hbol := jointPairs_bollobas g hg i
  -- Termwise bound on `JointPairs \ {p₀}`: `pairWt p * 2^(m-1-k) ≤ (3/4) * 2^(m-1) / C(k, a)`.
  have hterm_other : ∀ p ∈ (JointPairs g i).erase p₀,
      ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
    intro p hp
    have hpJ : p ∈ JointPairs g i := Finset.mem_of_mem_erase hp
    have hle := jointPairs_card_le g i hpJ
    have h3p := hge3 p hpJ
    have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : p.1.card ≤ p.1.card + p.2.card)
    have hpow_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul, subcube_cast_eq hle]
    rcases jointPairs_card_cases g i hpJ with heq | h1 | h2
    · -- `|A| = |B| = s ≥ 2` (`pairWt = 2`), need `2 / 4^s ≤ (3/4) / C(2s, s)` i.e. `8 C(2s, s) ≤ 3 * 4^s`.
      have hs2 : 2 ≤ p.1.card := by omega
      have hrat := choose_even_le_three_eighths p.1.card hs2
      have hratR : (8 : ℝ) * ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) ≤
          (3 : ℝ) * ((2 ^ (2 * p.1.card) : ℕ) : ℝ) := by exact_mod_cast hrat
      have hsum : p.1.card + p.2.card = 2 * p.1.card := by omega
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, heq]
      rw [hpw, hsum]
      rw [hsum] at hch_pos hpow_pos
      have hbase : (2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ) ≤
          ((3 : ℝ) / 4) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc (2 : ℝ) * (((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 4) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) := by ring
    · -- `|A| = s + 1, |B| = s` (`s ≥ 1`, `pairWt = 1`), need `1 / 2^(2s+1) ≤ (3/4) / C(2s+1, s+1)`.
      have hs1 : 1 ≤ p.2.card := by omega
      have hrat := choose_odd_le_three_eighths p.2.card hs1
      have hsym : Nat.choose (2 * p.2.card + 1) (p.2.card + 1) = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [← Nat.choose_symm (by omega : p.2.card ≤ 2 * p.2.card + 1)]; congr 1; omega
      have hsum : p.1.card + p.2.card = 2 * p.2.card + 1 := by omega
      have hch_eq : Nat.choose (p.1.card + p.2.card) p.1.card = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [hsum, h1, hsym]
      have hratR : (8 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (3 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hch_eq, hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((3 : ℝ) / 4) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 4) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
    · -- `|B| = s + 1, |A| = s` (`s ≥ 1`, `pairWt = 1`), symmetric!
      have hs1 : 1 ≤ p.1.card := by omega
      have hrat := choose_odd_le_three_eighths p.1.card hs1
      have hsum : p.1.card + p.2.card = 2 * p.1.card + 1 := by omega
      have hratR : (8 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (3 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((3 : ℝ) / 4) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 4) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
  -- Evaluate `p₀` (`|A| + |B| = 3`, `pairWt p₀ = 1`, `C(3, |A|) = 3`):
  have hp₀_wt : pairWt p₀ = 1 := by simp [pairWt, show p₀.1.card ≠ p₀.2.card by omega]
  have hp₀_ch : Nat.choose (p₀.1.card + p₀.2.card) p₀.1.card = 3 := by
    rcases jointPairs_card_cases g i hp₀ with h | h | h
    · omega
    · have ha : p₀.1.card = 2 := by omega
      rw [hp₀_3, ha]; decide
    · have ha : p₀.1.card = 1 := by omega
      rw [hp₀_3, ha]; decide
  have hbol_rest :
      ∑ p ∈ (JointPairs g i).erase p₀,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤ (2 : ℝ) / 3 := by
    have hsplit := Finset.add_sum_erase (JointPairs g i)
      (fun p => (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) hp₀
    rw [hp₀_ch] at hsplit
    have h3 : (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
    rw [h3] at hsplit
    linarith
  have hsum_R :
      ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card : ℕ) : ℝ) ≤
        ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hwtR : ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card : ℕ) : ℝ) ≤
        ∑ p ∈ JointPairs g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hwt
    have hsplit := Finset.add_sum_erase (JointPairs g i)
      (fun p => ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ)) hp₀
    have hp₀_val : ((pairWt p₀ * 2 ^ (m - 1 - (p₀.1.card + p₀.2.card)) : ℕ) : ℝ) =
        ((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      rw [hp₀_wt, one_mul, subcube_cast_eq (jointPairs_card_le g i hp₀), hp₀_3]
      norm_num; ring
    have hrest_le :
        ∑ p ∈ (JointPairs g i).erase p₀, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
          ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 : ℝ) / 3) := by
      calc ∑ p ∈ (JointPairs g i).erase p₀, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ)
          ≤ ∑ p ∈ (JointPairs g i).erase p₀, ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_other
        _ = ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ (JointPairs g i).erase p₀,
              (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((3 : ℝ) / 4) * ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left hbol_rest (by positivity)
    linarith
  have hsum_nat :
      8 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card) ≤
        5 * 2 ^ (m - 1) := by
    have : ((8 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card) : ℕ) : ℝ) ≤
        ((5 * 2 ^ (m - 1) : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul]; push_cast; push_cast at hsum_R; linarith
    exact_mod_cast this
  have hA' := master_ineq_A' g hg i
  have hcard := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Case 5a/b (`|A| + |B| ≥ 4` for all `p ∈ JointPairs`, and `|CD1Pairs22| ≤ 2`)**:
Gives `2|C| + |D1| + |A1p| ≤ (2/3) · 2^(m-1)`, hence `4 * 2^m ≤ 3 * |G|`. -/
lemma case_cd1Pairs22_le_two_four_thirds (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hge4 : ∀ p ∈ JointPairs g i, 4 ≤ p.1.card + p.2.card)
    (h22 : (CD1Pairs22 g i).card ≤ 2) :
    4 * 2 ^ m ≤ 3 * Fintype.card G := by
  have hwt := weighted_joint_le_sum_subcubes g i h2a
  have hbol := jointPairs_bollobas g hg i
  have h22_sub : CD1Pairs22 g i ⊆ JointPairs g i :=
    Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_left
  -- On `JointPairs \ CD1Pairs22`, every pair has ratio `≤ 5/8` (for `pairWt * 2^(m-1-k)`).
  have hterm_other : ∀ p ∈ JointPairs g i \ CD1Pairs22 g i,
      ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
    intro p hp
    have hpJ : p ∈ JointPairs g i := (Finset.mem_sdiff.mp hp).1
    have hnot22 : p ∉ CD1Pairs22 g i := (Finset.mem_sdiff.mp hp).2
    have hle := jointPairs_card_le g i hpJ
    have h4p := hge4 p hpJ
    have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : p.1.card ≤ p.1.card + p.2.card)
    have hpow_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul, subcube_cast_eq hle]
    rcases jointPairs_card_cases g i hpJ with heq | h1 | h2
    · -- `|A| = |B| = s ≥ 3` (since `s = 2` would put `p ∈ CD1Pairs22`!).
      have hs3 : 3 ≤ p.1.card := by
        by_contra hlt
        have hs2 : p.1.card = 2 := by omega
        have hpCD : p ∈ CD1Pairs g i := by
          rcases Finset.mem_union.mp hpJ with h | h
          · exact h
          · have := (Finset.mem_filter.mp h).2.2.1; omega
        exact hnot22 (Finset.mem_filter.mpr ⟨hpCD, hs2, by omega⟩)
      have hrat := choose_even_le_five_sixteenths p.1.card hs3
      have hsum : p.1.card + p.2.card = 2 * p.1.card := by omega
      have hratR : (16 : ℝ) * ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (2 * p.1.card) : ℕ) : ℝ) := by exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, heq]
      rw [hpw, hsum]
      rw [hsum] at hch_pos hpow_pos
      have hbase : (2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc (2 : ℝ) * (((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 8) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) := by ring
    · -- `|A| = s + 1, |B| = s` (`s ≥ 2`, `pairWt = 1`), ratio `≤ 5/16 ≤ 5/8`.
      have hs2 : 2 ≤ p.2.card := by omega
      have hrat := choose_odd_le_five_sixteenths p.2.card hs2
      have hsym : Nat.choose (2 * p.2.card + 1) (p.2.card + 1) = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [← Nat.choose_symm (by omega : p.2.card ≤ 2 * p.2.card + 1)]; congr 1; omega
      have hsum : p.1.card + p.2.card = 2 * p.2.card + 1 := by omega
      have hch_eq : Nat.choose (p.1.card + p.2.card) p.1.card = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [hsum, h1, hsym]
      have hratR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hch_eq, hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 8) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
    · -- `|B| = s + 1, |A| = s` (`s ≥ 2`, `pairWt = 1`), ratio `≤ 5/16 ≤ 5/8`.
      have hs2 : 2 ≤ p.1.card := by omega
      have hrat := choose_odd_le_five_sixteenths p.1.card hs2
      have hsum : p.1.card + p.2.card = 2 * p.1.card + 1 := by omega
      have hratR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 8) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
  -- Split both sums into `CD1Pairs22` and `JointPairs \ CD1Pairs22`.
  have hsum_22 :
      ∑ p ∈ CD1Pairs22 g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
        ((CD1Pairs22 g i).card : ℝ) * (((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ)) := by
    have hcongr : ∀ p ∈ CD1Pairs22 g i,
        ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
          ((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      intro p hp
      have hle := jointPairs_card_le g i (h22_sub hp)
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Nat.cast_mul, subcube_cast_eq hle]
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, h1, h2]
      rw [hpw, h1, h2]; norm_num; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_22 :
      ∑ p ∈ CD1Pairs22 g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) =
        ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) := by
    have hcongr : ∀ p ∈ CD1Pairs22 g i,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) = (1 : ℝ) / 6 := by
      intro p hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [h1, h2, show Nat.choose (2 + 2) 2 = 6 by decide]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_rest :
      ∑ p ∈ JointPairs g i \ CD1Pairs22 g i,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) := by
    have hsp := Finset.sum_sdiff h22_sub
      (f := fun p => (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))
    linarith
  have hsum_R :
      ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card : ℕ) : ℝ) ≤
        ((2 : ℝ) / 3) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hwtR : ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card : ℕ) : ℝ) ≤
        ∑ p ∈ JointPairs g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hwt
    have hsp := Finset.sum_sdiff h22_sub
      (f := fun p => ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ))
    have hrest_le :
        ∑ p ∈ JointPairs g i \ CD1Pairs22 g i,
            ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) * (1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6)) := by
      calc ∑ p ∈ JointPairs g i \ CD1Pairs22 g i,
              ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ)
          ≤ ∑ p ∈ JointPairs g i \ CD1Pairs22 g i, ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_other
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ JointPairs g i \ CD1Pairs22 g i,
              (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              (1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_left hbol_rest (by positivity)
    have h22R : ((CD1Pairs22 g i).card : ℝ) ≤ 2 := by exact_mod_cast h22
    have hpow_nonneg : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  have hsum_nat :
      3 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card) ≤
        2 * 2 ^ (m - 1) := by
    have : ((3 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card) : ℕ) : ℝ) ≤
        ((2 * 2 ^ (m - 1) : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul]; push_cast; push_cast at hsum_R; linarith
    exact_mod_cast this
  have hA' := master_ineq_A' g hg i
  have hcard := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Case 5c (Branch 1 — `Super-Age2 ≥ 11/32`)**:
If `|A| + |B| ≥ 4` for all `p ∈ CD1Pairs`, `|CD1Pairs22| ≤ 3`, and `32 * |Age2| ≥ 11 * 2^(m-1)`,
then `2|C| + |D1| ≤ (11/16) · 2^(m-1)` and `master_ineq_B'` gives `4 * 2^m ≤ 3 * |G|`. -/
lemma case_age2_ge_eleven_thirtyseconds_four_thirds (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) (hm : 4 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hge4 : ∀ p ∈ CD1Pairs g i, 4 ≤ p.1.card + p.2.card)
    (h22 : (CD1Pairs22 g i).card ≤ 3)
    (hAge2 : 11 * 2 ^ (m - 1) ≤ 32 * (Age2Subsets g i).card) :
    4 * 2 ^ m ≤ 3 * Fintype.card G := by
  have hwt := weighted_cd1_le_sum_subcubes g i h2a
  have hbol : ∑ p ∈ CD1Pairs g i,
      (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤ 1 := by
    calc ∑ p ∈ CD1Pairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)
        ≤ ∑ p ∈ JointPairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => by positivity)
      _ ≤ 1 := jointPairs_bollobas g hg i
  have h22_sub : CD1Pairs22 g i ⊆ CD1Pairs g i := Finset.filter_subset _ _
  have hterm_other : ∀ p ∈ CD1Pairs g i \ CD1Pairs22 g i,
      ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
    intro p hp
    have hpCD : p ∈ CD1Pairs g i := (Finset.mem_sdiff.mp hp).1
    have hnot22 : p ∉ CD1Pairs22 g i := (Finset.mem_sdiff.mp hp).2
    have hle := jointPairs_card_le g i (Finset.mem_union_left _ hpCD)
    have h4p := hge4 p hpCD
    have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : p.1.card ≤ p.1.card + p.2.card)
    have hpow_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul, subcube_cast_eq hle]
    have hc := (Finset.mem_filter.mp hpCD).2.2.2
    by_cases heq : p.1.card = p.2.card
    · have hs3 : 3 ≤ p.1.card := by
        by_contra hlt
        exact hnot22 (Finset.mem_filter.mpr ⟨hpCD, by omega, by omega⟩)
      have hrat := choose_even_le_five_sixteenths p.1.card hs3
      have hsum : p.1.card + p.2.card = 2 * p.1.card := by omega
      have hratR : (16 : ℝ) * ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (2 * p.1.card) : ℕ) : ℝ) := by exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, heq]
      rw [hpw, hsum]
      rw [hsum] at hch_pos hpow_pos
      have hbase : (2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc (2 : ℝ) * (((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 8) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) := by ring
    · have h1 : p.1.card = p.2.card + 1 := by omega
      have hs2 : 2 ≤ p.2.card := by omega
      have hrat := choose_odd_le_five_sixteenths p.2.card hs2
      have hsym : Nat.choose (2 * p.2.card + 1) (p.2.card + 1) = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [← Nat.choose_symm (by omega : p.2.card ≤ 2 * p.2.card + 1)]; congr 1; omega
      have hsum : p.1.card + p.2.card = 2 * p.2.card + 1 := by omega
      have hch_eq : Nat.choose (p.1.card + p.2.card) p.1.card = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [hsum, h1, hsym]
      have hratR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hch_eq, hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, heq]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 8) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
  have hsum_22 :
      ∑ p ∈ CD1Pairs22 g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
        ((CD1Pairs22 g i).card : ℝ) * (((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ)) := by
    have hcongr : ∀ p ∈ CD1Pairs22 g i,
        ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
          ((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      intro p hp
      have hle := jointPairs_card_le g i (Finset.mem_union_left _ (h22_sub hp))
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Nat.cast_mul, subcube_cast_eq hle]
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, h1, h2]
      rw [hpw, h1, h2]; norm_num; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_22 :
      ∑ p ∈ CD1Pairs22 g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) =
        ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) := by
    have hcongr : ∀ p ∈ CD1Pairs22 g i,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) = (1 : ℝ) / 6 := by
      intro p hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [h1, h2, show Nat.choose (2 + 2) 2 = 6 by decide]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_rest :
      ∑ p ∈ CD1Pairs g i \ CD1Pairs22 g i,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) := by
    have hsp := Finset.sum_sdiff h22_sub
      (f := fun p => (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))
    linarith
  have hsum_R :
      ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card : ℕ) : ℝ) ≤
        ((11 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hwtR : ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card : ℕ) : ℝ) ≤
        ∑ p ∈ CD1Pairs g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hwt
    have hsp := Finset.sum_sdiff h22_sub
      (f := fun p => ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ))
    have hrest_le :
        ∑ p ∈ CD1Pairs g i \ CD1Pairs22 g i,
            ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) * (1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6)) := by
      calc ∑ p ∈ CD1Pairs g i \ CD1Pairs22 g i,
              ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ)
          ≤ ∑ p ∈ CD1Pairs g i \ CD1Pairs22 g i, ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_other
        _ = ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ CD1Pairs g i \ CD1Pairs22 g i,
              (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((5 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              (1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6)) :=
            mul_le_mul_of_nonneg_left hbol_rest (by positivity)
    have h22R : ((CD1Pairs22 g i).card : ℝ) ≤ 3 := by exact_mod_cast h22
    have hpow_nonneg : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  have hsum_nat :
      16 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card) ≤ 11 * 2 ^ (m - 1) := by
    have : ((16 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card) : ℕ) : ℝ) ≤
        ((11 * 2 ^ (m - 1) : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul]; push_cast; push_cast at hsum_R; linarith
    exact_mod_cast this
  have hB' := master_ineq_B' g hg i
  have hcard := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-- **Case 5c (Branch 2 — `|CD1Pairs33| ≤ 4`)**:
If `|A| + |B| ≥ 4` for all `p ∈ JointPairs`, `|CD1Pairs22| ≤ 3`, and `|CD1Pairs33| ≤ 4`,
then `2|C| + |D1| + |A1p| ≤ (85/128) · 2^(m-1)`, hence `683 * 2^m ≤ 512 * |G|` (`> 4/3`). -/
lemma case_cd1Pairs33_le_four_four_thirds (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hge4 : ∀ p ∈ JointPairs g i, 4 ≤ p.1.card + p.2.card)
    (h22 : (CD1Pairs22 g i).card ≤ 3)
    (h33 : (CD1Pairs33 g i).card ≤ 4) :
    683 * 2 ^ m ≤ 512 * Fintype.card G := by
  have hwt := weighted_joint_le_sum_subcubes g i h2a
  have hbol := jointPairs_bollobas g hg i
  have h22_sub : CD1Pairs22 g i ⊆ JointPairs g i :=
    Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_left
  have h33_sub : CD1Pairs33 g i ⊆ JointPairs g i :=
    Finset.Subset.trans (Finset.filter_subset _ _) Finset.subset_union_left
  have h22_disj_33 : Disjoint (CD1Pairs22 g i) (CD1Pairs33 g i) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have := (Finset.mem_filter.mp h1).2.1
    have := (Finset.mem_filter.mp h2).2.1
    omega
  let S23 := CD1Pairs22 g i ∪ CD1Pairs33 g i
  have hS23_sub : S23 ⊆ JointPairs g i := Finset.union_subset h22_sub h33_sub
  -- On `JointPairs \ S23`, every pair has ratio `≤ 70/128 = 35/64` (for `pairWt * 2^(m-1-k)`).
  have hterm_other : ∀ p ∈ JointPairs g i \ S23,
      ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
    intro p hp
    have hpJ : p ∈ JointPairs g i := (Finset.mem_sdiff.mp hp).1
    have hnot23 : p ∉ S23 := (Finset.mem_sdiff.mp hp).2
    have hnot22 : p ∉ CD1Pairs22 g i := fun h => hnot23 (Finset.mem_union_left _ h)
    have hnot33 : p ∉ CD1Pairs33 g i := fun h => hnot23 (Finset.mem_union_right _ h)
    have hle := jointPairs_card_le g i hpJ
    have h4p := hge4 p hpJ
    have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : p.1.card ≤ p.1.card + p.2.card)
    have hpow_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
    rw [Nat.cast_mul, subcube_cast_eq hle]
    rcases jointPairs_card_cases g i hpJ with heq | h1 | h2
    · -- `|A| = |B| = s ≥ 4` (since `s = 2` is in `CD1Pairs22`, `s = 3` is in `CD1Pairs33`).
      have hpCD : p ∈ CD1Pairs g i := by
        rcases Finset.mem_union.mp hpJ with h | h
        · exact h
        · have := (Finset.mem_filter.mp h).2.2.1; omega
      have hs4 : 4 ≤ p.1.card := by
        by_contra hlt
        have h23 : p.1.card = 2 ∨ p.1.card = 3 := by omega
        rcases h23 with h2' | h3'
        · exact hnot22 (Finset.mem_filter.mpr ⟨hpCD, h2', by omega⟩)
        · exact hnot33 (Finset.mem_filter.mpr ⟨hpCD, h3', by omega⟩)
      have hrat := choose_even_le_seventy_256 p.1.card hs4
      have hsum : p.1.card + p.2.card = 2 * p.1.card := by omega
      have hratR : (256 : ℝ) * ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) ≤
          (70 : ℝ) * ((2 ^ (2 * p.1.card) : ℕ) : ℝ) := by exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, heq]
      rw [hpw, hsum]
      rw [hsum] at hch_pos hpow_pos
      have hbase : (2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ) ≤
          ((70 : ℝ) / 128) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc (2 : ℝ) * (((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((2 : ℝ) / ((2 ^ (2 * p.1.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((70 : ℝ) / 128) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (2 * p.1.card) p.1.card : ℕ) : ℝ)) := by ring
    · -- `|A| = s + 1, |B| = s` (`s ≥ 2`, `pairWt = 1`), ratio `≤ 5/16 = 40/128 ≤ 70/128`.
      have hs2 : 2 ≤ p.2.card := by omega
      have hrat := choose_odd_le_five_sixteenths p.2.card hs2
      have hsym : Nat.choose (2 * p.2.card + 1) (p.2.card + 1) = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [← Nat.choose_symm (by omega : p.2.card ≤ 2 * p.2.card + 1)]; congr 1; omega
      have hsum : p.1.card + p.2.card = 2 * p.2.card + 1 := by omega
      have hch_eq : Nat.choose (p.1.card + p.2.card) p.1.card = Nat.choose (2 * p.2.card + 1) p.2.card := by
        rw [hsum, h1, hsym]
      have hratR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hch_eq, hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((70 : ℝ) / 128) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((70 : ℝ) / 128) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
    · -- `|B| = s + 1, |A| = s` (`s ≥ 2`, `pairWt = 1`), ratio `≤ 5/16 ≤ 70/128`.
      have hs2 : 2 ≤ p.1.card := by omega
      have hrat := choose_odd_le_five_sixteenths p.1.card hs2
      have hsum : p.1.card + p.2.card = 2 * p.1.card + 1 := by omega
      have hratR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by
        rw [hsum]; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      have hbase : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((70 : ℝ) / 128) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpow_pos hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((70 : ℝ) / 128) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
  have hsum_22 :
      ∑ p ∈ CD1Pairs22 g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
        ((CD1Pairs22 g i).card : ℝ) * (((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ)) := by
    have hcongr : ∀ p ∈ CD1Pairs22 g i,
        ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
          ((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      intro p hp
      have hle := jointPairs_card_le g i (h22_sub hp)
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Nat.cast_mul, subcube_cast_eq hle]
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, h1, h2]
      rw [hpw, h1, h2]; norm_num; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hsum_33 :
      ∑ p ∈ CD1Pairs33 g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
        ((CD1Pairs33 g i).card : ℝ) * (((1 : ℝ) / 32) * ((2 ^ (m - 1) : ℕ) : ℝ)) := by
    have hcongr : ∀ p ∈ CD1Pairs33 g i,
        ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
          ((1 : ℝ) / 32) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      intro p hp
      have hle := jointPairs_card_le g i (h33_sub hp)
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Nat.cast_mul, subcube_cast_eq hle]
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, h1, h2]
      rw [hpw, h1, h2]; norm_num; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_22 :
      ∑ p ∈ CD1Pairs22 g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) =
        ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) := by
    have hcongr : ∀ p ∈ CD1Pairs22 g i,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) = (1 : ℝ) / 6 := by
      intro p hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [h1, h2, show Nat.choose (2 + 2) 2 = 6 by decide]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_33 :
      ∑ p ∈ CD1Pairs33 g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) =
        ((CD1Pairs33 g i).card : ℝ) * ((1 : ℝ) / 20) := by
    have hcongr : ∀ p ∈ CD1Pairs33 g i,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) = (1 : ℝ) / 20 := by
      intro p hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [h1, h2, show Nat.choose (3 + 3) 3 = 20 by decide]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_rest :
      ∑ p ∈ JointPairs g i \ S23,
        (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) -
              ((CD1Pairs33 g i).card : ℝ) * ((1 : ℝ) / 20) := by
    have hsp := Finset.sum_sdiff hS23_sub
      (f := fun p => (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))
    have hu := Finset.sum_union h22_disj_33
      (f := fun p => (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))
    dsimp [S23] at hsp
    linarith
  have hsum_R :
      ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card : ℕ) : ℝ) ≤
        ((85 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hwtR : ((2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card : ℕ) : ℝ) ≤
        ∑ p ∈ JointPairs g i, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hwt
    have hsp := Finset.sum_sdiff hS23_sub
      (f := fun p => ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ))
    have hu := Finset.sum_union h22_disj_33
      (f := fun p => ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ))
    have hrest_le :
        ∑ p ∈ JointPairs g i \ S23,
            ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
          ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            (1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) -
                 ((CD1Pairs33 g i).card : ℝ) * ((1 : ℝ) / 20)) := by
      calc ∑ p ∈ JointPairs g i \ S23,
              ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ)
          ≤ ∑ p ∈ JointPairs g i \ S23, ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_other
        _ = ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ JointPairs g i \ S23,
              (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((70 : ℝ) / 128) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              (1 - ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 6) -
                   ((CD1Pairs33 g i).card : ℝ) * ((1 : ℝ) / 20)) :=
            mul_le_mul_of_nonneg_left hbol_rest (by positivity)
    have h22R : ((CD1Pairs22 g i).card : ℝ) ≤ 3 := by exact_mod_cast h22
    have h33R : ((CD1Pairs33 g i).card : ℝ) ≤ 4 := by exact_mod_cast h33
    have hpow_nonneg : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
    dsimp [S23] at hsp
    nlinarith
  have hsum_nat :
      128 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card) ≤
        85 * 2 ^ (m - 1) := by
    have : ((128 * (2 * (SameLayerSubsets g i).card + (D1Subsets g i).card + (A1pSubsets g i).card) : ℕ) : ℝ) ≤
        ((85 * 2 ^ (m - 1) : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul]; push_cast; push_cast at hsum_R; linarith
    exact_mod_cast this
  have hA' := master_ineq_A' g hg i
  have hcard := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  omega

/-! ### Section 2: Super-Age2 Theorem -/

omit [Fintype G] in
/-- **Super-Age2 Theorem**: for any `p = (A, B) ∈ CD1Pairs g i` and any `S ∈ HalfSubsets i`
disjoint from `B` with `¬ (A ⊆ S)`, we have `S ∈ Age2Subsets g i`. -/
lemma super_age2_mem (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p : Finset (Fin m) × Finset (Fin m)} (hp : p ∈ CD1Pairs g i)
    {S : Finset (Fin m)} (hShalf : S ∈ HalfSubsets i)
    (hSB : Disjoint S p.2) (hnotA : ¬ p.1 ⊆ S) :
    S ∈ Age2Subsets g i := by
  simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
  obtain ⟨⟨hA_sub, hB_sub⟩, hAB_disj, _, _, hA_le_B1, heqAB⟩ := hp
  have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
  have hiA : i ∉ p.1 := fun hi => (Finset.mem_erase.mp (hA_sub hi)).1 rfl
  have hiB : i ∉ p.2 := fun hi => (Finset.mem_erase.mp (hB_sub hi)).1 rfl
  obtain ⟨a₀, ha₀A, ha₀S⟩ : ∃ a₀ ∈ p.1, a₀ ∉ S := Finset.not_subset.mp hnotA
  have ha₀B : a₀ ∉ p.2 := Finset.disjoint_left.mp hAB_disj ha₀A
  have ha₀i : a₀ ≠ i := fun h => hiA (h ▸ ha₀A)
  let SP : Finset (Fin m) := S ∪ p.2
  have hSP_card : SP.card = S.card + p.2.card := Finset.card_union_of_disjoint hSB
  have hSP_sum : ssum g SP = ssum g S + ssum g p.2 := by
    dsimp [SP]; unfold ssum; exact Finset.sum_union hSB
  have ha₀SP : a₀ ∉ SP := by simp [SP, ha₀S, ha₀B]
  -- (1) `2 • a_i + Φ(S) ∉ SigmaSet g`
  have hnot2 : 2 • diff g i + ssum g S ∉ SigmaSet g := by
    intro hmem
    have hH := (two_smul_add_mem_sigma_iff_halfCube g hg i hShalf).mp hmem
    rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hTle : T.card ≤ S.card := level_drop g hg i hiS hiT hTeq.symm
    let d : Fin m → ℤ := fun k =>
      (if k ∈ T then 1 else 0) + (if k ∈ p.1 then 1 else 0) - (if k ∈ SP then 1 else 0)
    have hd_ge : ∀ k, (-1 : ℤ) ≤ d k := fun k => by dsimp [d]; split_ifs <;> omega
    have hd_sum : ∑ k, d k ≤ 1 := by
      have h1 : ∑ k, d k = (T.card : ℤ) + (p.1.card : ℤ) - (SP.card : ℤ) := by
        simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      omega
    have hd_rel : ∑ k, d k • diff g k = 0 := by
      have h1 : ∑ k, d k • diff g k = ssum g T + ssum g p.1 - ssum g SP := by
        simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, ssum]
      rw [h1, hSP_sum, hTeq]
      calc (2 • diff g i + ssum g S) + ssum g p.1 - (ssum g S + ssum g p.2)
          = (2 • diff g i + ssum g p.1) - ssum g p.2 := by abel
        _ = 0 := by rw [heqAB, sub_self]
    have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel a₀
    dsimp [d] at hd0
    simp only [ha₀A, ha₀SP, ↓reduceIte] at hd0
    split_ifs at hd0 <;> omega
  -- (2) `3 • a_i + Φ(S) ∉ SigmaSet g`
  have hnot3 : 3 • diff g i + ssum g S ∉ SigmaSet g := by
    intro hmem
    have hH := three_smul_add_mem_halfCube_of_exit g i hnot2 hmem
    rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
    have hstep : ssum g S + (2 + 1) • diff g i = ssum g T := by
      rw [show (2 + 1 : ℕ) = 3 by rfl, add_comm, ← hTeq]
    have hdrop := multi_step_level_drop g hg i (L := 2) (by omega) hstep
    let SPi : Finset (Fin m) := insert i SP
    have hiSP : i ∉ SP := by simp [SP, hiS, hiB]
    have hSPi_card : SPi.card = SP.card + 1 := Finset.card_insert_of_notMem hiSP
    have hSPi_sum : ssum g SPi = diff g i + ssum g SP := by
      dsimp [SPi]; unfold ssum; exact Finset.sum_insert hiSP
    have ha₀SPi : a₀ ∉ SPi := by simp [SPi, ha₀i, ha₀SP]
    let d : Fin m → ℤ := fun k =>
      (if k ∈ T then 1 else 0) + (if k ∈ p.1 then 1 else 0) - (if k ∈ SPi then 1 else 0)
    have hd_ge : ∀ k, (-1 : ℤ) ≤ d k := fun k => by dsimp [d]; split_ifs <;> omega
    have hd_sum : ∑ k, d k ≤ 1 := by
      have h1 : ∑ k, d k = (T.card : ℤ) + (p.1.card : ℤ) - (SPi.card : ℤ) := by
        simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      omega
    have hd_rel : ∑ k, d k • diff g k = 0 := by
      have h1 : ∑ k, d k • diff g k = ssum g T + ssum g p.1 - ssum g SPi := by
        simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, ssum]
      rw [h1, hSPi_sum, hSP_sum, hTeq]
      have h3 : 3 • diff g i = diff g i + 2 • diff g i := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      rw [h3]
      calc (diff g i + 2 • diff g i + ssum g S) + ssum g p.1 - (diff g i + (ssum g S + ssum g p.2))
          = (2 • diff g i + ssum g p.1) - ssum g p.2 := by abel
        _ = 0 := by rw [heqAB, sub_self]
    have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel a₀
    dsimp [d] at hd0
    simp only [ha₀A, ha₀SPi, ↓reduceIte] at hd0
    split_ifs at hd0 <;> omega
  exact Finset.mem_filter.mpr ⟨hShalf, hnot2, hnot3⟩

/-! ### Section 4: Universal Multi-Direction Potential `wDist` and `Q₁₁` Weight-2 Coupling -/

/-- Set of path weights `|S| + ∑ c_j - 1` reaching `z` from `Σ` by a nonzero nonnegative
combination of the `m` generators `diff g j`. -/
def ReachWt (g : Fin (m + 1) → G) (z : G) : Set ℕ :=
  { w | ∃ (S : Finset (Fin m)) (c : Fin m → ℕ),
      1 ≤ ∑ j, c j ∧ ssum g S + ∑ j, c j • diff g j = z ∧ w = S.card + ∑ j, c j - 1 }

/-- **Universal Multi-Direction Shortest-Path Potential** `wDist g : G → ℕ`:
equals `|S|` on `Σ = SigmaSet g`, equals `sInf (ReachWt g z)` on `E = G \ Σ` (which is `0` on
cosets unreachable from `Σ`, where `Δ_i wDist = 0` identically). -/
noncomputable def wDist (g : Fin (m + 1) → G) (z : G) : ℕ :=
  if hz : z ∈ SigmaSet g then (Classical.choose (Finset.mem_image.mp hz)).card
  else sInf (ReachWt g z)

omit [Fintype G] in
lemma wDist_ssum (g : Fin (m + 1) → G) (hg : ValidTuple g) (S : Finset (Fin m)) :
    wDist g (ssum g S) = S.card := by
  have hmem : ssum g S ∈ SigmaSet g := Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩
  simp only [wDist, hmem, ↓reduceDIte]
  have hspec := Classical.choose_spec (Finset.mem_image.mp hmem)
  exact congrArg Finset.card (ssum_injective g hg hspec.2)

omit [Fintype G] in
lemma wDist_of_notMem (g : Fin (m + 1) → G) {z : G} (hz : z ∉ SigmaSet g) :
    wDist g z = sInf (ReachWt g z) := by
  simp only [wDist, hz, ↓reduceDIte]

omit [DecidableEq G] in
/-- If `z + diff g i` is reachable from `Σ` via `ReachWt`, then so is `z` (using finite group
exponent `|G|`). -/
lemma reachWt_nonempty_of_add (g : Fin (m + 1) → G) (i : Fin m) {z : G}
    (h : (ReachWt g (z + diff g i)).Nonempty) : (ReachWt g z).Nonempty := by
  rcases h with ⟨w, S, c, hc_pos, hsum, rfl⟩
  let ord := Fintype.card G
  have hord_pos : 0 < ord := Fintype.card_pos
  let c' : Fin m → ℕ := fun j => c j + if j = i then ord - 1 else 0
  have hc'_sum : ∑ j, c' j = ∑ j, c j + (ord - 1) := by
    simp [c', Finset.sum_add_distrib]
  refine ⟨S.card + ∑ j, c' j - 1, S, c', by omega, ?_, rfl⟩
  have hterm : ∑ j : Fin m, (if j = i then ord - 1 else 0) • diff g j = (ord - 1) • diff g i := by
    have h1 : ∀ j : Fin m, (if j = i then ord - 1 else 0) • diff g j =
        if j = i then (ord - 1) • diff g i else 0 := fun j => by split_ifs with h <;> simp [h]
    simp [h1]
  have hdiff : ∑ j, c' j • diff g j = (∑ j, c j • diff g j) + (ord - 1) • diff g i := by
    simp only [c', add_nsmul, Finset.sum_add_distrib, hterm]
  rw [hdiff, ← add_assoc, hsum, add_assoc]
  have hord_eq : diff g i + (ord - 1) • diff g i = 0 := by
    calc diff g i + (ord - 1) • diff g i
        = 1 • diff g i + (ord - 1) • diff g i := by rw [one_nsmul]
      _ = (1 + (ord - 1)) • diff g i := (add_nsmul (diff g i) 1 (ord - 1)).symm
      _ = ord • diff g i := by congr 1; omega
      _ = 0 := card_nsmul_eq_zero
  rw [hord_eq, add_zero]

/-- On `E_stay` (`z ∉ Σ`, `z + a_i ∉ Σ`), `wDist` increases by at most `1`. -/
lemma wDist_add_le_succ (g : Fin (m + 1) → G) (i : Fin m) {z : G}
    (hz : z ∉ SigmaSet g) (hzi : z + diff g i ∉ SigmaSet g) :
    wDist g (z + diff g i) ≤ wDist g z + 1 := by
  rw [wDist_of_notMem g hz, wDist_of_notMem g hzi]
  by_cases hne : (ReachWt g z).Nonempty
  · have hmem := Nat.sInf_mem hne
    rcases hmem with ⟨S, c, hc_pos, hsum, hwt⟩
    let c' : Fin m → ℕ := fun j => c j + if j = i then 1 else 0
    have hc'_sum : ∑ j, c' j = ∑ j, c j + 1 := by simp [c', Finset.sum_add_distrib]
    have hmem' : sInf (ReachWt g z) + 1 ∈ ReachWt g (z + diff g i) := by
      refine ⟨S, c', by omega, ?_, by omega⟩
      have hterm : ∑ j : Fin m, (if j = i then (1 : ℕ) else 0) • diff g j = diff g i := by
        have h1 : ∀ j : Fin m, (if j = i then (1 : ℕ) else 0) • diff g j =
            if j = i then diff g i else 0 := fun j => by split_ifs with h <;> simp [h]
        simp [h1]
      have hdiff : ∑ j, c' j • diff g j = (∑ j, c j • diff g j) + diff g i := by
        simp only [c', add_nsmul, Finset.sum_add_distrib, hterm]
      rw [hdiff, ← add_assoc, hsum]
    exact Nat.sInf_le hmem'
  · have hne' : ¬ (ReachWt g (z + diff g i)).Nonempty :=
      fun h => hne (reachWt_nonempty_of_add g i h)
    rw [Set.not_nonempty_iff_eq_empty.mp hne', Nat.sInf_empty]
    omega

omit [Fintype G] in
/-- One-step upper bound from `Σ`: if `2 • diff g v + ssum g S' ∉ SigmaSet g` (`v ∉ S'`),
then `wDist g (2 • diff g v + ssum g S') ≤ S'.card + 1`. -/
lemma wDist_two_smul_le (g : Fin (m + 1) → G) (v : Fin m) {S' : Finset (Fin m)}
    (hv : v ∉ S') (hnot : 2 • diff g v + ssum g S' ∉ SigmaSet g) :
    wDist g (2 • diff g v + ssum g S') ≤ S'.card + 1 := by
  rw [wDist_of_notMem g hnot]
  let c : Fin m → ℕ := fun j => if j = v then 1 else 0
  have hc_sum : ∑ j, c j = 1 := by simp [c]
  have hmem : S'.card + 1 ∈ ReachWt g (2 • diff g v + ssum g S') := by
    refine ⟨insert v S', c, by omega, ?_, ?_⟩
    · have h1 : ssum g (insert v S') = diff g v + ssum g S' := by
        unfold ssum; exact Finset.sum_insert hv
      have h2 : ∑ j, c j • diff g j = diff g v := by
        have h : ∀ j : Fin m, c j • diff g j = if j = v then diff g v else 0 :=
          fun j => by dsimp [c]; split_ifs with h <;> simp [h]
        simp [h]
      rw [h1, h2, two_nsmul]; abel
    · rw [Finset.card_insert_of_notMem hv, hc_sum]; omega
  exact Nat.sInf_le hmem

/-- **Return-step soundness (`E_ret`)**: if `z ∉ Σ` and `z + diff g i = ssum g T`,
then `T.card ≤ wDist g z` (so `Δ_i wDist(z) ≤ 0`). -/
lemma wDist_ret_ge (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {z : G} {T : Finset (Fin m)} (hz : z ∉ SigmaSet g) (hret : z + diff g i = ssum g T) :
    T.card ≤ wDist g z := by
  rw [wDist_of_notMem g hz]
  have hai_ne : diff g i ≠ 0 := by
    intro h0; rw [h0, add_zero] at hret
    exact hz (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hret.symm⟩)
  let ord := Fintype.card G
  have hord_pos : 0 < ord := Fintype.card_pos
  have hord_ne1 : ord ≠ 1 := by
    intro h1
    have h0 : ord • diff g i = 0 := card_nsmul_eq_zero
    rw [h1, one_nsmul] at h0
    exact hai_ne h0
  have hne : (ReachWt g z).Nonempty := by
    let c0 : Fin m → ℕ := fun j => if j = i then ord - 1 else 0
    have hc0_sum : ∑ j, c0 j = ord - 1 := by simp [c0]
    refine ⟨T.card + (ord - 1) - 1, T, c0, by omega, ?_, by rw [hc0_sum]⟩
    have hdiff : ∑ j, c0 j • diff g j = (ord - 1) • diff g i := by
      have h : ∀ j : Fin m, c0 j • diff g j = if j = i then (ord - 1) • diff g i else 0 :=
        fun j => by dsimp [c0]; split_ifs with h <;> simp [h]
      simp [h]
    rw [hdiff, ← hret, add_assoc]
    have hord_eq : diff g i + (ord - 1) • diff g i = 0 := by
      calc diff g i + (ord - 1) • diff g i
          = 1 • diff g i + (ord - 1) • diff g i := by rw [one_nsmul]
        _ = (1 + (ord - 1)) • diff g i := (add_nsmul (diff g i) 1 (ord - 1)).symm
        _ = ord • diff g i := by congr 1; omega
        _ = 0 := card_nsmul_eq_zero
    rw [hord_eq, add_zero]
  -- Take the minimizing witness `(S, c)` for `sInf (ReachWt g z)`.
  obtain ⟨S, c, hc_pos, hsum, hwt⟩ := Nat.sInf_mem hne
  let d : Fin m → ℤ := fun j =>
    (c j : ℤ) + (if j = i then 1 else 0) + (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)
  have hd_ge : ∀ j, (-1 : ℤ) ≤ d j := fun j => by dsimp [d]; split_ifs <;> omega
  have hd_rel : ∑ j, d j • diff g j = 0 := by
    have h1 : ∑ j, d j • diff g j =
        (∑ j, c j • diff g j) + diff g i + ssum g S - ssum g T := by
      simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, ssum]
    rw [h1, ← hret]
    calc (∑ j, c j • diff g j) + diff g i + ssum g S - (z + diff g i)
        = (ssum g S + ∑ j, c j • diff g j) - z := by abel
      _ = 0 := by rw [hsum, sub_self]
  -- If `∑ d ≤ 1`, then `no_valid_relation` forces `d = 0`, whence `z = ssum g (T.erase i) ∈ Σ`!
  have hd_sum_ge2 : 2 ≤ ∑ j, d j := by
    by_contra hlt
    have hd0 := no_valid_relation g hg d hd_ge (by omega) hd_rel
    have hi_eq := hd0 i
    dsimp [d] at hi_eq
    have hiT : i ∈ T := by
      by_contra hni; simp only [hni, ↓reduceIte] at hi_eq; split_ifs at hi_eq <;> omega
    have hT_eq : ssum g T = diff g i + ssum g (T.erase i) := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
    have hz_eq : z = ssum g (T.erase i) := by
      have hadd : z + diff g i = ssum g (T.erase i) + diff g i := by
        rw [hret, hT_eq, add_comm]
      exact add_right_cancel hadd
    exact hz (Finset.mem_image.mpr ⟨T.erase i, Finset.mem_univ _, hz_eq.symm⟩)
  have hd_sum_eq : ∑ j, d j = ((∑ j, c j : ℕ) : ℤ) + 1 + (S.card : ℤ) - (T.card : ℤ) := by
    simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  omega

/-- The four quarters of `HalfSubsets i` determined by membership of `u, v ∈ Fin m \ {i}`. -/
def Q00 (i u v : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S => u ∉ S ∧ v ∉ S

def Q10 (i u v : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S => u ∈ S ∧ v ∉ S

def Q01 (i u v : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S => u ∉ S ∧ v ∈ S

def Q11 (i u v : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S => u ∈ S ∧ v ∈ S

omit [Fintype G] in
lemma card_q00_eq (i u v : Fin m) (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v) :
    (Q00 i u v).card = 2 ^ (m - 3) := by
  let W := ((Finset.univ.erase i).erase u).erase v
  have hW_card : W.card = m - 3 := by
    have hu1 : u ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
    have hv1 : v ∈ (Finset.univ.erase i).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hu1,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have heq : Q00 i u v = W.powerset := by
    ext S
    simp only [Q00, HalfSubsets, W, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase]
    constructor
    · rintro ⟨hi, hu, hv⟩ x hx
      exact ⟨fun h => hv (h ▸ hx), fun h => hu (h ▸ hx), fun h => hi (h ▸ hx), trivial⟩
    · intro h
      exact ⟨fun hi => (h hi).2.2.1 rfl, fun hu => (h hu).2.1 rfl, fun hv => (h hv).1 rfl⟩
  rw [heq, Finset.card_powerset, hW_card]

omit [Fintype G] in
lemma card_q01_eq (i u v : Fin m) (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v) :
    (Q01 i u v).card = 2 ^ (m - 3) := by
  rw [← card_q00_eq i u v hui hvi huv]
  refine Finset.card_bij (fun S _ => S.erase v) ?_ ?_ ?_
  · intro S hS
    simp only [Q01, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Q00, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hS.1 (Finset.mem_of_mem_erase h),
      fun h => hS.2.1 (Finset.mem_of_mem_erase h), Finset.notMem_erase v S⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hv1 : v ∈ S₁ := (Finset.mem_filter.mp hS₁).2.2
    have hv2 : v ∈ S₂ := (Finset.mem_filter.mp hS₂).2.2
    rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
  · intro S' hS'
    simp only [Q00, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    refine ⟨insert v S', ?_, Finset.erase_insert hS'.2.2⟩
    simp only [Q01, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨by rintro (h | h); exact hvi h.symm; exact hS'.1 h,
      by rintro (h | h); exact huv h; exact hS'.2.1 h, Or.inl trivial⟩

omit [Fintype G] in
lemma card_q11_eq (i u v : Fin m) (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v) :
    (Q11 i u v).card = 2 ^ (m - 3) := by
  rw [← card_q01_eq i u v hui hvi huv]
  refine Finset.card_bij (fun S _ => S.erase u) ?_ ?_ ?_
  · intro S hS
    simp only [Q11, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    simp only [Q01, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => hS.1 (Finset.mem_of_mem_erase h), Finset.notMem_erase u S,
      Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩⟩
  · intro S₁ hS₁ S₂ hS₂ heq
    have hu1 : u ∈ S₁ := (Finset.mem_filter.mp hS₁).2.1
    have hu2 : u ∈ S₂ := (Finset.mem_filter.mp hS₂).2.1
    rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, heq]
  · intro S' hS'
    simp only [Q01, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and] at hS'
    refine ⟨insert u S', ?_, Finset.erase_insert hS'.2.1⟩
    simp only [Q11, HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨by rintro (h | h); exact hui h.symm; exact hS'.1 h, Or.inl trivial, Or.inr hS'.2.2⟩

/-- **Multi-Direction `wDist` Coupling on `Q₁₁` (Lemma 4, Part 1)**:
When `2 • diff g i + diff g u = diff g v` (`i, u, v` pairwise distinct), every `S ∈ Q₁₁(i, u, v)`
contributes weight `≥ 2` to `|G| - 2^m` via `wDist` (whether `2a_i + Φ(S)` lands in `Σ` or `E`),
simultaneously with `|D1 ∩ Q01| + 2|D2 ∩ Q01| + |A1le ∩ Q01|`. -/
lemma wDist_q11_le_excess (g : Fin (m + 1) → G) (hg : ValidTuple g) (i u v : Fin m)
    (_hui : u ≠ i) (_hvi : v ≠ i) (huv : u ≠ v)
    (h11 : 2 • diff g i + diff g u = diff g v) :
    2 * (Q11 i u v).card + (D1Subsets g i ∩ Q01 i u v).card +
      2 * (D2Subsets g i ∩ Q01 i u v).card + (A1leSubsets g i ∩ Q01 i u v).card ≤
        Fintype.card G - 2 ^ m := by
  classical
  let a := diff g i
  let Δ : G → ℤ := fun z => (wDist g (z + a) : ℤ) - (wDist g z : ℤ)
  -- Telescoping sum over `G` is 0.
  have htele : ∑ z : G, Δ z = 0 := by
    have hshift : ∑ z : G, (wDist g (z + a) : ℤ) = ∑ z : G, (wDist g z : ℤ) :=
      Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
    simp [Δ, Finset.sum_sub_distrib, hshift]
  -- Partition `G` into `H0 = HalfCube g i`, `H1`, `E_ret`, `E_stay`.
  let H0 := HalfCube g i
  let H1 := (HalfSubsets i).image fun S => ssum g S + a
  let E_all := Finset.univ.filter fun z : G => z ∉ SigmaSet g
  let E_ret := E_all.filter fun z : G => z + a ∈ SigmaSet g
  let E_stay := E_all.filter fun z : G => z + a ∉ SigmaSet g
  have hSigma_eq : SigmaSet g = H0 ∪ H1 := by
    ext z
    simp only [SigmaSet, H0, H1, HalfCube, HalfSubsets, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, rfl⟩
      by_cases hiS : i ∈ S
      · right
        refine ⟨S.erase i, Finset.notMem_erase i S, ?_⟩
        unfold ssum; rw [← Finset.add_sum_erase _ _ hiS, add_comm]
      · left; exact ⟨S, hiS, rfl⟩
    · rintro (⟨S, _, rfl⟩ | ⟨S, hiS, rfl⟩)
      · exact ⟨S, rfl⟩
      · refine ⟨insert i S, ?_⟩
        unfold ssum; rw [Finset.sum_insert hiS, add_comm]
  have hH01_disj : Disjoint H0 H1 := by
    rw [Finset.disjoint_left]
    intro z h0 h1
    rcases Finset.mem_image.mp h0 with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨T, hT, hEq⟩
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hiT : i ∉ T := (Finset.mem_filter.mp hT).2
    have hT' : ssum g (insert i T) = ssum g S := by
      unfold ssum; rw [Finset.sum_insert hiT, add_comm]; exact hEq
    have hset := ssum_injective g hg hT'
    exact hiS (hset ▸ Finset.mem_insert_self i T)
  have hE_disj : Disjoint E_ret E_stay := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hE_union : E_all = E_ret ∪ E_stay := by
    ext z; simp only [E_ret, E_stay, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h; by_cases h' : z + a ∈ SigmaSet g; exact Or.inl ⟨h, h'⟩; exact Or.inr ⟨h, h'⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hSE_disj : Disjoint (SigmaSet g) E_all := by
    rw [Finset.disjoint_left]; intro z h1 h2; exact (Finset.mem_filter.mp h2).2 h1
  have hG_union : (Finset.univ : Finset G) = SigmaSet g ∪ E_all := by
    ext z; simp only [E_all, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => em _, fun _ => trivial⟩
  have hE_card : E_all.card = Fintype.card G - 2 ^ m := by
    have h1 := Finset.card_union_of_disjoint hSE_disj
    rw [← hG_union, Finset.card_univ, card_sigmaSet g hg] at h1
    omega
  -- Split `∑ z : G, Δ z` into `H0`, `H1`, `E_ret`, `E_stay`.
  have hsum_split : ∑ z : G, Δ z =
      (∑ z ∈ H0, Δ z) + (∑ z ∈ H1, Δ z) + (∑ z ∈ E_ret, Δ z) + (∑ z ∈ E_stay, Δ z) := by
    calc ∑ z : G, Δ z = ∑ z ∈ SigmaSet g ∪ E_all, Δ z := by rw [← hG_union]
      _ = (∑ z ∈ SigmaSet g, Δ z) + ∑ z ∈ E_all, Δ z := Finset.sum_union hSE_disj
      _ = ((∑ z ∈ H0, Δ z) + ∑ z ∈ H1, Δ z) + ((∑ z ∈ E_ret, Δ z) + ∑ z ∈ E_stay, Δ z) := by
            rw [hSigma_eq, Finset.sum_union hH01_disj, hE_union, Finset.sum_union hE_disj]
      _ = (∑ z ∈ H0, Δ z) + (∑ z ∈ H1, Δ z) + (∑ z ∈ E_ret, Δ z) + (∑ z ∈ E_stay, Δ z) := by ring
  -- (1) `∑_{H0} Δ = 2^(m - 1)` = `(HalfSubsets i).card`.
  have hH0_sum : ∑ z ∈ H0, Δ z = ∑ _S ∈ HalfSubsets i, (1 : ℤ) := by
    rw [show H0 = (HalfSubsets i).image (ssum g) from rfl,
      Finset.sum_image (fun S₁ _ S₂ _ h => ssum_injective g hg h)]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hadd : ssum g S + a = ssum g (insert i S) := by
      unfold ssum; rw [Finset.sum_insert hiS, add_comm]
    dsimp [Δ]; rw [hadd, wDist_ssum g hg, wDist_ssum g hg, Finset.card_insert_of_notMem hiS]
    push_cast; ring
  -- (2) `∑_{E_stay} Δ ≤ E_stay.card`.
  have hEstay_sum : ∑ z ∈ E_stay, Δ z ≤ (E_stay.card : ℤ) := by
    calc ∑ z ∈ E_stay, Δ z ≤ ∑ _z ∈ E_stay, (1 : ℤ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have h1 : z ∉ SigmaSet g := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
          have h2 : z + a ∉ SigmaSet g := (Finset.mem_filter.mp hz).2
          have hle := wDist_add_le_succ g i h1 h2
          dsimp only [Δ, a]; omega
      _ = (E_stay.card : ℤ) := by simp
  -- (3) `∑_{E_ret} Δ ≤ ∑_{S ∈ A1le ∩ Q01} Δ (2a + Φ(S))` (since every `z ∈ E_ret` has `Δ z ≤ 0`).
  let A1leQ01 := A1leSubsets g i ∩ Q01 i u v
  let A1leImg := A1leQ01.image fun S => 2 • a + ssum g S
  have hA1leImg_sub : A1leImg ⊆ E_ret := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
    have hA1 := (Finset.mem_inter.mp hS).1
    obtain ⟨_, hnot2, T, _, h3eq, _⟩ := Finset.mem_filter.mp hA1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot2⟩, ?_⟩
    have h3 : 2 • a + ssum g S + a = 3 • a + ssum g S := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]; abel
    rw [h3, h3eq]
    exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
  have hEret_nonpos : ∀ z ∈ E_ret, Δ z ≤ 0 := by
    intro z hz
    have hnot : z ∉ SigmaSet g := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hmem : z + a ∈ SigmaSet g := (Finset.mem_filter.mp hz).2
    rcases Finset.mem_image.mp hmem with ⟨T, _, hTeq⟩
    have hge := wDist_ret_ge g hg i hnot hTeq.symm
    dsimp [Δ]; rw [← hTeq, wDist_ssum g hg]; omega
  have hEret_sum : ∑ z ∈ E_ret, Δ z ≤ ∑ S ∈ A1leQ01, Δ (2 • a + ssum g S) := by
    have h1 : ∑ z ∈ E_ret, Δ z ≤ ∑ z ∈ A1leImg, Δ z := by
      rw [← Finset.sum_sdiff hA1leImg_sub]
      have hrem : ∑ z ∈ E_ret \ A1leImg, Δ z ≤ 0 :=
        Finset.sum_nonpos fun z hz => hEret_nonpos z (Finset.mem_sdiff.mp hz).1
      linarith
    have hinj : Set.InjOn (fun S => 2 • a + ssum g S) A1leQ01 := fun S₁ _ S₂ _ h =>
      ssum_injective g hg (add_left_cancel h)
    rw [Finset.sum_image hinj] at h1
    exact h1
  -- (4) `∑_{H1} Δ = ∑_{S ∈ HalfSubsets i} Δ (Φ(S) + a)`.
  have hH1_sum : ∑ z ∈ H1, Δ z = ∑ S ∈ HalfSubsets i, Δ (ssum g S + a) := by
    rw [show H1 = (HalfSubsets i).image (fun S => ssum g S + a) from rfl]
    exact Finset.sum_image fun S₁ _ S₂ _ h => ssum_injective g hg (add_right_cancel h)
  -- Helper: `|ExitSubsets g i| = |E_ret|` (bijection `z ↦ z + a` maps `H1` into `Σ ∪ E`;
  -- actually `E_ret` and `ExitSubsets` have the same cardinality!).
  have hExit_eq_Eret : (ExitSubsets g i).card = E_ret.card := by
    -- Bijection `z ↦ z + a` maps `SigmaSet g` (size `2^m`) to `SigmaSet g` minus `H1→E` plus `E_ret`:
    -- Formally, `(SigmaSet g).image (· + a) ∩ E_all` has size `|ExitSubsets|` and
    -- `(E_all).image (· + a) ∩ SigmaSet g` has size `|E_ret|`, and both equal `|SigmaSet \ image SigmaSet|`.
    let T_a : G ≃ G := Equiv.addRight a
    have hcard_img : (SigmaSet g).card = ((SigmaSet g).image T_a).card :=
      (Finset.card_image_of_injective _ T_a.injective).symm
    have h1 : ((SigmaSet g).image T_a \ SigmaSet g).card =
        (SigmaSet g \ (SigmaSet g).image T_a).card := by
      have ha := Finset.card_sdiff_add_card_inter ((SigmaSet g).image T_a) (SigmaSet g)
      have hb := Finset.card_sdiff_add_card_inter (SigmaSet g) ((SigmaSet g).image T_a)
      rw [Finset.inter_comm] at hb
      omega
    have hleft : ((SigmaSet g).image T_a \ SigmaSet g).card = (ExitSubsets g i).card := by
      have heq : (SigmaSet g).image T_a \ SigmaSet g = (ExitSubsets g i).image (fun S => 2 • a + ssum g S) := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_image, ExitSubsets, Finset.mem_filter]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hnot⟩
          rw [hSigma_eq, Finset.mem_union] at hw
          rcases hw with hw0 | hw1
          · exfalso; apply hnot
            rcases Finset.mem_image.mp hw0 with ⟨S, hS, rfl⟩
            have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
            refine Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, ?_⟩
            unfold ssum; rw [Finset.sum_insert hiS, add_comm]; rfl
          · rcases Finset.mem_image.mp hw1 with ⟨S, hS, rfl⟩
            have h2eq : T_a (ssum g S + a) = 2 • a + ssum g S := by
              change ssum g S + a + a = 2 • a + ssum g S
              rw [two_nsmul]; abel
            refine ⟨S, ⟨hS, fun hH => hnot ?_⟩, h2eq.symm⟩
            rw [h2eq]
            exact (two_smul_add_mem_sigma_iff_halfCube g hg i hS).mpr hH
        · rintro ⟨S, ⟨hS, hnotH⟩, rfl⟩
          refine ⟨⟨ssum g S + a, ?_, ?_⟩, fun hmem => hnotH ((two_smul_add_mem_sigma_iff_halfCube g hg i hS).mp hmem)⟩
          · rw [hSigma_eq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨S, hS, rfl⟩)
          · change ssum g S + a + a = 2 • a + ssum g S; rw [two_nsmul]; abel
      rw [heq, Finset.card_image_of_injective _ (fun S₁ S₂ h => ssum_injective g hg (add_left_cancel h))]
    have hright : (SigmaSet g \ (SigmaSet g).image T_a).card = E_ret.card := by
      have heq : SigmaSet g \ (SigmaSet g).image T_a = E_ret.image T_a := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_image, E_ret, E_all, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hzS, hnot⟩
          refine ⟨z - a, ⟨fun hmem => hnot ⟨z - a, hmem, by change z - a + a = z; abel⟩, ?_⟩,
            by change z - a + a = z; abel⟩
          simpa [sub_add_cancel] using hzS
        · rintro ⟨w, ⟨hnotw, hwa⟩, rfl⟩
          refine ⟨hwa, ?_⟩
          rintro ⟨w', hw', heq'⟩
          exact hnotw (T_a.injective heq' ▸ hw')
      rw [heq, Finset.card_image_of_injective _ T_a.injective]
    omega
  -- Combine `H0 + H1 + A1leImg` into a single sum over `S ∈ HalfSubsets i`!
  let f : Finset (Fin m) → ℤ := fun S =>
    1 + Δ (ssum g S + a) + (if S ∈ A1leQ01 then Δ (2 • a + ssum g S) else 0)
  have hcomb : (∑ z ∈ H0, Δ z) + (∑ z ∈ H1, Δ z) + ∑ S ∈ A1leQ01, Δ (2 • a + ssum g S) =
      ∑ S ∈ HalfSubsets i, f S := by
    have hA1_sub : A1leQ01 ⊆ HalfSubsets i :=
      Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _)
    have hite : ∑ S ∈ HalfSubsets i, (if S ∈ A1leQ01 then Δ (2 • a + ssum g S) else 0) =
        ∑ S ∈ A1leQ01, Δ (2 • a + ssum g S) := by
      rw [← Finset.sum_filter]
      congr 1; ext S; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hA1_sub h
    rw [hH0_sum, hH1_sum, ← hite]
    simp only [f, Finset.sum_add_distrib]
  -- Pointwise upper bound on `f S` for EVERY `S ∈ HalfSubsets i`!
  let bound : Finset (Fin m) → ℤ := fun S =>
    (if S ∈ ExitSubsets g i then (1 : ℤ) else 0) -
    (if S ∈ Q11 i u v then 2 else 0) -
    (if S ∈ D1Subsets g i ∩ Q01 i u v then 1 else 0) -
    (if S ∈ D2Subsets g i ∩ Q01 i u v then 2 else 0) -
    (if S ∈ A1leQ01 then 1 else 0)
  have hf_le : ∀ S ∈ HalfSubsets i, f S ≤ bound S := by
    intro S hS
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hS1_eq : ssum g S + a = ssum g (insert i S) := by
      unfold ssum; rw [Finset.sum_insert hiS, add_comm]
    have hS1_wt : wDist g (ssum g S + a) = S.card + 1 := by
      rw [hS1_eq, wDist_ssum g hg, Finset.card_insert_of_notMem hiS]
    have h2_eq : ssum g S + a + a = 2 • a + ssum g S := by rw [two_nsmul]; abel
    have hΔ1 : Δ (ssum g S + a) = (wDist g (2 • a + ssum g S) : ℤ) - ((S.card : ℤ) + 1) := by
      dsimp [Δ]; rw [h2_eq, hS1_wt]; push_cast; ring
    by_cases hQ11 : S ∈ Q11 i u v
    · -- `S ∈ Q11`: disjoint from `Q01`, and `2a_i + Φ(S) = 2a_v + Φ(S')` with `|S'| = |S| - 2`!
      have hnotQ01 : S ∉ Q01 i u v := by
        intro h; exact (Finset.mem_filter.mp h).2.1 (Finset.mem_filter.mp hQ11).2.1
      have huS : u ∈ S := (Finset.mem_filter.mp hQ11).2.1
      have hvS : v ∈ S := (Finset.mem_filter.mp hQ11).2.2
      let S' := (S.erase u).erase v
      have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
      have hS'_card : S'.card + 2 = S.card := by
        have h1 := Finset.card_erase_of_mem hv_er
        have h2 := Finset.card_erase_of_mem huS
        have hpos1 : 1 ≤ (S.erase u).card := Finset.card_pos.mpr ⟨v, hv_er⟩
        have hpos2 : 1 ≤ S.card := Finset.card_pos.mpr ⟨u, huS⟩
        dsimp [S']; omega
      have hvS' : v ∉ S' := Finset.notMem_erase v _
      have hsum_eq : 2 • a + ssum g S = 2 • diff g v + ssum g S' := by
        have hS_split : ssum g S = diff g u + diff g v + ssum g S' := by
          have h1 : ssum g S = diff g u + ssum g (S.erase u) := by
            unfold ssum; rw [← Finset.add_sum_erase _ _ huS]
          have h2 : ssum g (S.erase u) = diff g v + ssum g S' := by
            unfold ssum; rw [← Finset.add_sum_erase _ _ hv_er]
          rw [h1, h2, add_assoc]
        rw [hS_split]
        calc 2 • a + (diff g u + diff g v + ssum g S')
            = (2 • a + diff g u) + diff g v + ssum g S' := by abel
          _ = diff g v + diff g v + ssum g S' := by rw [h11]
          _ = 2 • diff g v + ssum g S' := by rw [two_nsmul]
      have hnotD1 : S ∉ D1Subsets g i ∩ Q01 i u v := fun h => hnotQ01 (Finset.mem_inter.mp h).2
      have hnotD2 : S ∉ D2Subsets g i ∩ Q01 i u v := fun h => hnotQ01 (Finset.mem_inter.mp h).2
      have hnotA1 : S ∉ A1leQ01 := fun h => hnotQ01 (Finset.mem_inter.mp h).2
      dsimp [f, bound]
      simp only [hQ11, hnotD1, hnotD2, hnotA1, ↓reduceIte, add_zero, sub_zero]
      by_cases hEx : S ∈ ExitSubsets g i
      · simp only [hEx, ↓reduceIte]
        have hnot2 : 2 • diff g v + ssum g S' ∉ SigmaSet g := by
          rw [← hsum_eq]
          exact fun hmem => (Finset.mem_filter.mp hEx).2
            ((two_smul_add_mem_sigma_iff_halfCube g hg i hS).mp hmem)
        have hwle := wDist_two_smul_le g v hvS' hnot2
        rw [hΔ1, hsum_eq]; omega
      · simp only [hEx, ↓reduceIte]
        have hmem2 : 2 • diff g v + ssum g S' ∈ SigmaSet g := by
          rw [← hsum_eq]
          have hH : 2 • a + ssum g S ∈ HalfCube g i := by
            by_contra hnotH; exact hEx (Finset.mem_filter.mpr ⟨hS, hnotH⟩)
          exact (two_smul_add_mem_sigma_iff_halfCube g hg i hS).mpr hH
        have hS'half : S' ∈ HalfSubsets v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS'⟩
        have hHv := (two_smul_add_mem_sigma_iff_halfCube g hg v hS'half).mp hmem2
        rcases Finset.mem_image.mp hHv with ⟨T, hThalf, hTeq⟩
        have hiT : v ∉ T := (Finset.mem_filter.mp hThalf).2
        have hdrop := level_drop g hg v hvS' hiT hTeq.symm
        rw [hΔ1, hsum_eq, ← hTeq, wDist_ssum g hg]; omega
    · -- `S ∉ Q11`: split by `S ∈ ExitSubsets g i` vs `S ∉ ExitSubsets g i`!
      by_cases hEx : S ∈ ExitSubsets g i
      · have hnot2 : 2 • a + ssum g S ∉ SigmaSet g :=
          fun hmem => (Finset.mem_filter.mp hEx).2
            ((two_smul_add_mem_sigma_iff_halfCube g hg i hS).mp hmem)
        have hnotD1 : S ∉ D1Subsets g i ∩ Q01 i u v := fun h =>
          Finset.disjoint_left.mp (exit_disjoint_cd1 g i) hEx
            (Finset.mem_union_right _ (Finset.mem_inter.mp h).1)
        have hnotD2 : S ∉ D2Subsets g i ∩ Q01 i u v := fun h =>
          Finset.disjoint_left.mp (exit_cd1_disjoint_d2 g hg i)
            (Finset.mem_union_left _ hEx) (Finset.mem_inter.mp h).1
        dsimp [f, bound]
        simp only [hQ11, hEx, hnotD1, hnotD2, ↓reduceIte, sub_zero]
        by_cases hA1 : S ∈ A1leQ01
        · simp only [hA1, ↓reduceIte]
          obtain ⟨_, _, T, _, h3eq, hTle⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hA1).1
          have h3add : 2 • a + ssum g S + a = ssum g T := by
            rw [show 2 • a + ssum g S + a = 3 • a + ssum g S by
              rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]; abel, h3eq]
          have hΔ2 : Δ (2 • a + ssum g S) = (T.card : ℤ) - (wDist g (2 • a + ssum g S) : ℤ) := by
            dsimp [Δ]; rw [h3add, wDist_ssum g hg]
          rw [hΔ1, hΔ2]; omega
        · simp only [hA1, ↓reduceIte, add_zero, sub_zero]
          have hwle := wDist_two_smul_le g i hiS hnot2
          rw [hΔ1]; dsimp only [a]; omega
      · -- `S ∉ ExitSubsets g i`: `2a + Φ(S) = Φ(T)` (`T ∈ HalfSubsets i`, `|T| ≤ |S|`)!
        have hH : 2 • a + ssum g S ∈ HalfCube g i := by
          by_contra hnotH; exact hEx (Finset.mem_filter.mpr ⟨hS, hnotH⟩)
        rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
        have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
        have hTle := level_drop g hg i hiS hiT hTeq.symm
        have hnotA1 : S ∉ A1leQ01 := by
          intro h
          have hnot2 := (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2.1
          exact hnot2 ((two_smul_add_mem_sigma_iff_halfCube g hg i hS).mpr hH)
        dsimp [f, bound]
        simp only [hQ11, hEx, hnotA1, ↓reduceIte, add_zero, sub_zero]
        rw [hΔ1, ← hTeq, wDist_ssum g hg]
        by_cases hD1 : S ∈ D1Subsets g i ∩ Q01 i u v
        · have hnotD2 : S ∉ D2Subsets g i ∩ Q01 i u v := fun h =>
            Finset.disjoint_left.mp (exit_cd1_disjoint_d2 g hg i)
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mp hD1).1))
              (Finset.mem_inter.mp h).1
          obtain ⟨_, T', _, hEq', hC'⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hD1).1
          have hTT' : T = T' := ssum_injective g hg (hTeq.trans hEq')
          subst hTT'
          simp only [hD1, hnotD2, ↓reduceIte]; omega
        · by_cases hD2 : S ∈ D2Subsets g i ∩ Q01 i u v
          · obtain ⟨_, T', _, hEq', hC'⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hD2).1
            have hTT' : T = T' := ssum_injective g hg (hTeq.trans hEq')
            subst hTT'
            simp only [hD1, hD2, ↓reduceIte]; omega
          · simp only [hD1, hD2, ↓reduceIte]; omega
  -- Evaluate `∑ S ∈ HalfSubsets i, bound S`!
  have hsum_bound : ∑ S ∈ HalfSubsets i, bound S =
      ((ExitSubsets g i).card : ℤ) - 2 * ((Q11 i u v).card : ℤ) -
      ((D1Subsets g i ∩ Q01 i u v).card : ℤ) - 2 * ((D2Subsets g i ∩ Q01 i u v).card : ℤ) -
      (A1leQ01.card : ℤ) := by
    have hsub_ex : ExitSubsets g i ⊆ HalfSubsets i := Finset.filter_subset _ _
    have hsub_q11 : Q11 i u v ⊆ HalfSubsets i := Finset.filter_subset _ _
    have hsub_d1 : D1Subsets g i ∩ Q01 i u v ⊆ HalfSubsets i :=
      Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _)
    have hsub_d2 : D2Subsets g i ∩ Q01 i u v ⊆ HalfSubsets i :=
      Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _)
    have hsub_a1 : A1leQ01 ⊆ HalfSubsets i :=
      Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _)
    have hcard_ite : ∀ (A : Finset (Finset (Fin m))) (c : ℤ), A ⊆ HalfSubsets i →
        ∑ S ∈ HalfSubsets i, (if S ∈ A then c else 0) = (A.card : ℤ) * c := by
      intro A c hA
      have hfilt : (HalfSubsets i).filter (· ∈ A) = A := by
        ext S; simp only [Finset.mem_filter, and_iff_right_iff_imp]; exact fun h => hA h
      rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
    simp only [bound, Finset.sum_sub_distrib]
    rw [hcard_ite _ 1 hsub_ex, hcard_ite _ 2 hsub_q11, hcard_ite _ 1 hsub_d1,
      hcard_ite _ 2 hsub_d2, hcard_ite _ 1 hsub_a1]
    ring
  have hfinal_Z :
      0 ≤ ((ExitSubsets g i).card : ℤ) + (E_stay.card : ℤ) - 2 * ((Q11 i u v).card : ℤ) -
        ((D1Subsets g i ∩ Q01 i u v).card : ℤ) - 2 * ((D2Subsets g i ∩ Q01 i u v).card : ℤ) -
        (A1leQ01.card : ℤ) := by
    have hle := Finset.sum_le_sum hf_le
    rw [hsum_bound] at hle
    linarith
  have hE_sum_card : (ExitSubsets g i).card + E_stay.card = Fintype.card G - 2 ^ m := by
    rw [hExit_eq_Eret, ← Finset.card_union_of_disjoint hE_disj, ← hE_union, hE_card]
  dsimp only [A1leQ01] at hfinal_Z
  omega

/-- **Coupled `(F2)_i + (F3)_i` Inequality on `Q₀₀, Q₁₁, Q₀₁` (Lemma 4, Part 2)**:
When `2 • diff g i + diff g u = diff g v` (`i, u, v` pairwise distinct),
`7 * 2^(m - 2) ≤ 4 * (|G| - 2^m) + 2 * |(Q11 \ Exit)| + 2 * (2|C ∩ Q01| + |D1 ∩ Q01| + |A1p ∩ Q01|)`. -/
lemma coupled_q11_q01_ineq (g : Fin (m + 1) → G) (hg : ValidTuple g) (i u v : Fin m)
    (hm : 4 ≤ m) (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v)
    (h11 : 2 • diff g i + diff g u = diff g v) :
    7 * 2 ^ (m - 2) ≤
      4 * (Fintype.card G - 2 ^ m) + 2 * (Q11 i u v \ ExitSubsets g i).card +
      2 * (2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
           (D1Subsets g i ∩ Q01 i u v).card +
           (A1pSubsets g i ∩ Q01 i u v).card) := by
  have hF2 := wDist_q11_le_excess g hg i u v hui hvi huv h11
  have hF3 := disjoint_holes_le_excess g hg i
  -- `Q00 ⊆ Age2Subsets g i` via `super_age2_mem` applied to `({u}, {v}) ∈ CD1Pairs g i`!
  have hp_uv : ({u}, {v}) ∈ CD1Pairs g i := by
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, Finset.disjoint_singleton.mpr huv, by simp, by simp, by simp, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩
    · simpa [ssum] using h11
  have hQ00_sub : Q00 i u v ⊆ Age2Subsets g i := by
    intro S hS
    have ⟨hShalf, huS, hvS⟩ := Finset.mem_filter.mp hS
    exact super_age2_mem g hg i hp_uv hShalf
      (Finset.disjoint_singleton_right.mpr hvS) (by simp [huS])
  -- Disjoint decomposition of `A1p`, `A1le`, `Age2` across `Q00`, `Q11`, `Q01`!
  have hQ00_disj_Q01 : Disjoint (Q00 i u v) (Q01 i u v) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hQ11_disj_Q00 : Disjoint (Q11 i u v) (Q00 i u v) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  have hQ11_disj_Q01 : Disjoint (Q11 i u v) (Q01 i u v) := by
    rw [Finset.disjoint_left]; intro S h1 h2
    exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
  -- Lower bound `|A1p| + |A1le| + 2|Age2|` using `Q00`, `Q11 ∩ Exit`, and `Q01`:
  have hA1p_ge : (A1pSubsets g i ∩ Q01 i u v).card + (A1pSubsets g i ∩ Q11 i u v).card ≤
      (A1pSubsets g i).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hQ11_disj_Q01.symm))]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hA1le_ge : (A1leSubsets g i ∩ Q01 i u v).card + (A1leSubsets g i ∩ Q11 i u v).card ≤
      (A1leSubsets g i).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hQ11_disj_Q01.symm))]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have hAge2_ge : (Q00 i u v).card + (Age2Subsets g i ∩ Q01 i u v).card +
      (Age2Subsets g i ∩ Q11 i u v).card ≤ (Age2Subsets g i).card := by
    have hd1 : Disjoint (Q00 i u v) (Age2Subsets g i ∩ Q01 i u v) :=
      Finset.disjoint_of_subset_right Finset.inter_subset_right hQ00_disj_Q01
    have hd2 : Disjoint (Q00 i u v ∪ (Age2Subsets g i ∩ Q01 i u v)) (Age2Subsets g i ∩ Q11 i u v) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right Finset.inter_subset_right hQ11_disj_Q00.symm,
         Finset.disjoint_of_subset_left Finset.inter_subset_right
           (Finset.disjoint_of_subset_right Finset.inter_subset_right hQ11_disj_Q01.symm)⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset hQ00_sub Finset.inter_subset_left)
        Finset.inter_subset_left)
  -- `|Q11 ∩ Exit| = |A1p ∩ Q11| + |A1le ∩ Q11| + |Age2 ∩ Q11|`!
  have hQ11_ex_card : (ExitSubsets g i ∩ Q11 i u v).card =
      (A1pSubsets g i ∩ Q11 i u v).card + (A1leSubsets g i ∩ Q11 i u v).card +
      (Age2Subsets g i ∩ Q11 i u v).card := by
    have ⟨hd1, hd2⟩ := exit_parts_disjoint g hg i
    have heq : ExitSubsets g i ∩ Q11 i u v =
        ((A1pSubsets g i ∩ Q11 i u v) ∪ (A1leSubsets g i ∩ Q11 i u v)) ∪
        (Age2Subsets g i ∩ Q11 i u v) := by
      rw [exitSubsets_eq_union g hg i, Finset.union_inter_distrib_right,
        Finset.union_inter_distrib_right]
    have hd1' : Disjoint (A1pSubsets g i ∩ Q11 i u v) (A1leSubsets g i ∩ Q11 i u v) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left hd1)
    have hd2' : Disjoint ((A1pSubsets g i ∩ Q11 i u v) ∪ (A1leSubsets g i ∩ Q11 i u v))
        (Age2Subsets g i ∩ Q11 i u v) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left
            (Finset.disjoint_union_left.mp hd2).1),
         Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left
            (Finset.disjoint_union_left.mp hd2).2)⟩
    rw [heq, Finset.card_union_of_disjoint hd2', Finset.card_union_of_disjoint hd1']
  -- Partition of `Q01` into 6 disjoint subsets!
  have hQ01_part : (Q01 i u v).card =
      (SameLayerSubsets g i ∩ Q01 i u v).card + (D1Subsets g i ∩ Q01 i u v).card +
      (D2Subsets g i ∩ Q01 i u v).card + (A1pSubsets g i ∩ Q01 i u v).card +
      (A1leSubsets g i ∩ Q01 i u v).card + (Age2Subsets g i ∩ Q01 i u v).card := by
    have hsub : Q01 i u v ⊆ HalfSubsets i := Finset.filter_subset _ _
    have heq : Q01 i u v =
        ((ExitSubsets g i ∩ Q01 i u v) ∪ (CD1Subsets g i ∩ Q01 i u v)) ∪
        (D2Subsets g i ∩ Q01 i u v) := by
      have h1 : Q01 i u v = HalfSubsets i ∩ Q01 i u v := (Finset.inter_eq_right.mpr hsub).symm
      conv_lhs => rw [h1, halfSubsets_eq_five_union g hg i, Finset.union_inter_distrib_right,
        Finset.union_inter_distrib_right]
    have hd_cd2 : Disjoint ((ExitSubsets g i ∩ Q01 i u v) ∪ (CD1Subsets g i ∩ Q01 i u v))
        (D2Subsets g i ∩ Q01 i u v) := by
      have h := exit_cd1_disjoint_d2 g hg i
      exact Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (Finset.disjoint_union_left.mp h).1),
         Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (Finset.disjoint_union_left.mp h).2)⟩
    have hd_ex_cd : Disjoint (ExitSubsets g i ∩ Q01 i u v) (CD1Subsets g i ∩ Q01 i u v) :=
      Finset.disjoint_of_subset_left Finset.inter_subset_left
        (Finset.disjoint_of_subset_right Finset.inter_subset_left (exit_disjoint_cd1 g i))
    have hcd_eq : (CD1Subsets g i ∩ Q01 i u v).card =
        (SameLayerSubsets g i ∩ Q01 i u v).card + (D1Subsets g i ∩ Q01 i u v).card := by
      rw [CD1Subsets, Finset.union_inter_distrib_right,
        Finset.card_union_of_disjoint
          (Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left (sameLayer_disjoint_d1 g hg i)))]
    have hex_eq : (ExitSubsets g i ∩ Q01 i u v).card =
        (A1pSubsets g i ∩ Q01 i u v).card + (A1leSubsets g i ∩ Q01 i u v).card +
        (Age2Subsets g i ∩ Q01 i u v).card := by
      have ⟨hd1, hd2⟩ := exit_parts_disjoint g hg i
      rw [exitSubsets_eq_union g hg i, Finset.union_inter_distrib_right,
        Finset.union_inter_distrib_right]
      have hd1' : Disjoint (A1pSubsets g i ∩ Q01 i u v) (A1leSubsets g i ∩ Q01 i u v) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left hd1)
      have hd2' : Disjoint ((A1pSubsets g i ∩ Q01 i u v) ∪ (A1leSubsets g i ∩ Q01 i u v))
          (Age2Subsets g i ∩ Q01 i u v) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left (Finset.disjoint_union_left.mp hd2).1),
           Finset.disjoint_of_subset_left Finset.inter_subset_left
            (Finset.disjoint_of_subset_right Finset.inter_subset_left (Finset.disjoint_union_left.mp hd2).2)⟩
      rw [Finset.card_union_of_disjoint hd2', Finset.card_union_of_disjoint hd1']
    conv_lhs => rw [heq]
    rw [Finset.card_union_of_disjoint hd_cd2, Finset.card_union_of_disjoint hd_ex_cd,
      hcd_eq, hex_eq]
    omega
  have hQ11_split : (Q11 i u v \ ExitSubsets g i).card + (ExitSubsets g i ∩ Q11 i u v).card =
      (Q11 i u v).card := by
    rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter (Q11 i u v) (ExitSubsets g i)
  have hq00 := card_q00_eq i u v hui hvi huv
  have hq01 := card_q01_eq i u v hui hvi huv
  have hq11 := card_q11_eq i u v hui hvi huv
  have hpow : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, pow_succ']
  omega

/-! ### Section 5: Reduced Joint Bollobás on `Q₀₁` and `(i → v)` Coupling -/

omit [Fintype G] in
/-- **Reduced Joint Bollobás Bound on `Q₀₁` (Lemma 5)**:
When `2 • diff g i + diff g u = diff g v` (`i, u, v` pairwise distinct), `NoTwoTorsionDiff`,
and `4 • diff g i ≠ 0`,
`32 * (2|C ∩ Q01| + |D1 ∩ Q01| + |A1p ∩ Q01|) ≤ 7 * 2^(m - 1)`. -/
lemma card_q01_weighted_le_seven_thirtyseconds (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i u v : Fin m) (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h4a : 4 • diff g i ≠ 0) (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v)
    (h11 : 2 • diff g i + diff g u = diff g v) :
    32 * (2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
          (D1Subsets g i ∩ Q01 i u v).card +
          (A1pSubsets g i ∩ Q01 i u v).card) ≤ 7 * 2 ^ (m - 1) := by
  classical
  have h2a : 2 • diff g i ≠ 0 := hno2 i.succ 0 (Fin.succ_ne_zero i)
  let p_uv : Finset (Fin m) × Finset (Fin m) := ({u}, {v})
  have hp_uv_cd1 : p_uv ∈ CD1Pairs g i := by
    simp only [CD1Pairs, p_uv, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, Finset.disjoint_singleton.mpr huv, by simp, by simp, by simp, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ _⟩
    · simpa [ssum] using h11
  have hp_uv_joint : p_uv ∈ JointPairs g i := Finset.mem_union_left _ hp_uv_cd1
  let Q01Pairs := (JointPairs g i).erase p_uv
  -- Every `p ∈ Q01Pairs` has `v ∈ p.1` and `u ∈ p.2` (by cross-intersection with `p_uv`).
  have hvu_mem : ∀ p ∈ Q01Pairs, v ∈ p.1 ∧ u ∈ p.2 := by
    intro p hp
    have hne : p ≠ p_uv := (Finset.mem_erase.mp hp).1
    have hpJ : p ∈ JointPairs g i := (Finset.mem_erase.mp hp).2
    have hcross1 : ¬ Disjoint p_uv.1 p.2 := by
      rcases Finset.mem_union.mp hpJ with h | h
      · simp only [CD1Pairs, Finset.mem_filter] at hp_uv_cd1 h
        exact shiftPairs_cross_nonempty g hg (2 • diff g i) hp_uv_cd1.2.1 h.2.1
          hp_uv_cd1.2.2.2.2.2 h.2.2.2.2.2 (by omega) hne.symm
      · exact cd1_a1p_cross_nonempty g hg i hp_uv_cd1 h
    have hcross2 : ¬ Disjoint p.1 p_uv.2 := by
      rcases Finset.mem_union.mp hpJ with h | h
      · simp only [CD1Pairs, Finset.mem_filter] at hp_uv_cd1 h
        exact shiftPairs_cross_nonempty g hg (2 • diff g i) h.2.1 hp_uv_cd1.2.1
          h.2.2.2.2.2 hp_uv_cd1.2.2.2.2.2 (by omega) hne
      · exact a1p_cd1_cross_nonempty g hg i hp_uv_cd1 h
    exact ⟨by simpa [p_uv] using hcross2, by simpa [p_uv] using hcross1⟩
  -- Weighted subcube bound on `Q01` restricted to `Q01Pairs`!
  have hQ01_wt :
      2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
      (D1Subsets g i ∩ Q01 i u v).card +
      (A1pSubsets g i ∩ Q01 i u v).card ≤
        ∑ p ∈ Q01Pairs, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
    let P_C := (CD1PairsC g i).erase p_uv
    let P_D1 := CD1PairsD1 g i
    let P_A1 := A1pPairs g i
    have hC_sub : (SameLayerSubsets g i ∩ Q01 i u v).card ≤
        ∑ p ∈ P_C, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
      refine card_subsets_le_sum_subcubes g i (2 • diff g i) _ P_C
        (Finset.Subset.trans Finset.inter_subset_right (Finset.filter_subset _ _)) ?_ ?_
      · intro p hp
        have hcd := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).1
        simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hcd
        exact ⟨hcd.1.1, hcd.1.2, hcd.2.1⟩
      · intro S hS
        have hSame := (Finset.mem_inter.mp hS).1
        have hQ01 := (Finset.mem_inter.mp hS).2
        have hShalf : S ∈ HalfSubsets i := (Finset.mem_filter.mp hSame).1
        have huS : u ∉ S := (Finset.mem_filter.mp hQ01).2.1
        have hlay := (Finset.mem_filter.mp hSame).2
        rw [HalfLayer, Finset.mem_image] at hlay
        obtain ⟨T, hT, hTeq⟩ := hlay
        have hThalf : T ∈ HalfSubsets i := (Finset.mem_filter.mp hT).1
        have hTc : T.card = S.card := (Finset.mem_filter.mp hT).2
        refine ⟨T, hThalf, hTeq.symm, Finset.mem_erase.mpr ⟨?_, ?_⟩⟩
        · intro heq
          have hu_in : u ∈ S \ T := by
            have h1 : S \ T = {u} := congrArg Prod.fst heq
            rw [h1]; exact Finset.mem_singleton_self u
          exact huS (Finset.mem_sdiff.mp hu_in).1
        · have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
          have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
          have hS_subU : S \ T ⊆ Finset.univ.erase i := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ _⟩
          have hT_subU : T \ S ⊆ Finset.univ.erase i := fun x hx =>
            Finset.mem_erase.mpr ⟨fun h => hiT (h ▸ (Finset.mem_sdiff.mp hx).1), Finset.mem_univ _⟩
          have hST_card : (S \ T).card + (S ∩ T).card = S.card := Finset.card_sdiff_add_card_inter S T
          have hTS_card : (T \ S).card + (S ∩ T).card = T.card := by
            rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter T S
          have hST_ne : S ≠ T := by
            intro hEq; subst hEq
            have : 2 • diff g i + ssum g S = 0 + ssum g S := by simpa using hTeq.symm
            exact h2a (add_right_cancel this)
          have h1le : 1 ≤ (S \ T).card := by
            by_contra h0
            have hST0 : S \ T = ∅ := Finset.card_eq_zero.mp (by omega)
            have hTS_emp : T \ S = ∅ := Finset.card_eq_zero.mp (by omega)
            exact hST_ne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hST0)
              (Finset.sdiff_eq_empty_iff_subset.mp hTS_emp))
          refine Finset.mem_filter.mpr ⟨?_, by dsimp only; omega⟩
          simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
          exact ⟨⟨hS_subU, hT_subU⟩,
            Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
            h1le, by omega, by omega, ssum_sdiff_eq g (2 • diff g i) hTeq.symm⟩
    have hD1_sub : (D1Subsets g i ∩ Q01 i u v).card ≤
        ∑ p ∈ P_D1, 2 ^ (m - 1 - (p.1.card + p.2.card)) :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (card_d1_le_sum_subcubes g i)
    have hA1_sub : (A1pSubsets g i ∩ Q01 i u v).card ≤
        ∑ p ∈ P_A1, 2 ^ (m - 1 - (p.1.card + p.2.card)) :=
      le_trans (Finset.card_le_card Finset.inter_subset_left) (card_a1p_le_sum_subcubes g i)
    have hQ01Pairs_eq : Q01Pairs = (P_C ∪ P_D1) ∪ P_A1 := by
      ext p
      simp only [Q01Pairs, JointPairs, P_C, P_D1, P_A1, Finset.mem_erase, Finset.mem_union]
      rw [cd1Pairs_eq_union_C_D1 g i, Finset.mem_union]
      have hnot_D1 : p_uv ∉ CD1PairsD1 g i := by simp [CD1PairsD1, p_uv]
      have hnot_A1 : p_uv ∉ A1pPairs g i := by simp [A1pPairs, p_uv]
      constructor
      · rintro ⟨hne, (hC | hD1) | hA1⟩
        · exact Or.inl (Or.inl ⟨hne, hC⟩)
        · exact Or.inl (Or.inr hD1)
        · exact Or.inr hA1
      · rintro ((⟨hne, hC⟩ | hD1) | hA1)
        · exact ⟨hne, Or.inl (Or.inl hC)⟩
        · exact ⟨fun h => hnot_D1 (h ▸ hD1), Or.inl (Or.inr hD1)⟩
        · exact ⟨fun h => hnot_A1 (h ▸ hA1), Or.inr hA1⟩
    have hd1 : Disjoint P_C P_D1 :=
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _) (cd1PairsC_disjoint_D1 g i)
    have hd2 : Disjoint (P_C ∪ P_D1) P_A1 := by
      refine Finset.disjoint_of_subset_left ?_ (cd1Pairs_disjoint_a1pPairs g i)
      rw [cd1Pairs_eq_union_C_D1 g i]
      exact Finset.union_subset_union_left (Finset.erase_subset _ _)
    have hsum_eq :
        ∑ p ∈ Q01Pairs, pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) =
          2 * (∑ p ∈ P_C, 2 ^ (m - 1 - (p.1.card + p.2.card))) +
          (∑ p ∈ P_D1, 2 ^ (m - 1 - (p.1.card + p.2.card))) +
          (∑ p ∈ P_A1, 2 ^ (m - 1 - (p.1.card + p.2.card))) := by
      rw [hQ01Pairs_eq, Finset.sum_union hd2, Finset.sum_union hd1, Finset.mul_sum]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun p hp => ?_
          simp [pairWt, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2]
        · refine Finset.sum_congr rfl fun p hp => ?_
          have hne : p.1.card ≠ p.2.card := by have := (Finset.mem_filter.mp hp).2; omega
          simp [pairWt, hne]
      · refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p.1.card ≠ p.2.card := by have := (Finset.mem_filter.mp hp).2.2.1; omega
        simp [pairWt, hne]
    omega
  -- Define the reduced Bollobás family on `U' = ((univ.erase i).erase u).erase v`!
  let U' : Finset (Fin m) := ((Finset.univ.erase i).erase u).erase v
  let redPair : Finset (Fin m) × Finset (Fin m) → Finset (Fin m) × Finset (Fin m) :=
    fun p => (p.1.erase v, p.2.erase u)
  let RedPairs := Q01Pairs.image redPair
  have hred_inj : Set.InjOn redPair Q01Pairs := by
    intro p₁ hp₁ p₂ hp₂ heq
    have ⟨hv1, hu1⟩ := hvu_mem p₁ hp₁
    have ⟨hv2, hu2⟩ := hvu_mem p₂ hp₂
    have h1 : p₁.1.erase v = p₂.1.erase v := congrArg Prod.fst heq
    have h2 : p₁.2.erase u = p₂.2.erase u := congrArg Prod.snd heq
    exact Prod.ext
      (by rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, h1])
      (by rw [← Finset.insert_erase hu1, ← Finset.insert_erase hu2, h2])
  have hred_bol : ∑ q ∈ RedPairs,
      (1 : ℝ) / ((Nat.choose (q.1.card + q.2.card) q.1.card : ℕ) : ℝ) ≤ 1 := by
    refine bollobas_two_families U'.card U' rfl RedPairs ?_ ?_
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hpJ : p ∈ JointPairs g i := (Finset.mem_erase.mp hp).2
      have ⟨hv1, hu2⟩ := hvu_mem p hp
      have hsub : p.1 ⊆ Finset.univ.erase i ∧ p.2 ⊆ Finset.univ.erase i ∧ Disjoint p.1 p.2 := by
        rcases Finset.mem_union.mp hpJ with h | h
        · simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h
          exact ⟨h.1.1, h.1.2, h.2.1⟩
        · simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at h
          exact ⟨h.1.1, h.1.2, h.2.1⟩
      have hu1 : u ∉ p.1 := Finset.disjoint_right.mp hsub.2.2 hu2
      have hv2 : v ∉ p.2 := Finset.disjoint_left.mp hsub.2.2 hv1
      refine ⟨?_, ?_, Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) hsub.2.2)⟩
      · intro x hx
        have hxne : x ≠ v := (Finset.mem_erase.mp hx).1
        have hx1 : x ∈ p.1 := Finset.mem_of_mem_erase hx
        exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_erase.mpr ⟨fun h => hu1 (h ▸ hx1), hsub.1 hx1⟩⟩
      · intro x hx
        have hxne : x ≠ u := (Finset.mem_erase.mp hx).1
        have hx2 : x ∈ p.2 := Finset.mem_of_mem_erase hx
        exact Finset.mem_erase.mpr ⟨fun h => hv2 (h ▸ hx2), Finset.mem_erase.mpr ⟨hxne, hsub.2.1 hx2⟩⟩
    · intro q₁ hq₁ q₂ hq₂ hne
      rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
      have hp_ne : p₁ ≠ p₂ := fun h => hne (by rw [h])
      have hp₁J : p₁ ∈ JointPairs g i := (Finset.mem_erase.mp hp₁).2
      have hp₂J : p₂ ∈ JointPairs g i := (Finset.mem_erase.mp hp₂).2
      have ⟨hv1, hu1⟩ := hvu_mem p₁ hp₁
      have ⟨hv2, hu2⟩ := hvu_mem p₂ hp₂
      have hcross : ¬ Disjoint p₁.1 p₂.2 := by
        rcases Finset.mem_union.mp hp₁J with h1 | h1 <;> rcases Finset.mem_union.mp hp₂J with h2 | h2
        · simp only [CD1Pairs, Finset.mem_filter] at h1 h2
          exact shiftPairs_cross_nonempty g hg (2 • diff g i) h1.2.1 h2.2.1
            h1.2.2.2.2.2 h2.2.2.2.2.2 (by omega) hp_ne
        · exact cd1_a1p_cross_nonempty g hg i h1 h2
        · exact a1p_cd1_cross_nonempty g hg i h2 h1
        · simp only [A1pPairs, Finset.mem_filter] at h1 h2
          exact shiftPairs_cross_nonempty g hg (3 • diff g i) h1.2.1 h2.2.1
            h1.2.2.2 h2.2.2.2 (by omega) hp_ne
      have hd1 : Disjoint p₁.1 p₁.2 := by
        rcases Finset.mem_union.mp hp₁J with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      have hd2 : Disjoint p₂.1 p₂.2 := by
        rcases Finset.mem_union.mp hp₂J with h | h
        · exact (Finset.mem_filter.mp h).2.1
        · exact (Finset.mem_filter.mp h).2.1
      have hv_not2 : v ∉ p₂.2 := Finset.disjoint_left.mp hd2 hv2
      have hu_not1 : u ∉ p₁.1 := Finset.disjoint_right.mp hd1 hu1
      intro hdisj
      apply hcross
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hxv : x ≠ v := fun h => hv_not2 (h ▸ hx2)
      have hxu : x ≠ u := fun h => hu_not1 (h ▸ hx1)
      exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mpr ⟨hxv, hx1⟩)
        (Finset.mem_erase.mpr ⟨hxu, hx2⟩)
  -- Convert `hred_bol` back to a sum over `Q01Pairs`!
  have hQ01_bol : ∑ p ∈ Q01Pairs,
      (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ) ≤ 1 := by
    rw [Finset.sum_image hred_inj] at hred_bol
    have hcongr : ∀ p ∈ Q01Pairs,
        (1 : ℝ) / ((Nat.choose ((redPair p).1.card + (redPair p).2.card) (redPair p).1.card : ℕ) : ℝ) =
        (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ) := by
      intro p hp
      have ⟨hv1, hu2⟩ := hvu_mem p hp
      dsimp [redPair]
      rw [Finset.card_erase_of_mem hv1, Finset.card_erase_of_mem hu2]
    rwa [Finset.sum_congr rfl hcongr] at hred_bol
  -- No `(0, 0)` reduced pair (`p = ({v}, {u})` would give `4a_i = 0`)!
  have hred_ge1 : ∀ p ∈ Q01Pairs, 1 ≤ (p.1.card - 1) + (p.2.card - 1) := by
    intro p hp
    have ⟨hv1, hu2⟩ := hvu_mem p hp
    have h1 : 1 ≤ p.1.card := Finset.card_pos.mpr ⟨v, hv1⟩
    have h2 : 1 ≤ p.2.card := Finset.card_pos.mpr ⟨u, hu2⟩
    by_contra hlt
    have hc1 : p.1.card = 1 := by omega
    have hc2 : p.2.card = 1 := by omega
    have hp1_eq : p.1 = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv1, fun x hx => Finset.card_le_one.mp (by omega : p.1.card ≤ 1) x hx v hv1⟩
    have hp2_eq : p.2 = {u} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hu2, fun x hx => Finset.card_le_one.mp (by omega : p.2.card ≤ 1) x hx u hu2⟩
    have hpJ : p ∈ JointPairs g i := (Finset.mem_erase.mp hp).2
    have hpCD : p ∈ CD1Pairs g i := by
      rcases Finset.mem_union.mp hpJ with h | h
      · exact h
      · have := (Finset.mem_filter.mp h).2.2.1; omega
    have heq := (Finset.mem_filter.mp hpCD).2.2.2.2.2
    rw [hp1_eq, hp2_eq] at heq
    have heq' : 2 • diff g i + diff g v = diff g u := by simpa [ssum] using heq
    apply h4a
    calc 4 • diff g i = (2 • diff g i + diff g u - diff g v) + (2 • diff g i + diff g v - diff g u) := by
          rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]; abel
      _ = 0 := by rw [h11, heq', sub_self, sub_self, add_zero]
  -- At most ONE reduced `(1, 1)` pair (`p ∈ Q01Pairs` with `|p.1| = 2 ∧ |p.2| = 2`)!
  let Q01_22 := Q01Pairs.filter fun p => p.1.card = 2 ∧ p.2.card = 2
  have hQ01_22_le1 : Q01_22.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p₁ hp₁ p₂ hp₂
    by_contra hne
    have hp₁Q := (Finset.mem_filter.mp hp₁).1
    have hp₂Q := (Finset.mem_filter.mp hp₂).1
    have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hp₁).2
    have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hp₂).2
    have ⟨hv1, hu1⟩ := hvu_mem p₁ hp₁Q
    have ⟨hv2, hu2⟩ := hvu_mem p₂ hp₂Q
    have h1a' : (p₁.1.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv1]; omega
    have h1b' : (p₁.2.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu1]; omega
    have h2a' : (p₂.1.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv2]; omega
    have h2b' : (p₂.2.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu2]; omega
    obtain ⟨y₁, hy₁⟩ := Finset.card_eq_one.mp h1a'
    obtain ⟨z₁, hz₁⟩ := Finset.card_eq_one.mp h1b'
    obtain ⟨y₂, hy₂⟩ := Finset.card_eq_one.mp h2a'
    obtain ⟨z₂, hz₂⟩ := Finset.card_eq_one.mp h2b'
    -- Cross-intersection of reduced pairs forces `y₁ = z₂` and `y₂ = z₁`!
    have hp₁CD : p₁ ∈ CD1Pairs g i := by
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hp₁Q).2 with h | h
      · exact h
      · have := (Finset.mem_filter.mp h).2.2.1; omega
    have hp₂CD : p₂ ∈ CD1Pairs g i := by
      rcases Finset.mem_union.mp (Finset.mem_erase.mp hp₂Q).2 with h | h
      · exact h
      · have := (Finset.mem_filter.mp h).2.2.1; omega
    have hd1 := (Finset.mem_filter.mp hp₁CD).2.1
    have hd2 := (Finset.mem_filter.mp hp₂CD).2.1
    have hcross12 := shiftPairs_cross_nonempty g hg (2 • diff g i) hd1 hd2
      (Finset.mem_filter.mp hp₁CD).2.2.2.2.2 (Finset.mem_filter.mp hp₂CD).2.2.2.2.2 (by omega) hne
    have hcross21 := shiftPairs_cross_nonempty g hg (2 • diff g i) hd2 hd1
      (Finset.mem_filter.mp hp₂CD).2.2.2.2.2 (Finset.mem_filter.mp hp₁CD).2.2.2.2.2 (by omega) (Ne.symm hne)
    obtain ⟨x1, hx1a, hx1b⟩ := Finset.not_disjoint_iff.mp hcross12
    have hx1v : x1 ≠ v := fun h => Finset.disjoint_left.mp hd2 hv2 (h ▸ hx1b)
    have hx1u : x1 ≠ u := fun h => Finset.disjoint_right.mp hd1 hu1 (h ▸ hx1a)
    have hy1_eq_z2 : y₁ = z₂ := by
      have hA : x1 ∈ ({y₁} : Finset (Fin m)) := hy₁ ▸ Finset.mem_erase.mpr ⟨hx1v, hx1a⟩
      have hB : x1 ∈ ({z₂} : Finset (Fin m)) := hz₂ ▸ Finset.mem_erase.mpr ⟨hx1u, hx1b⟩
      exact (Finset.mem_singleton.mp hA).symm.trans (Finset.mem_singleton.mp hB)
    obtain ⟨x2, hx2a, hx2b⟩ := Finset.not_disjoint_iff.mp hcross21
    have hx2v : x2 ≠ v := fun h => Finset.disjoint_left.mp hd1 hv1 (h ▸ hx2b)
    have hx2u : x2 ≠ u := fun h => Finset.disjoint_right.mp hd2 hu2 (h ▸ hx2a)
    have hy2_eq_z1 : y₂ = z₁ := by
      have hA : x2 ∈ ({y₂} : Finset (Fin m)) := hy₂ ▸ Finset.mem_erase.mpr ⟨hx2v, hx2a⟩
      have hB : x2 ∈ ({z₁} : Finset (Fin m)) := hz₁ ▸ Finset.mem_erase.mpr ⟨hx2u, hx2b⟩
      exact (Finset.mem_singleton.mp hA).symm.trans (Finset.mem_singleton.mp hB)
    -- Subtract the two `(2, 2)` equations: `2 • (diff g y₁ - diff g z₁) = 0`, contradicting `NoTwoTorsionDiff`!
    have hy1_ne_z1 : y₁ ≠ z₁ := by
      have hy1_in : y₁ ∈ p₁.1 := Finset.mem_of_mem_erase (hy₁ ▸ Finset.mem_singleton_self y₁)
      have hz1_in : z₁ ∈ p₁.2 := Finset.mem_of_mem_erase (hz₁ ▸ Finset.mem_singleton_self z₁)
      exact fun h => Finset.disjoint_left.mp hd1 hy1_in (h ▸ hz1_in)
    have hp1_sum : ssum g p₁.1 = diff g v + diff g y₁ := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hv1, hy₁, Finset.sum_singleton]
    have hp1_sum2 : ssum g p₁.2 = diff g u + diff g z₁ := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hu1, hz₁, Finset.sum_singleton]
    have hp2_sum : ssum g p₂.1 = diff g v + diff g z₁ := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hv2, hy₂, hy2_eq_z1, Finset.sum_singleton]
    have hp2_sum2 : ssum g p₂.2 = diff g u + diff g y₁ := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hu2, hz₂, ← hy1_eq_z2, Finset.sum_singleton]
    have heq1 := (Finset.mem_filter.mp hp₁CD).2.2.2.2.2
    have heq2 := (Finset.mem_filter.mp hp₂CD).2.2.2.2.2
    rw [hp1_sum, hp1_sum2] at heq1
    rw [hp2_sum, hp2_sum2] at heq2
    have h2diff : 2 • (g y₁.succ - g z₁.succ) = 0 := by
      have hd_eq : g y₁.succ - g z₁.succ = diff g y₁ - diff g z₁ := by simp [diff]
      rw [hd_eq, two_nsmul]
      calc (diff g y₁ - diff g z₁) + (diff g y₁ - diff g z₁)
          = (2 • diff g i + (diff g v + diff g y₁) - (diff g u + diff g z₁)) -
            (2 • diff g i + (diff g v + diff g z₁) - (diff g u + diff g y₁)) := by abel
        _ = 0 := by rw [heq1, heq2, sub_self, sub_self, sub_self]
    exact hno2 y₁.succ z₁.succ (fun h => hy1_ne_z1 (Fin.succ_injective _ h)) h2diff
  -- Termwise bound on `Q01Pairs \ Q01_22`: ratio `≤ 3/16` (for `pairWt p * 2^(m-1-k)` vs `1/C(k-2, a-1)`).
  have hQ01_22_sub : Q01_22 ⊆ Q01Pairs := Finset.filter_subset _ _
  have hterm_other : ∀ p ∈ Q01Pairs \ Q01_22,
      ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ((1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ)) := by
    intro p hp
    have hpQ : p ∈ Q01Pairs := (Finset.mem_sdiff.mp hp).1
    have hnot22 : p ∉ Q01_22 := (Finset.mem_sdiff.mp hp).2
    have hpJ : p ∈ JointPairs g i := (Finset.mem_erase.mp hpQ).2
    have ⟨hv1, hu2⟩ := hvu_mem p hpQ
    have h1ge : 1 ≤ p.1.card := Finset.card_pos.mpr ⟨v, hv1⟩
    have h2ge : 1 ≤ p.2.card := Finset.card_pos.mpr ⟨u, hu2⟩
    have hred1 := hred_ge1 p hpQ
    have hle := jointPairs_card_le g i hpJ
    let a' := p.1.card - 1
    let b' := p.2.card - 1
    have hsum_ab : p.1.card + p.2.card = a' + b' + 2 := by dsimp [a', b']; omega
    have hch_pos : (0 : ℝ) < ((Nat.choose (a' + b') a' : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : a' ≤ a' + b')
    have hpow_pos : (0 : ℝ) < ((2 ^ (a' + b') : ℕ) : ℝ) := by positivity
    have hpow2 : ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) = 4 * ((2 ^ (a' + b') : ℕ) : ℝ) := by
      rw [hsum_ab, pow_add]; push_cast; ring
    rw [Nat.cast_mul, subcube_cast_eq hle, hpow2]
    rcases jointPairs_card_cases g i hpJ with heq | h1 | h2
    · -- `a' = b' = s ≥ 2` (since `s = 0` impossible by `hred1`, `s = 1` puts `p ∈ Q01_22`!).
      have hs2 : 2 ≤ a' := by
        by_contra hlt
        have ha2 : p.1.card = 2 := by dsimp [a', b'] at *; omega
        exact hnot22 (Finset.mem_filter.mpr ⟨hpQ, ha2, by omega⟩)
      have hab : a' = b' := by dsimp [a', b']; omega
      have hrat := choose_even_le_three_eighths a' hs2
      have hsum' : a' + b' = 2 * a' := by omega
      have hratR : (8 : ℝ) * ((Nat.choose (2 * a') a' : ℕ) : ℝ) ≤
          (3 : ℝ) * ((2 ^ (2 * a') : ℕ) : ℝ) := by exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, heq]
      rw [hpw]
      change (2 : ℝ) * (((2 ^ (m - 1) : ℕ) : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ))) ≤
        ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((Nat.choose (a' + b') a' : ℕ) : ℝ))
      rw [hsum'] at hch_pos hpow_pos ⊢
      have hbase : (1 : ℝ) / (2 * ((2 ^ (2 * a') : ℕ) : ℝ)) ≤
          ((3 : ℝ) / 16) / ((Nat.choose (2 * a') a' : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hch_pos]; linarith
      calc (2 : ℝ) * (((2 ^ (m - 1) : ℕ) : ℝ) / (4 * ((2 ^ (2 * a') : ℕ) : ℝ)))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / (2 * ((2 ^ (2 * a') : ℕ) : ℝ))) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 16) / ((Nat.choose (2 * a') a' : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (2 * a') a' : ℕ) : ℝ)) := by ring
    · -- `a' = b' + 1`, `pairWt = 1`, need `(1/4) / 2^(2b'+1) ≤ (3/16) / C(2b'+1, b'+1)`.
      have hab : a' = b' + 1 := by dsimp [a', b']; omega
      have hrat := choose_odd_le_half b'
      have hsym : Nat.choose (2 * b' + 1) (b' + 1) = Nat.choose (2 * b' + 1) b' := by
        rw [← Nat.choose_symm (by omega : b' ≤ 2 * b' + 1)]; congr 1; omega
      have hsum' : a' + b' = 2 * b' + 1 := by omega
      have hch_eq : Nat.choose (a' + b') a' = Nat.choose (2 * b' + 1) b' := by rw [hsum', hab, hsym]
      have hratR : (2 : ℝ) * ((Nat.choose (a' + b') a' : ℕ) : ℝ) ≤
          ((2 ^ (a' + b') : ℕ) : ℝ) := by rw [hch_eq, hsum']; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      change ((2 ^ (m - 1) : ℕ) : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ)) ≤
        ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((Nat.choose (a' + b') a' : ℕ) : ℝ))
      have hbase : (1 : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ)) ≤
          ((3 : ℝ) / 16) / ((Nat.choose (a' + b') a' : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ))) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 16) / ((Nat.choose (a' + b') a' : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (a' + b') a' : ℕ) : ℝ)) := by ring
    · -- `b' = a' + 1`, `pairWt = 1`, symmetric!
      have hab : b' = a' + 1 := by dsimp [a', b']; omega
      have hrat := choose_odd_le_half a'
      have hsum' : a' + b' = 2 * a' + 1 := by omega
      have hratR : (2 : ℝ) * ((Nat.choose (a' + b') a' : ℕ) : ℝ) ≤
          ((2 ^ (a' + b') : ℕ) : ℝ) := by rw [hsum']; exact_mod_cast hrat
      have hpw : ((pairWt p : ℕ) : ℝ) = 1 := by simp [pairWt, show p.1.card ≠ p.2.card by omega]
      rw [hpw, one_mul]
      change ((2 ^ (m - 1) : ℕ) : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ)) ≤
        ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((Nat.choose (a' + b') a' : ℕ) : ℝ))
      have hbase : (1 : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ)) ≤
          ((3 : ℝ) / 16) / ((Nat.choose (a' + b') a' : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hch_pos]; linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ))
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / (4 * ((2 ^ (a' + b') : ℕ) : ℝ))) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 16) / ((Nat.choose (a' + b') a' : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbase (by positivity)
        _ = ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (a' + b') a' : ℕ) : ℝ)) := by ring
  -- Split sums into `Q01_22` (at most 1 pair!) and `Q01Pairs \ Q01_22`.
  have hsum_22 :
      ∑ p ∈ Q01_22, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
        (Q01_22.card : ℝ) * (((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ)) := by
    have hcongr : ∀ p ∈ Q01_22,
        ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) =
          ((1 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      intro p hp
      have hle := jointPairs_card_le g i (Finset.mem_erase.mp (hQ01_22_sub hp)).2
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Nat.cast_mul, subcube_cast_eq hle]
      have hpw : ((pairWt p : ℕ) : ℝ) = 2 := by simp [pairWt, h1, h2]
      rw [hpw, h1, h2]; norm_num; ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_22 :
      ∑ p ∈ Q01_22,
        (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ) =
          (Q01_22.card : ℝ) * ((1 : ℝ) / 2) := by
    have hcongr : ∀ p ∈ Q01_22,
        (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ) =
          (1 : ℝ) / 2 := by
      intro p hp
      have ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [h1, h2, show Nat.choose ((2 - 1) + (2 - 1)) (2 - 1) = 2 by decide]; norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  have hbol_rest :
      ∑ p ∈ Q01Pairs \ Q01_22,
        (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ) ≤
          1 - (Q01_22.card : ℝ) * ((1 : ℝ) / 2) := by
    have hsp := Finset.sum_sdiff hQ01_22_sub
      (f := fun p => (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ))
    linarith
  have hsum_R :
      ((2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
        (D1Subsets g i ∩ Q01 i u v).card +
        (A1pSubsets g i ∩ Q01 i u v).card : ℕ) : ℝ) ≤
        ((7 : ℝ) / 32) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hwtR :
        ((2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
          (D1Subsets g i ∩ Q01 i u v).card +
          (A1pSubsets g i ∩ Q01 i u v).card : ℕ) : ℝ) ≤
          ∑ p ∈ Q01Pairs, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hQ01_wt
    have hsp := Finset.sum_sdiff hQ01_22_sub
      (f := fun p => ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ))
    have hrest_le :
        ∑ p ∈ Q01Pairs \ Q01_22, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
          ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) * (1 - (Q01_22.card : ℝ) * ((1 : ℝ) / 2)) := by
      calc ∑ p ∈ Q01Pairs \ Q01_22, ((pairWt p * 2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ)
          ≤ ∑ p ∈ Q01Pairs \ Q01_22, ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
              ((1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm_other
        _ = ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ∑ p ∈ Q01Pairs \ Q01_22,
              (1 : ℝ) / ((Nat.choose ((p.1.card - 1) + (p.2.card - 1)) (p.1.card - 1) : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ ((3 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) * (1 - (Q01_22.card : ℝ) * ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hbol_rest (by positivity)
    have h22R : (Q01_22.card : ℝ) ≤ 1 := by exact_mod_cast hQ01_22_le1
    have hpow_nonneg : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
    nlinarith
  have hsum_nat :
      32 * (2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
            (D1Subsets g i ∩ Q01 i u v).card +
            (A1pSubsets g i ∩ Q01 i u v).card) ≤ 7 * 2 ^ (m - 1) := by
    have : ((32 * (2 * (SameLayerSubsets g i ∩ Q01 i u v).card +
            (D1Subsets g i ∩ Q01 i u v).card +
            (A1pSubsets g i ∩ Q01 i u v).card) : ℕ) : ℝ) ≤
        ((7 * 2 ^ (m - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; push_cast; push_cast at hsum_R; linarith
    exact_mod_cast this
  exact hsum_nat

/-- **Direction `i → v` Double-`(1, 1)` Coupling (Lemma 6)**:
If direction `i` has `(1, 1)` pair `2 a_i + a_u = a_v` (`4 a_i ≠ 0`) AND direction `v` ALSO has
a `(1, 1)` pair `2 a_v + a_w = a_z`, then `171 * 2^m ≤ 128 * |G|` (`> (4/3) · 2^m`)! -/
lemma case_both_one_one_four_thirds (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i u v w z : Fin m) (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h4a : 4 • diff g i ≠ 0)
    (hui : u ≠ i) (hvi : v ≠ i) (huv : u ≠ v)
    (h11_i : 2 • diff g i + diff g u = diff g v)
    (hwv : w ≠ v) (hzv : z ≠ v) (hwz : w ≠ z)
    (h11_v : 2 • diff g v + diff g w = diff g z) :
    171 * 2 ^ m ≤ 128 * Fintype.card G := by
  classical
  have hcoup := coupled_q11_q01_ineq g hg i u v hm hui hvi huv h11_i
  have hq01 := card_q01_weighted_le_seven_thirtyseconds g hg i u v hm hno2 h4a hui hvi huv h11_i
  -- Bound `|(Q11 \ Exit)|` using `K = {i, u, v, w, z}` (`K.card ≤ 5`, uniformly valid for `m ≥ 4`!).
  let K : Finset (Fin m) := {i, u, v, w, z}
  have hK_le5 : K.card ≤ 5 := by
    have h1 : K.card ≤ ({u, v, w, z} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
    have h2 : ({u, v, w, z} : Finset (Fin m)).card ≤ ({v, w, z} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
    have h3 : ({v, w, z} : Finset (Fin m)).card ≤ ({w, z} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
    have h4 : ({w, z} : Finset (Fin m)).card ≤ ({z} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
    have h5 : ({z} : Finset (Fin m)).card = 1 := Finset.card_singleton z
    omega
  have hK_le_m : K.card ≤ m := by
    calc K.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ K
      _ = m := by rw [Finset.card_univ, Fintype.card_fin]
  have hp_wz : ({w}, {z}) ∈ CD1Pairs g v := by
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    refine ⟨⟨?_, ?_⟩, Finset.disjoint_singleton.mpr hwz, by simp, by simp, by simp, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨hwv, Finset.mem_univ _⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ _⟩
    · simpa [ssum] using h11_v
  -- Every `S' ⊆ univ \ K` maps injectively via `S' ↦ insert u (insert v S')` into `Q11 ∩ Exit`!
  have hQ11_ex_ge : 2 ^ (m - K.card) ≤ (Q11 i u v ∩ ExitSubsets g i).card := by
    have hpow_eq : (Finset.univ \ K).powerset.card = 2 ^ (m - K.card) := by
      rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.subset_univ K),
        Finset.card_univ, Fintype.card_fin]
    rw [← hpow_eq]
    refine Finset.card_le_card_of_injOn (fun S' => insert u (insert v S')) ?_ ?_
    · intro S' hS'
      have hS'_sub : S' ⊆ Finset.univ \ K := Finset.mem_powerset.mp hS'
      have hnot_in : ∀ x ∈ K, x ∉ S' := fun x hx hxS => (Finset.mem_sdiff.mp (hS'_sub hxS)).2 hx
      have hiS' : i ∉ S' := hnot_in i (by simp [K])
      have huS' : u ∉ S' := hnot_in u (by simp [K])
      have hvS' : v ∉ S' := hnot_in v (by simp [K])
      have hwS' : w ∉ S' := hnot_in w (by simp [K])
      have hzS' : z ∉ S' := hnot_in z (by simp [K])
      have hS'_age2 : S' ∈ Age2Subsets g v :=
        super_age2_mem g hg v hp_wz
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS'⟩)
          (Finset.disjoint_singleton_right.mpr hzS')
          (by simp [hwS'])
      have hnot2_v : 2 • diff g v + ssum g S' ∉ SigmaSet g :=
        (Finset.mem_filter.mp hS'_age2).2.1
      have hS_half : insert u (insert v S') ∈ HalfSubsets i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨hui.symm, hvi.symm, hiS'⟩
      have hS_q11 : insert u (insert v S') ∈ Q11 i u v :=
        Finset.mem_filter.mpr ⟨hS_half, Finset.mem_insert_self u _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self v _)⟩
      have hsum_eq : 2 • diff g i + ssum g (insert u (insert v S')) = 2 • diff g v + ssum g S' := by
        have h1 : ssum g (insert u (insert v S')) = diff g u + (diff g v + ssum g S') := by
          unfold ssum
          rw [Finset.sum_insert (by simp [huv, huS']), Finset.sum_insert hvS']
        rw [h1]
        calc 2 • diff g i + (diff g u + (diff g v + ssum g S'))
            = (2 • diff g i + diff g u) + diff g v + ssum g S' := by abel
          _ = diff g v + diff g v + ssum g S' := by rw [h11_i]
          _ = 2 • diff g v + ssum g S' := by rw [two_nsmul]
      have hS_ex : insert u (insert v S') ∈ ExitSubsets g i := by
        refine Finset.mem_filter.mpr ⟨hS_half, fun hH => hnot2_v ?_⟩
        rw [← hsum_eq]
        exact (two_smul_add_mem_sigma_iff_halfCube g hg i hS_half).mpr hH
      exact Finset.mem_inter.mpr ⟨hS_q11, hS_ex⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      dsimp only at heq
      have hu1 : u ∉ S₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₁ h)).2 (by simp [K])
      have hv1 : v ∉ S₁ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₁ h)).2 (by simp [K])
      have hu2 : u ∉ S₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₂ h)).2 (by simp [K])
      have hv2 : v ∉ S₂ := fun h => (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS₂ h)).2 (by simp [K])
      have h1 : ((insert u (insert v S₁)).erase u).erase v = S₁ := by
        rw [Finset.erase_insert (by simp [huv, hu1]), Finset.erase_insert hv1]
      have h2 : ((insert u (insert v S₂)).erase u).erase v = S₂ := by
        rw [Finset.erase_insert (by simp [huv, hu2]), Finset.erase_insert hv2]
      rw [← h1, ← h2, heq]
  have h16_ex : 2 ^ (m - 1) ≤ 16 * (Q11 i u v ∩ ExitSubsets g i).card := by
    have hpow_le : 2 ^ (m - 1) ≤ 2 ^ (4 + (m - K.card)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow_le
    calc 2 ^ (m - 1) ≤ 16 * 2 ^ (m - K.card) := by simpa using hpow_le
      _ ≤ 16 * (Q11 i u v ∩ ExitSubsets g i).card := Nat.mul_le_mul_left 16 hQ11_ex_ge
  have hQ11_split := Finset.card_sdiff_add_card_inter (Q11 i u v) (ExitSubsets g i)
  have hq11 := card_q11_eq i u v hui hvi huv
  have hcard := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  have hpow3 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega, pow_succ']
  omega

/-! ### Section 3: `Fin 6` Certified Audit of `|CD1Pairs22 g i| = 3` -/

private abbrev P22_6' := (Fin 6 × Fin 6) × (Fin 6 × Fin 6)

private def pairs2_6 : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun a =>
    ((List.finRange 6).filter (fun b => a < b)).map fun b => (a, b)

private def allPairs6' : List P22_6' :=
  pairs2_6.flatMap fun A =>
    (pairs2_6.filter fun B => A.1 ≠ B.1 && A.1 ≠ B.2 && A.2 ≠ B.1 && A.2 ≠ B.2).map fun B => (A, B)

private def mask2_6 (P : Fin 6 × Fin 6) : Nat := (1 <<< P.1.val) ||| (1 <<< P.2.val)

private def hasBit6 (m : Nat) (x : Fin 6) : Bool := (m &&& (1 <<< x.val)) != 0

private def pop6 (m : Nat) : Nat := ((List.finRange 6).filter (hasBit6 m)).length

private def compat6' (p1 p2 : P22_6') : Bool :=
  p1 != p2 && ((mask2_6 p1.1 &&& mask2_6 p2.2) != 0) && ((mask2_6 p2.1 &&& mask2_6 p1.2) != 0)

private def p0_6' : P22_6' := ((0, 1), (2, 3))

private def cands6' : List P22_6' := allPairs6'.filter (compat6' p0_6')

private def vec6' (p : P22_6') (x : Fin 6) : Int :=
  (if hasBit6 (mask2_6 p.1) x then 1 else 0) - (if hasBit6 (mask2_6 p.2) x then 1 else 0)

private def signs3 : List (Int × Int × Int) :=
  ([-1, 0, 1] : List Int).flatMap fun s0 =>
    ([-1, 0, 1] : List Int).flatMap fun s1 =>
      ([-1, 0, 1] : List Int).map fun s2 => (s0, s1, s2)

private def tripleVec6 (p1 p2 : P22_6') (s0 s1 s2 : Int) (x : Fin 6) : Int :=
  s0 * vec6' p0_6' x + s1 * vec6' p1 x + s2 * vec6' p2 x

private def isKill2T6 (p1 p2 : P22_6') (s0 s1 s2 : Int) : Bool :=
  s0 + s1 + s2 == 0 &&
  ((List.finRange 6).filter fun x => tripleVec6 p1 p2 s0 s1 s2 x == 2).length == 1 &&
  ((List.finRange 6).filter fun x => tripleVec6 p1 p2 s0 s1 s2 x == -2).length == 1 &&
  (List.finRange 6).all fun x =>
    let v := tripleVec6 p1 p2 s0 s1 s2 x
    v == -2 || v == 0 || v == 2

private def isKill4A6 (p1 p2 : P22_6') (s0 s1 s2 : Int) : Bool :=
  (s0 + s1 + s2 == 2 || s0 + s1 + s2 == -2) &&
  (List.finRange 6).all fun x => tripleVec6 p1 p2 s0 s1 s2 x == 0

private def killedTriple6 (p1 p2 : P22_6') : Bool :=
  signs3.any fun (s0, s1, s2) => isKill2T6 p1 p2 s0 s1 s2 || isKill4A6 p1 p2 s0 s1 s2

private def uMask6 (p1 p2 : P22_6') : Nat :=
  mask2_6 p0_6'.1 ||| mask2_6 p0_6'.2 |||
  mask2_6 p1.1 ||| mask2_6 p1.2 |||
  mask2_6 p2.1 ||| mask2_6 p2.2

private def hitSuperAge2_6 (S : Nat) (p : P22_6') : Bool :=
  (S &&& mask2_6 p.2 == 0) && (S &&& mask2_6 p.1 != mask2_6 p.1)

private def age2Ok6 (p1 p2 : P22_6') : Bool :=
  let uM := uMask6 p1 p2
  let subs := (List.range 64).filter fun S => (S &&& uM) == S
  let good := subs.filter fun S =>
    hitSuperAge2_6 S p0_6' || hitSuperAge2_6 S p1 || hitSuperAge2_6 S p2
  32 * good.length ≥ 11 * subs.length

private def cores6 (p1 p2 : P22_6') (exactB3 : Bool) : List (Nat × Nat) :=
  let uM := uMask6 p1 p2
  let mA0 := mask2_6 p0_6'.1; let mB0 := mask2_6 p0_6'.2
  let mA1 := mask2_6 p1.1; let mB1 := mask2_6 p1.2
  let mA2 := mask2_6 p2.1; let mB2 := mask2_6 p2.2
  let As := (List.range 64).filter fun Ac =>
    (Ac &&& uM == Ac) && pop6 Ac ≤ 3 &&
    (Ac &&& mB0 != 0) && (Ac &&& mB1 != 0) && (Ac &&& mB2 != 0)
  let Bs := (List.range 64).filter fun Bc =>
    (Bc &&& uM == Bc) && (if exactB3 then pop6 Bc == 3 else pop6 Bc ≤ 3) &&
    (Bc &&& mA0 != 0) && (Bc &&& mA1 != 0) && (Bc &&& mA2 != 0)
  As.flatMap fun Ac => (Bs.filter fun Bc => Ac &&& Bc == 0).map fun Bc => (Ac, Bc)

private def ciCore6 (c1 c2 : Nat × Nat) : Bool :=
  (c1.1 &&& c2.2 != 0) && (c2.1 &&& c1.2 != 0)

private def noClique1 (L : List (Nat × Nat)) : Bool := L.isEmpty

private def noClique2 : List (Nat × Nat) → Bool
  | [] => true
  | c :: rest => noClique1 (rest.filter (ciCore6 c)) && noClique2 rest

private def noClique3 : List (Nat × Nat) → Bool
  | [] => true
  | c :: rest => noClique2 (rest.filter (ciCore6 c)) && noClique3 rest

private def noClique4 : List (Nat × Nat) → Bool
  | [] => true
  | c :: rest => noClique3 (rest.filter (ciCore6 c)) && noClique4 rest

private def noClique5 : List (Nat × Nat) → Bool
  | [] => true
  | c :: rest => noClique4 (rest.filter (ciCore6 c)) && noClique5 rest

private def disjointA_clique4 (p1 p2 : P22_6') : Bool :=
  let mA0 := mask2_6 p0_6'.1; let mA1 := mask2_6 p1.1; let mA2 := mask2_6 p2.1
  (mA0 &&& mA1 == 0) && (mA0 &&& mA2 == 0) && (mA1 &&& mA2 == 0) &&
  noClique5 (cores6 p1 p2 true)

private def coreSigns4 : List (Int × Int × Int × Int) :=
  ([-1, 1] : List Int).flatMap fun cq =>
    ([-1, 0, 1] : List Int).flatMap fun c0 =>
      ([-1, 0, 1] : List Int).filterMap fun c1 =>
        let c2 := -(cq + c0 + c1)
        if c2 == -1 || c2 == 0 || c2 == 1 then some (cq, c0, c1, c2) else none

private def coreVec6 (p1 p2 : P22_6') (Ac Bc : Nat) (cq c0 c1 c2 : Int) (x : Fin 6) : Int :=
  cq * ((if hasBit6 Ac x then 1 else 0) - (if hasBit6 Bc x then 1 else 0)) +
    c0 * vec6' p0_6' x + c1 * vec6' p1 x + c2 * vec6' p2 x

private def isCoreViol6 (p1 p2 : P22_6') (Ac Bc : Nat) (cq c0 c1 c2 : Int) : Bool :=
  (List.finRange 6).all (fun x => coreVec6 p1 p2 Ac Bc cq c0 c1 c2 x ≥ -1) &&
  (List.finRange 6).any (fun x => coreVec6 p1 p2 Ac Bc cq c0 c1 c2 x ≠ 0)

private def coreKilled6 (p1 p2 : P22_6') (Ac Bc : Nat) : Bool :=
  coreSigns4.any fun (cq, c0, c1, c2) => isCoreViol6 p1 p2 Ac Bc cq c0 c1 c2

private def orbit0_bound4 (p1 p2 : P22_6') : Bool :=
  let surv := (cores6 p1 p2 false).filter fun c => !(coreKilled6 p1 p2 c.1 c.2)
  let c5 := surv.filter fun c => pop6 c.1 + pop6 c.2 == 5
  let c22 := surv.filter fun c => pop6 c.1 == 2 && pop6 c.2 == 2
  surv.all (fun c => (pop6 c.1 + pop6 c.2 == 5) || (pop6 c.1 == 2 && pop6 c.2 == 2)) &&
  c5.length ≤ 2 &&
  c22.all fun c1 => c22.all fun c2 => (c1.1 &&& c2.2 == 0)

private def okTriple6 (p1 p2 : P22_6') : Bool :=
  killedTriple6 p1 p2 || age2Ok6 p1 p2 || disjointA_clique4 p1 p2 || orbit0_bound4 p1 p2

private def checkAll3Cliques6 : Bool :=
  cands6'.all fun p1 =>
    (cands6'.filter (compat6' p1)).all fun p2 => okTriple6 p1 p2

private lemma checkAll3Cliques6_true : checkAll3Cliques6 = true := by decide

private lemma mem_allPairs6'_of_valid (a1 a2 b1 b2 : Fin 6)
    (ha : a1 < a2) (hb : b1 < b2)
    (h1 : a1 ≠ b1) (h2 : a1 ≠ b2) (h3 : a2 ≠ b1) (h4 : a2 ≠ b2) :
    ((a1, a2), (b1, b2)) ∈ allPairs6' := by
  revert a1 a2 b1 b2 ha hb h1 h2 h3 h4; decide

private lemma fin6_three_clique_ok (p1 p2 : P22_6')
    (h1 : p1 ∈ allPairs6') (h2 : p2 ∈ allPairs6')
    (hc01 : compat6' p0_6' p1 = true) (hc02 : compat6' p0_6' p2 = true)
    (hc12 : compat6' p1 p2 = true) :
    okTriple6 p1 p2 = true := by
  have hall := checkAll3Cliques6_true
  simp only [checkAll3Cliques6, List.all_eq_true, List.mem_filter, cands6'] at hall
  exact hall p1 ⟨h1, hc01⟩ p2 ⟨⟨h2, hc02⟩, hc12⟩

private lemma noClique1_sound (L : List (Nat × Nat)) (h : noClique1 L = true)
    (S : List (Nat × Nat)) (hsub : S.Sublist L) (hlen : S.length = 1) :
    ¬ S.Pairwise (fun x y => ciCore6 x y = true) := by
  cases L with
  | nil =>
      have := List.Sublist.length_le hsub; rw [List.length_nil] at this; omega
  | cons _ _ =>
      simp [noClique1] at h

private lemma noClique2_sound : ∀ (L : List (Nat × Nat)), noClique2 L = true →
    ∀ (S : List (Nat × Nat)), S.Sublist L → S.length = 2 → ¬ S.Pairwise (fun x y => ciCore6 x y = true) := by
  intro L; induction L with
  | nil => intro _ S hsub hlen; have := List.Sublist.length_le hsub; rw [List.length_nil] at this; omega
  | cons c rest ih =>
      intro h S hsub hlen hpw
      simp only [noClique2, Bool.and_eq_true] at h
      cases hsub with
      | cons _ hsub' => exact ih h.2 S hsub' hlen hpw
      | cons_cons _ hsub' =>
          rename_i S'; rw [List.pairwise_cons] at hpw
          have hsub_filt : S'.Sublist (rest.filter (ciCore6 c)) := by
            have h1 : S'.filter (ciCore6 c) = S' := by rw [List.filter_eq_self]; exact fun x hx => hpw.1 x hx
            rw [← h1]; exact List.Sublist.filter _ hsub'
          exact noClique1_sound _ h.1 S' hsub_filt (by simp at hlen; omega) hpw.2

private lemma noClique3_sound : ∀ (L : List (Nat × Nat)), noClique3 L = true →
    ∀ (S : List (Nat × Nat)), S.Sublist L → S.length = 3 → ¬ S.Pairwise (fun x y => ciCore6 x y = true) := by
  intro L; induction L with
  | nil => intro _ S hsub hlen; have := List.Sublist.length_le hsub; rw [List.length_nil] at this; omega
  | cons c rest ih =>
      intro h S hsub hlen hpw
      simp only [noClique3, Bool.and_eq_true] at h
      cases hsub with
      | cons _ hsub' => exact ih h.2 S hsub' hlen hpw
      | cons_cons _ hsub' =>
          rename_i S'; rw [List.pairwise_cons] at hpw
          have hsub_filt : S'.Sublist (rest.filter (ciCore6 c)) := by
            have h1 : S'.filter (ciCore6 c) = S' := by rw [List.filter_eq_self]; exact fun x hx => hpw.1 x hx
            rw [← h1]; exact List.Sublist.filter _ hsub'
          exact noClique2_sound _ h.1 S' hsub_filt (by simp at hlen; omega) hpw.2

private lemma noClique4_sound : ∀ (L : List (Nat × Nat)), noClique4 L = true →
    ∀ (S : List (Nat × Nat)), S.Sublist L → S.length = 4 → ¬ S.Pairwise (fun x y => ciCore6 x y = true) := by
  intro L; induction L with
  | nil => intro _ S hsub hlen; have := List.Sublist.length_le hsub; rw [List.length_nil] at this; omega
  | cons c rest ih =>
      intro h S hsub hlen hpw
      simp only [noClique4, Bool.and_eq_true] at h
      cases hsub with
      | cons _ hsub' => exact ih h.2 S hsub' hlen hpw
      | cons_cons _ hsub' =>
          rename_i S'; rw [List.pairwise_cons] at hpw
          have hsub_filt : S'.Sublist (rest.filter (ciCore6 c)) := by
            have h1 : S'.filter (ciCore6 c) = S' := by rw [List.filter_eq_self]; exact fun x hx => hpw.1 x hx
            rw [← h1]; exact List.Sublist.filter _ hsub'
          exact noClique3_sound _ h.1 S' hsub_filt (by simp at hlen; omega) hpw.2

private lemma noClique5_sound : ∀ (L : List (Nat × Nat)), noClique5 L = true →
    ∀ (S : List (Nat × Nat)), S.Sublist L → S.length = 5 → ¬ S.Pairwise (fun x y => ciCore6 x y = true) := by
  intro L; induction L with
  | nil => intro _ S hsub hlen; have := List.Sublist.length_le hsub; rw [List.length_nil] at this; omega
  | cons c rest ih =>
      intro h S hsub hlen hpw
      simp only [noClique5, Bool.and_eq_true] at h
      cases hsub with
      | cons _ hsub' => exact ih h.2 S hsub' hlen hpw
      | cons_cons _ hsub' =>
          rename_i S'; rw [List.pairwise_cons] at hpw
          have hsub_filt : S'.Sublist (rest.filter (ciCore6 c)) := by
            have h1 : S'.filter (ciCore6 c) = S' := by rw [List.filter_eq_self]; exact fun x hx => hpw.1 x hx
            rw [← h1]; exact List.Sublist.filter _ hsub'
          exact noClique4_sound _ h.1 S' hsub_filt (by simp at hlen; omega) hpw.2

/-- Soundness of `noClique5`: any pairwise `ciCore6`-compatible finset of elements from `L`
has cardinality at most `4`. -/
private lemma card_le_four_of_noClique5 (L : List (Nat × Nat))
    (hno5 : noClique5 L = true) (F : Finset (Nat × Nat))
    (hsub : ∀ x ∈ F, x ∈ L) (hpw : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ciCore6 x y = true) :
    F.card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ F.card := by omega
  obtain ⟨S5, hS5_sub, hS5_card⟩ := Finset.exists_subset_card_eq hge5
  let L' := L.dedup.filter (· ∈ S5)
  have hL'_sub : L'.Sublist L :=
    (List.filter_sublist).trans (List.dedup_sublist L)
  have hL'_nodup : L'.Nodup := (List.nodup_dedup L).filter _
  have hL'_mem : ∀ x, x ∈ L' ↔ x ∈ S5 := by
    intro x
    simp only [L', List.mem_filter, List.mem_dedup, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun hx => hsub x (hS5_sub hx)
  have hL'_len : L'.length = 5 := by
    have hto : L'.toFinset = S5 := by ext x; simp [hL'_mem]
    rw [← hS5_card, ← hto, List.toFinset_card_of_nodup hL'_nodup]
  have hL'_pw : L'.Pairwise (fun x y => ciCore6 x y = true) := by
    have hnd := hL'_nodup
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    have hne : L'[a] ≠ L'[b] := by
      intro heq
      have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) heq
      have : a = b := congrArg Fin.val this
      omega
    exact hpw L'[a] (hS5_sub ((hL'_mem _).mp (List.getElem_mem ha)))
      L'[b] (hS5_sub ((hL'_mem _).mp (List.getElem_mem hb))) hne
  exact noClique5_sound L hno5 L' hL'_sub hL'_len hL'_pw

/-! #### Fast `Fin 6` Bitmask Lemmas (Zero Large `decide` Expansions) -/

private def mask6 (T : Finset (Fin 6)) : Nat := T.sum fun z : Fin 6 => (1 : Nat) <<< z.val

private lemma mask6_lt (T : Finset (Fin 6)) : mask6 T < 64 := by
  have hle : mask6 T ≤ mask6 Finset.univ := Finset.sum_le_sum_of_subset (Finset.subset_univ T)
  have huniv : mask6 Finset.univ = 63 := by decide
  omega

private lemma mask6_testBit_fin (T : Finset (Fin 6)) (x : Fin 6) :
    (mask6 T).testBit x.val = decide (x ∈ T) := by
  revert T x; decide

private lemma mask6_testBit (T : Finset (Fin 6)) (k : Nat) :
    (mask6 T).testBit k = if hk : k < 6 then decide (⟨k, hk⟩ ∈ T) else false := by
  by_cases hk : k < 6
  · simp [hk, mask6_testBit_fin T ⟨k, hk⟩]
  · simp only [hk, ↓reduceDIte]
    have hpow : (64 : Nat) ≤ 2 ^ k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (mask6_lt T) hpow)

private lemma hasBit6_eq_testBit (m : Nat) (x : Fin 6) : hasBit6 m x = m.testBit x.val := by
  have hshift : (1 : Nat) <<< x.val = 2 ^ x.val := by simp [Nat.shiftLeft_eq]
  rw [hasBit6, hshift, Nat.and_two_pow]
  cases m.testBit x.val <;> simp

private lemma hasBit6_mask6 (T : Finset (Fin 6)) (x : Fin 6) :
    hasBit6 (mask6 T) x = true ↔ x ∈ T := by
  rw [hasBit6_eq_testBit, mask6_testBit_fin]; simp

private lemma mask6_injective {A B : Finset (Fin 6)} (h : mask6 A = mask6 B) : A = B := by
  ext x
  have hb : hasBit6 (mask6 A) x = hasBit6 (mask6 B) x := congrArg (fun n => hasBit6 n x) h
  rw [← hasBit6_mask6 A x, ← hasBit6_mask6 B x, hb]

private lemma pop6_mask6 (T : Finset (Fin 6)) : pop6 (mask6 T) = T.card := by
  revert T; decide

private lemma mask6_or (A B : Finset (Fin 6)) : mask6 A ||| mask6 B = mask6 (A ∪ B) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_or, mask6_testBit, mask6_testBit, mask6_testBit]
  by_cases hk : k < 6
  · simp [hk]
  · simp [hk]

private lemma mask6_and_ne_zero (A B : Finset (Fin 6)) :
    ((mask6 A &&& mask6 B) != 0) = true ↔ ¬ Disjoint A B := by
  rw [bne_iff_ne, ne_eq, Finset.not_disjoint_iff]
  constructor
  · intro hne
    have hex : ∃ k, (mask6 A &&& mask6 B).testBit k = true := by
      by_contra hall
      push Not at hall
      apply hne
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall k)
    obtain ⟨k, hk⟩ := hex
    rw [Nat.testBit_and, mask6_testBit, mask6_testBit] at hk
    by_cases h6 : k < 6
    · simp only [h6, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq] at hk
      exact ⟨⟨k, h6⟩, hk.1, hk.2⟩
    · simp [h6] at hk
  · rintro ⟨x, hxA, hxB⟩ h0
    have htb := congrArg (fun n => n.testBit x.val) h0
    rw [Nat.testBit_and, mask6_testBit_fin, mask6_testBit_fin, Nat.zero_testBit] at htb
    simp [hxA, hxB] at htb

private lemma mask6_sub_and (A B : Finset (Fin 6)) (hsub : A ⊆ B) :
    (mask6 A &&& mask6 B == mask6 A) = true := by
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, mask6_testBit, mask6_testBit]
  by_cases h6 : k < 6
  · simp only [h6, ↓reduceDIte]
    by_cases hm : (⟨k, h6⟩ : Fin 6) ∈ A
    · simp [hm, hsub hm]
    · simp [hm]
  · simp [h6]

private lemma mask6_surj (B : Finset (Fin 6)) (m : Nat) (hlt : m < 64)
    (hand : (m &&& mask6 B == m) = true) : ∃ A ⊆ B, mask6 A = m := by
  rw [beq_iff_eq] at hand
  let A : Finset (Fin 6) := Finset.univ.filter fun x => hasBit6 m x = true
  refine ⟨A, ?_, ?_⟩
  · intro x hx
    have hbx : m.testBit x.val = true := by
      rw [← hasBit6_eq_testBit]; exact (Finset.mem_filter.mp hx).2
    have htb := congrArg (fun n => n.testBit x.val) hand
    rw [Nat.testBit_and, mask6_testBit_fin, hbx, Bool.true_and] at htb
    exact of_decide_eq_true htb
  · apply Nat.eq_of_testBit_eq; intro k
    rw [mask6_testBit]
    by_cases h6 : k < 6
    · simp only [h6, ↓reduceDIte, A, Finset.mem_filter, Finset.mem_univ, true_and, hasBit6_eq_testBit]
      cases m.testBit k <;> rfl
    · simp only [h6, ↓reduceDIte]
      have hpow : (64 : Nat) ≤ 2 ^ k := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt hpow)).symm

private lemma mask6_hitSuperAge2 (A B C : Finset (Fin 6)) :
    ((mask6 A &&& mask6 C == 0) && (mask6 A &&& mask6 B != mask6 B)) = true ↔
      (Disjoint A C ∧ ¬ B ⊆ A) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨hAC, hAB⟩
    refine ⟨?_, fun hsub => hAB ?_⟩
    · by_contra hnd
      have hnz := (mask6_and_ne_zero A C).mpr hnd
      simp [hAC] at hnz
    · have h1 := beq_iff_eq.mp (mask6_sub_and B A hsub)
      rw [Nat.and_comm] at h1; exact h1
  · rintro ⟨hAC, hns⟩
    refine ⟨?_, fun heq => hns ?_⟩
    · by_contra hne
      exact ((mask6_and_ne_zero A C).mp (bne_iff_ne.mpr hne)) hAC
    · intro x hxB
      have htb := congrArg (fun n => n.testBit x.val) heq
      rw [Nat.testBit_and, mask6_testBit_fin, mask6_testBit_fin] at htb
      simp only [hxB, decide_true, Bool.and_true, decide_eq_true_eq] at htb
      exact htb

omit [Fintype G] in
/-- Helper: any 3 distinct `(2, 2)` pairs in `CD1Pairs22 g i` have union of size `≤ 6`. -/
lemma card_union_three_cd1Pairs22_le_six (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p0 p1 p2 : Finset (Fin m) × Finset (Fin m)}
    (hp0 : p0 ∈ CD1Pairs22 g i) (hp1 : p1 ∈ CD1Pairs22 g i) (hp2 : p2 ∈ CD1Pairs22 g i)
    (h01 : p0 ≠ p1) (h02 : p0 ≠ p2) (h12 : p1 ≠ p2) :
    ((p0.1 ∪ p0.2) ∪ (p1.1 ∪ p1.2) ∪ (p2.1 ∪ p2.2)).card ≤ 6 := by
  have hinfo : ∀ {p}, p ∈ CD1Pairs22 g i →
      p.1.card = 2 ∧ p.2.card = 2 ∧ Disjoint p.1 p.2 ∧
      2 • diff g i + ssum g p.1 = ssum g p.2 := by
    intro p hp
    have ⟨hcd, h1, h2⟩ := Finset.mem_filter.mp hp
    have hd := (Finset.mem_filter.mp hcd).2.1
    have heq := (Finset.mem_filter.mp hcd).2.2.2.2.2
    exact ⟨h1, h2, hd, heq⟩
  have hcross : ∀ {p q}, p ∈ CD1Pairs22 g i → q ∈ CD1Pairs22 g i → p ≠ q →
      ¬ Disjoint p.1 q.2 := by
    intro p q hp hq hne
    have ⟨h1a, h1b, hd1, heq1⟩ := hinfo hp
    have ⟨h2a, h2b, hd2, heq2⟩ := hinfo hq
    exact shiftPairs_cross_nonempty g hg (2 • diff g i) hd1 hd2 heq1 heq2 (by omega) hne
  have ⟨h0a, h0b, hd0, _⟩ := hinfo hp0
  have ⟨h1a, h1b, hd1, _⟩ := hinfo hp1
  have ⟨h2a, h2b, hd2, _⟩ := hinfo hp2
  let U0 := p0.1 ∪ p0.2
  let U1 := p1.1 ∪ p1.2
  let U2 := p2.1 ∪ p2.2
  have hU0_card : U0.card = 4 := by rw [Finset.card_union_of_disjoint hd0]; omega
  -- Helper: if `S.card = 2` and `¬ Disjoint S X` with `X ⊆ W`, then `(S \ W).card ≤ 1`.
  have hsdiff_le1 : ∀ (S X W : Finset (Fin m)), S.card = 2 → ¬ Disjoint S X → X ⊆ W →
      (S \ W).card ≤ 1 := by
    intro S X W hSc hnd hXW
    obtain ⟨x, hxS, hxX⟩ := Finset.not_disjoint_iff.mp hnd
    have hxW : x ∈ W := hXW hxX
    have h1 : 1 ≤ (S ∩ W).card := Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxS, hxW⟩⟩
    have h2 := Finset.card_sdiff_add_card_inter S W
    omega
  -- Helper: if `S.card = 2` and `¬ Disjoint S X₁` and `¬ Disjoint S X₂` with `Disjoint X₁ X₂`,
  -- and `X₁ ⊆ W`, `X₂ ⊆ W`, then `S ⊆ W`.
  have hsub_of_two_disj : ∀ (S X₁ X₂ W : Finset (Fin m)), S.card = 2 →
      ¬ Disjoint S X₁ → ¬ Disjoint S X₂ → Disjoint X₁ X₂ → X₁ ⊆ W → X₂ ⊆ W → S ⊆ W := by
    intro S X₁ X₂ W hSc hnd1 hnd2 hdX hX1 hX2
    obtain ⟨x₁, hx1S, hx1X⟩ := Finset.not_disjoint_iff.mp hnd1
    obtain ⟨x₂, hx2S, hx2X⟩ := Finset.not_disjoint_iff.mp hnd2
    have hne : x₁ ≠ x₂ := fun h => Finset.disjoint_left.mp hdX hx1X (h ▸ hx2X)
    have hsub2 : ({x₁, x₂} : Finset (Fin m)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard2 : ({x₁, x₂} : Finset (Fin m)).card = 2 := Finset.card_pair hne
    have hSeq : S = {x₁, x₂} := (Finset.eq_of_subset_of_card_le hsub2 (by omega)).symm
    rw [hSeq]
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hX1 hx1X
    · exact hX2 hx2X
  -- Also helper: if `p1.1 \ U0 ≠ ∅`, then `Disjoint p1.1 p0.1`!
  have hdisj_left : (p1.1 \ U0).card = 1 → Disjoint p1.1 p0.1 := by
    intro hcard1
    have hsp := Finset.card_sdiff_add_card_inter p1.1 U0
    have hinter1 : (p1.1 ∩ U0).card = 1 := by omega
    obtain ⟨y, hy1, hy02⟩ := Finset.not_disjoint_iff.mp (hcross hp1 hp0 (Ne.symm h01))
    rw [Finset.disjoint_left]
    intro x hx1 hx01
    have hx_in : x ∈ p1.1 ∩ U0 := Finset.mem_inter.mpr ⟨hx1, Finset.mem_union_left _ hx01⟩
    have hy_in : y ∈ p1.1 ∩ U0 := Finset.mem_inter.mpr ⟨hy1, Finset.mem_union_right _ hy02⟩
    have hxy : x = y := Finset.card_le_one.mp (by omega) x hx_in y hy_in
    exact Finset.disjoint_left.mp hd0 hx01 (hxy ▸ hy02)
  have hdisj_right : (p1.2 \ U0).card = 1 → Disjoint p1.2 p0.2 := by
    intro hcard1
    have hsp := Finset.card_sdiff_add_card_inter p1.2 U0
    have hinter1 : (p1.2 ∩ U0).card = 1 := by omega
    obtain ⟨y, hy01, hy12⟩ := Finset.not_disjoint_iff.mp (hcross hp0 hp1 h01)
    rw [Finset.disjoint_left]
    intro x hx12 hx02
    have hx_in : x ∈ p1.2 ∩ U0 := Finset.mem_inter.mpr ⟨hx12, Finset.mem_union_right _ hx02⟩
    have hy_in : y ∈ p1.2 ∩ U0 := Finset.mem_inter.mpr ⟨hy12, Finset.mem_union_left _ hy01⟩
    have hxy : x = y := Finset.card_le_one.mp (by omega) x hx_in y hy_in
    exact Finset.disjoint_left.mp hd0 hy01 (hxy ▸ hx02)
  have hp1a_le1 : (p1.1 \ U0).card ≤ 1 :=
    hsdiff_le1 p1.1 p0.2 U0 h1a (hcross hp1 hp0 (Ne.symm h01)) Finset.subset_union_right
  have hp1b_le1 : (p1.2 \ U0).card ≤ 1 :=
    hsdiff_le1 p1.2 p0.1 U0 h1b (by rw [disjoint_comm]; exact hcross hp0 hp1 h01) Finset.subset_union_left
  have hU1_sdiff : (U1 \ U0).card = (p1.1 \ U0).card + (p1.2 \ U0).card := by
    dsimp [U1]; rw [Finset.union_sdiff_distrib]
    exact Finset.card_union_of_disjoint
      (Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hd1))
  have hU01_card : (U0 ∪ U1).card = 4 + (p1.1 \ U0).card + (p1.2 \ U0).card := by
    have h1 := Finset.card_sdiff_add_card_inter U1 U0
    have h2 := Finset.card_union_add_card_inter U0 U1
    rw [Finset.inter_comm U1 U0] at h1
    omega
  have hp2a_le1 : (p2.1 \ (U0 ∪ U1)).card ≤ 1 :=
    hsdiff_le1 p2.1 p0.2 (U0 ∪ U1) h2a (hcross hp2 hp0 (Ne.symm h02))
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  have hp2b_le1 : (p2.2 \ (U0 ∪ U1)).card ≤ 1 :=
    hsdiff_le1 p2.2 p0.1 (U0 ∪ U1) h2b (by rw [disjoint_comm]; exact hcross hp0 hp2 h02)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hU012_card : (U0 ∪ U1 ∪ U2).card =
      (U0 ∪ U1).card + (p2.1 \ (U0 ∪ U1)).card + (p2.2 \ (U0 ∪ U1)).card := by
    have hU2_sdiff : (U2 \ (U0 ∪ U1)).card = (p2.1 \ (U0 ∪ U1)).card + (p2.2 \ (U0 ∪ U1)).card := by
      dsimp [U2]; rw [Finset.union_sdiff_distrib]
      exact Finset.card_union_of_disjoint
        (Finset.disjoint_of_subset_left Finset.sdiff_subset
          (Finset.disjoint_of_subset_right Finset.sdiff_subset hd2))
    have h1 := Finset.card_sdiff_add_card_inter U2 (U0 ∪ U1)
    have h2 := Finset.card_union_add_card_inter (U0 ∪ U1) U2
    rw [Finset.inter_comm U2 (U0 ∪ U1)] at h1
    omega
  have hif_a : (p1.1 \ U0).card = 1 → (p2.2 \ (U0 ∪ U1)).card = 0 := by
    intro h1
    have hsub : p2.2 ⊆ U0 ∪ U1 := hsub_of_two_disj p2.2 p0.1 p1.1 (U0 ∪ U1) h2b
      (by rw [disjoint_comm]; exact hcross hp0 hp2 h02)
      (by rw [disjoint_comm]; exact hcross hp1 hp2 h12)
      (hdisj_left h1).symm
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; simp
  have hif_b : (p1.2 \ U0).card = 1 → (p2.1 \ (U0 ∪ U1)).card = 0 := by
    intro h1
    have hsub : p2.1 ⊆ U0 ∪ U1 := hsub_of_two_disj p2.1 p0.2 p1.2 (U0 ∪ U1) h2a
      (hcross hp2 hp0 (Ne.symm h02))
      (hcross hp2 hp1 (Ne.symm h12))
      (hdisj_right h1).symm
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
      (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hsub]; simp
  change (U0 ∪ U1 ∪ U2).card ≤ 6
  by_cases ha : (p1.1 \ U0).card = 1 <;> by_cases hb : (p1.2 \ U0).card = 1
  · have := hif_a ha; have := hif_b hb; omega
  · have := hif_a ha; omega
  · have := hif_b hb; omega
  · omega

/-- **Case 5c (`|CD1Pairs22 g i| = 3`)**:
Every valid triple of `(2, 2)` pairs embeds into `Fin 6` and satisfies one of the four certified
branches of `checkAll3Cliques6`, yielding `4 * 2^m ≤ 3 * |G|`. -/
lemma case_cd1Pairs22_eq_three_four_thirds (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h4a : 4 • diff g i ≠ 0)
    (hge4 : ∀ p ∈ JointPairs g i, 4 ≤ p.1.card + p.2.card)
    (h22 : (CD1Pairs22 g i).card = 3) :
    4 * 2 ^ m ≤ 3 * Fintype.card G := by
  classical
  have h2a : 2 • diff g i ≠ 0 := hno2 i.succ 0 (Fin.succ_ne_zero i)
  -- Extract 3 distinct elements `p0, p1, p2 ∈ CD1Pairs22 g i`.
  obtain ⟨p0, hp0, hcard2⟩ : ∃ p0 ∈ CD1Pairs22 g i, ((CD1Pairs22 g i).erase p0).card = 2 := by
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < (CD1Pairs22 g i).card)
    exact ⟨p0, hp0, by rw [Finset.card_erase_of_mem hp0, h22]⟩
  obtain ⟨p1, hp1e, hcard1⟩ : ∃ p1 ∈ (CD1Pairs22 g i).erase p0,
      (((CD1Pairs22 g i).erase p0).erase p1).card = 1 := by
    obtain ⟨p1, hp1e⟩ := Finset.card_pos.mp (by omega : 0 < ((CD1Pairs22 g i).erase p0).card)
    exact ⟨p1, hp1e, by rw [Finset.card_erase_of_mem hp1e, hcard2]⟩
  obtain ⟨p2, hp2e⟩ := Finset.card_pos.mp (by omega : 0 < (((CD1Pairs22 g i).erase p0).erase p1).card)
  have h10 : p1 ≠ p0 := (Finset.mem_erase.mp hp1e).1
  have hp1 : p1 ∈ CD1Pairs22 g i := (Finset.mem_erase.mp hp1e).2
  have h21 : p2 ≠ p1 := (Finset.mem_erase.mp hp2e).1
  have h20 : p2 ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2e).2).1
  have hp2 : p2 ∈ CD1Pairs22 g i := (Finset.mem_erase.mp (Finset.mem_erase.mp hp2e).2).2
  -- Extract common properties of `(2, 2)` pairs.
  have hcd_of22 : ∀ {p}, p ∈ CD1Pairs22 g i → p ∈ CD1Pairs g i := fun hp => (Finset.mem_filter.mp hp).1
  have hcard_of22 : ∀ {p}, p ∈ CD1Pairs22 g i → p.1.card = 2 ∧ p.2.card = 2 :=
    fun hp => (Finset.mem_filter.mp hp).2
  have hdisj_of22 : ∀ {p}, p ∈ CD1Pairs22 g i → Disjoint p.1 p.2 :=
    fun hp => (Finset.mem_filter.mp (hcd_of22 hp)).2.1
  have hsub_of22 : ∀ {p}, p ∈ CD1Pairs22 g i →
      p.1 ⊆ Finset.univ.erase i ∧ p.2 ⊆ Finset.univ.erase i := fun hp => by
    have h := (Finset.mem_filter.mp (hcd_of22 hp)).1
    simpa [Finset.mem_product, Finset.mem_powerset] using h
  have heq_of22 : ∀ {p}, p ∈ CD1Pairs22 g i → 2 • diff g i + ssum g p.1 = ssum g p.2 :=
    fun hp => (Finset.mem_filter.mp (hcd_of22 hp)).2.2.2.2.2
  have hcross22 : ∀ {p q}, p ∈ CD1Pairs22 g i → q ∈ CD1Pairs22 g i → p ≠ q →
      ¬ Disjoint p.1 q.2 := fun hp hq hne =>
    shiftPairs_cross_nonempty g hg (2 • diff g i) (hdisj_of22 hp) (hdisj_of22 hq)
      (heq_of22 hp) (heq_of22 hq)
      (by have := hcard_of22 hp; have := hcard_of22 hq; omega) hne
  -- Define `U := (p0.1 ∪ p0.2) ∪ (p1.1 ∪ p1.2) ∪ (p2.1 ∪ p2.2)` (`U.card ≤ 6`, `i ∉ U`).
  let U0 := p0.1 ∪ p0.2
  let U := U0 ∪ (p1.1 ∪ p1.2) ∪ (p2.1 ∪ p2.2)
  have hU_le6 : U.card ≤ 6 :=
    card_union_three_cd1Pairs22_le_six g hg i hp0 hp1 hp2 h10.symm h20.symm h21.symm
  have hU_sub_er : U ⊆ Finset.univ.erase i := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.union_subset (hsub_of22 hp0).1 (hsub_of22 hp0).2
    · exact Finset.union_subset (hsub_of22 hp1).1 (hsub_of22 hp1).2
    · exact Finset.union_subset (hsub_of22 hp2).1 (hsub_of22 hp2).2
  -- Build an embedding `φ : Fin m → Fin 6` injective on `U`, sending `p0` to `((0, 1), (2, 3))`!
  obtain ⟨a0, a1, ha01, hp01_eq⟩ := Finset.card_eq_two.mp (hcard_of22 hp0).1
  obtain ⟨b0, b1, hb01, hp02_eq⟩ := Finset.card_eq_two.mp (hcard_of22 hp0).2
  have hab_ne : a0 ≠ b0 ∧ a0 ≠ b1 ∧ a1 ≠ b0 ∧ a1 ≠ b1 := by
    have hd := hdisj_of22 hp0
    rw [hp01_eq, hp02_eq] at hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact Finset.disjoint_left.mp hd (by simp : a0 ∈ ({a0, a1} : Finset (Fin m))) (by simp [h])
    · intro h; exact Finset.disjoint_left.mp hd (by simp : a0 ∈ ({a0, a1} : Finset (Fin m))) (by simp [h])
    · intro h; exact Finset.disjoint_left.mp hd (by simp : a1 ∈ ({a0, a1} : Finset (Fin m))) (by simp [h])
    · intro h; exact Finset.disjoint_left.mp hd (by simp : a1 ∈ ({a0, a1} : Finset (Fin m))) (by simp [h])
  have hU0_eq : U0 = {a0, a1, b0, b1} := by
    dsimp only [U0]; rw [hp01_eq, hp02_eq]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with (h | h) | (h | h) <;> simp [h],
      fun h => by rcases h with h | h | h | h <;> simp [h]⟩
  have hU0_card : U0.card = 4 := by
    rw [Finset.card_union_of_disjoint (hdisj_of22 hp0), (hcard_of22 hp0).1, (hcard_of22 hp0).2]
  have hR_le2 : (U \ U0).card ≤ 2 := by
    have h1 := Finset.card_sdiff_add_card_inter U U0
    have h2 : U ∩ U0 = U0 := Finset.inter_eq_right.mpr
      (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
    rw [h2, hU0_card] at h1; omega
  let Rlist := (U \ U0).toList
  have hRlist_nodup : Rlist.Nodup := Finset.nodup_toList _
  have hRlist_len : Rlist.length ≤ 2 := by rw [Finset.length_toList]; exact hR_le2
  let matchRem : List (Fin m) → Fin m → Fin 6
    | [], _ => 4
    | [r0], y => if y = r0 then 4 else 5
    | r0 :: r1 :: _, y => if y = r0 then 4 else if y = r1 then 5 else 5
  let φ : Fin m → Fin 6 := fun y =>
    if y = a0 then 0
    else if y = a1 then 1
    else if y = b0 then 2
    else if y = b1 then 3
    else matchRem Rlist y
  have hφ_vals : φ a0 = 0 ∧ φ a1 = 1 ∧ φ b0 = 2 ∧ φ b1 = 3 := by
    refine ⟨by simp [φ], by simp [φ, ha01.symm], by simp [φ, hab_ne.1.symm, hab_ne.2.2.1.symm],
      by simp [φ, hab_ne.2.1.symm, hab_ne.2.2.2.symm, hb01.symm]⟩
  have hφ_ge4 : ∀ y ∈ U \ U0, (φ y = 4 ∨ φ y = 5) ∧ (φ y).val ≥ 4 := by
    intro y hy
    have hnot0 : y ∉ U0 := (Finset.mem_sdiff.mp hy).2
    rw [hU0_eq] at hnot0
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot0
    have hyR : y ∈ Rlist := Finset.mem_toList.mpr hy
    dsimp only [φ]
    simp only [hnot0.1, hnot0.2.1, hnot0.2.2.1, hnot0.2.2.2, ↓reduceIte]
    have hlen := hRlist_len
    have hnd := hRlist_nodup
    cases hRL : Rlist with
    | nil => rw [hRL] at hyR; simp at hyR
    | cons r0 tail =>
        rw [hRL] at hyR hlen hnd
        cases tail with
        | nil =>
            simp only [List.mem_singleton] at hyR; subst hyR; simp [matchRem]
        | cons r1 rest =>
            simp only [List.length_cons] at hlen
            have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
            subst hrest
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hyR
            rcases hyR with rfl | rfl
            · simp [matchRem]
            · have hy_ne : y ≠ r0 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
              simp [matchRem, hy_ne]
  have hφ_inj : Set.InjOn φ U := by
    intro x hx y hy hxy
    by_cases hx0 : x ∈ U0 <;> by_cases hy0 : y ∈ U0
    · rw [hU0_eq] at hx0 hy0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx0 hy0
      rcases hx0 with rfl | rfl | rfl | rfl <;> rcases hy0 with rfl | rfl | rfl | rfl <;>
        simp [hφ_vals] at hxy ⊢
    · exfalso
      have hge := (hφ_ge4 y (Finset.mem_sdiff.mpr ⟨hy, hy0⟩)).2
      rw [hU0_eq] at hx0; simp only [Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl | rfl | rfl <;> simp [hφ_vals] at hxy <;> omega
    · exfalso
      have hge := (hφ_ge4 x (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)).2
      rw [hU0_eq] at hy0; simp only [Finset.mem_insert, Finset.mem_singleton] at hy0
      rcases hy0 with rfl | rfl | rfl | rfl <;> simp [hφ_vals] at hxy <;> omega
    · have hxR : x ∈ Rlist := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hx, hx0⟩)
      have hyR : y ∈ Rlist := Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hy, hy0⟩)
      rw [hU0_eq] at hx0 hy0; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx0 hy0
      dsimp only [φ] at hxy
      simp only [hx0.1, hx0.2.1, hx0.2.2.1, hx0.2.2.2, hy0.1, hy0.2.1, hy0.2.2.1, hy0.2.2.2,
        ↓reduceIte] at hxy
      have hlen := hRlist_len
      have hnd := hRlist_nodup
      cases hRL : Rlist with
      | nil => rw [hRL] at hxR; simp at hxR
      | cons r0 tail =>
          rw [hRL] at hxR hyR hlen hnd hxy
          cases tail with
          | nil =>
              simp only [List.mem_singleton] at hxR hyR; rw [hxR, hyR]
          | cons r1 rest =>
              simp only [List.length_cons] at hlen
              have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hrest
              have hr01 : r1 ≠ r0 := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR hyR
              rcases hxR with rfl | rfl <;> rcases hyR with rfl | rfl
              · rfl
              · simp [matchRem, hr01] at hxy
              · simp [matchRem, hr01] at hxy
              · rfl
  -- Encode any subset of `U` into a 6-bit mask via `mask6 (S.image φ)`!
  let encMask : Finset (Fin m) → Nat := fun S => mask6 (S.image φ)
  have hencMask_bit : ∀ (S : Finset (Fin m)) (x : Fin 6),
      hasBit6 (encMask S) x = true ↔ x ∈ S.image φ :=
    fun S x => hasBit6_mask6 (S.image φ) x
  have hencMask_eq_pair : ∀ {S : Finset (Fin m)} (u v : Fin 6) (huv : u < v),
      S.image φ = {u, v} → encMask S = mask2_6 (u, v) := by
    intro S u v huv hImg
    dsimp [encMask, mask6]; rw [hImg, Finset.sum_pair (ne_of_lt huv)]
    have hgen : ∀ (a b : Fin 6), a < b → ((1 : Nat) <<< a.val) + ((1 : Nat) <<< b.val) = mask2_6 (a, b) := by
      decide
    exact hgen u v huv
  -- Encode any `S ⊆ U` of size 2 into ordered pair `(u, v)` with `u < v`.
  have henc2_ex : ∀ {S : Finset (Fin m)}, S ⊆ U → S.card = 2 →
      ∃ P : Fin 6 × Fin 6, P.1 < P.2 ∧ S.image φ = {P.1, P.2} ∧ mask2_6 P = encMask S := by
    intro S hSU hSc
    have hImg_card : (S.image φ).card = 2 := by
      rw [Finset.card_image_of_injOn (hφ_inj.mono hSU), hSc]
    obtain ⟨u, v, huv, hImg⟩ := Finset.card_eq_two.mp hImg_card
    by_cases hlt : u < v
    · exact ⟨(u, v), hlt, hImg, (hencMask_eq_pair u v hlt hImg).symm⟩
    · have hgt : v < u := lt_of_le_of_ne (le_of_not_gt hlt) huv.symm
      have hImg' : S.image φ = {v, u} := by rw [hImg, Finset.pair_comm]
      exact ⟨(v, u), hgt, hImg', (hencMask_eq_pair v u hgt hImg').symm⟩
  -- Encode `p0, p1, p2` into `P22_6'`: `p0` encodes to `p0_6' = ((0, 1), (2, 3))`!
  have hp0_enc1 : p0.1.image φ = {0, 1} := by rw [hp01_eq]; simp [hφ_vals]
  have hp0_enc2 : p0.2.image φ = {2, 3} := by rw [hp02_eq]; simp [hφ_vals]
  have hp0_mask1 : mask2_6 p0_6'.1 = encMask p0.1 :=
    (hencMask_eq_pair 0 1 (by decide) hp0_enc1).symm
  have hp0_mask2 : mask2_6 p0_6'.2 = encMask p0.2 :=
    (hencMask_eq_pair 2 3 (by decide) hp0_enc2).symm
  have hp1_sub1 : p1.1 ⊆ U := Finset.Subset.trans Finset.subset_union_left
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  have hp1_sub2 : p1.2 ⊆ U := Finset.Subset.trans Finset.subset_union_right
    (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
  have hp2_sub1 : p2.1 ⊆ U := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_right
  have hp2_sub2 : p2.2 ⊆ U := Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  obtain ⟨P1a, hP1a_lt, hP1a_img, hP1a_m⟩ := henc2_ex hp1_sub1 (hcard_of22 hp1).1
  obtain ⟨P1b, hP1b_lt, hP1b_img, hP1b_m⟩ := henc2_ex hp1_sub2 (hcard_of22 hp1).2
  obtain ⟨P2a, hP2a_lt, hP2a_img, hP2a_m⟩ := henc2_ex hp2_sub1 (hcard_of22 hp2).1
  obtain ⟨P2b, hP2b_lt, hP2b_img, hP2b_m⟩ := henc2_ex hp2_sub2 (hcard_of22 hp2).2
  let q1 : P22_6' := (P1a, P1b)
  let q2 : P22_6' := (P2a, P2b)
  -- Helper: `q1, q2 ∈ allPairs6'` and `compat6'` holds pairwise!
  have hmem_all : ∀ {p : Finset (Fin m) × Finset (Fin m)} (Pa Pb : Fin 6 × Fin 6),
      p ∈ CD1Pairs22 g i → p.1 ⊆ U → p.2 ⊆ U →
      Pa.1 < Pa.2 → Pb.1 < Pb.2 → p.1.image φ = {Pa.1, Pa.2} → p.2.image φ = {Pb.1, Pb.2} →
      (Pa, Pb) ∈ allPairs6' := by
    intro p Pa Pb hp hU1 hU2 hltA hltB hImgA hImgB
    have hdisj_img : Disjoint (p.1.image φ) (p.2.image φ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, heq⟩
      have hy_eq : y2 = y1 := hφ_inj (hU2 hy2) (hU1 hy1) heq
      exact Finset.disjoint_left.mp (hdisj_of22 hp) hy1 (hy_eq ▸ hy2)
    rw [hImgA, hImgB] at hdisj_img
    exact mem_allPairs6'_of_valid Pa.1 Pa.2 Pb.1 Pb.2 hltA hltB
      (fun h => Finset.disjoint_left.mp hdisj_img (by simp : Pa.1 ∈ ({Pa.1, Pa.2} : Finset (Fin 6))) (by simp [h]))
      (fun h => Finset.disjoint_left.mp hdisj_img (by simp : Pa.1 ∈ ({Pa.1, Pa.2} : Finset (Fin 6))) (by simp [h]))
      (fun h => Finset.disjoint_left.mp hdisj_img (by simp : Pa.2 ∈ ({Pa.1, Pa.2} : Finset (Fin 6))) (by simp [h]))
      (fun h => Finset.disjoint_left.mp hdisj_img (by simp : Pa.2 ∈ ({Pa.1, Pa.2} : Finset (Fin 6))) (by simp [h]))
  have hq1_mem : q1 ∈ allPairs6' :=
    hmem_all P1a P1b hp1 hp1_sub1 hp1_sub2 hP1a_lt hP1b_lt hP1a_img hP1b_img
  have hq2_mem : q2 ∈ allPairs6' :=
    hmem_all P2a P2b hp2 hp2_sub1 hp2_sub2 hP2a_lt hP2b_lt hP2a_img hP2b_img
  -- Helper: mask bitand nonzero iff sets overlap (for subsets of `U`)!
  have hbitand_nz : ∀ (A B : Finset (Fin m)), A ⊆ U → B ⊆ U →
      (((encMask A &&& encMask B) != 0) = true ↔ ¬ Disjoint A B) := by
    intro A B hAU hBU
    dsimp only [encMask]
    rw [mask6_and_ne_zero (A.image φ) (B.image φ)]
    constructor
    · intro hnd hdisj; apply hnd
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, heq⟩
      exact Finset.disjoint_left.mp hdisj hy1 ((hφ_inj (hBU hy2) (hAU hy1) heq) ▸ hy2)
    · intro hnd hdisj; apply hnd
      rw [Finset.disjoint_left]; intro y hy1 hy2
      exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem φ hy1) (Finset.mem_image_of_mem φ hy2)
  have hcompat_of : ∀ {p q : Finset (Fin m) × Finset (Fin m)} (P Q : P22_6'),
      p ∈ CD1Pairs22 g i → q ∈ CD1Pairs22 g i → p ≠ q →
      p.1 ⊆ U → p.2 ⊆ U → q.1 ⊆ U → q.2 ⊆ U →
      mask2_6 P.1 = encMask p.1 → mask2_6 P.2 = encMask p.2 →
      mask2_6 Q.1 = encMask q.1 → mask2_6 Q.2 = encMask q.2 →
      compat6' P Q = true := by
    intro p q P Q hp hq hne hp1U hp2U hq1U hq2U hPm1 hPm2 hQm1 hQm2
    simp only [compat6', Bool.and_eq_true, bne_iff_ne]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro heq; apply hne
      have h1 : encMask p.1 = encMask q.1 := by rw [← hPm1, ← hQm1, heq]
      have h2 : encMask p.2 = encMask q.2 := by rw [← hPm2, ← hQm2, heq]
      have heq1 : p.1 = q.1 := by
        ext y; constructor <;> intro hy
        · have hx : φ y ∈ q.1.image φ := (hencMask_bit q.1 (φ y)).mp (h1 ▸ (hencMask_bit p.1 (φ y)).mpr (Finset.mem_image_of_mem φ hy))
          rcases Finset.mem_image.mp hx with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (hq1U hz) (hp1U hy) hzy]
        · have hx : φ y ∈ p.1.image φ := (hencMask_bit p.1 (φ y)).mp (h1.symm ▸ (hencMask_bit q.1 (φ y)).mpr (Finset.mem_image_of_mem φ hy))
          rcases Finset.mem_image.mp hx with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (hp1U hz) (hq1U hy) hzy]
      have heq2 : p.2 = q.2 := by
        ext y; constructor <;> intro hy
        · have hx : φ y ∈ q.2.image φ := (hencMask_bit q.2 (φ y)).mp (h2 ▸ (hencMask_bit p.2 (φ y)).mpr (Finset.mem_image_of_mem φ hy))
          rcases Finset.mem_image.mp hx with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (hq2U hz) (hp2U hy) hzy]
        · have hx : φ y ∈ p.2.image φ := (hencMask_bit p.2 (φ y)).mp (h2.symm ▸ (hencMask_bit q.2 (φ y)).mpr (Finset.mem_image_of_mem φ hy))
          rcases Finset.mem_image.mp hx with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (hp2U hz) (hq2U hy) hzy]
      exact Prod.ext heq1 heq2
    · rw [hPm1, hQm2]; exact bne_iff_ne.mp ((hbitand_nz p.1 q.2 hp1U hq2U).mpr (hcross22 hp hq hne))
    · rw [hQm1, hPm2]; exact bne_iff_ne.mp ((hbitand_nz q.1 p.2 hq1U hp2U).mpr (hcross22 hq hp hne.symm))
  have hp0_sub1 : p0.1 ⊆ U := Finset.Subset.trans Finset.subset_union_left
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hp0_sub2 : p0.2 ⊆ U := Finset.Subset.trans Finset.subset_union_right
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
  have hc01 : compat6' p0_6' q1 = true :=
    hcompat_of p0_6' q1 hp0 hp1 h10.symm hp0_sub1 hp0_sub2 hp1_sub1 hp1_sub2
      hp0_mask1 hp0_mask2 hP1a_m hP1b_m
  have hc02 : compat6' p0_6' q2 = true :=
    hcompat_of p0_6' q2 hp0 hp2 h20.symm hp0_sub1 hp0_sub2 hp2_sub1 hp2_sub2
      hp0_mask1 hp0_mask2 hP2a_m hP2b_m
  have hc12 : compat6' q1 q2 = true :=
    hcompat_of q1 q2 hp1 hp2 h21.symm hp1_sub1 hp1_sub2 hp2_sub1 hp2_sub2
      hP1a_m hP1b_m hP2a_m hP2b_m
  -- Invoke the `Fin 6` certified theorem `fin6_three_clique_ok`!
  have hok := fin6_three_clique_ok q1 q2 hq1_mem hq2_mem hc01 hc02 hc12
  -- Helper: `encMask U = uMask6 q1 q2` and `hasBit6 (uMask6 q1 q2) x ↔ x ∈ U.image φ`!
  have huMask_eq : uMask6 q1 q2 = encMask U := by
    dsimp only [uMask6, encMask, U, U0]
    rw [hp0_mask1, hp0_mask2, hP1a_m, hP1b_m, hP2a_m, hP2b_m]
    dsimp only [encMask]
    rw [mask6_or, mask6_or, mask6_or, mask6_or, mask6_or,
      Finset.image_union, Finset.image_union, Finset.image_union,
      Finset.image_union, Finset.image_union]
    congr 1; ext x; simp
  -- Helper: for any `y ∈ U`, `vec6' p_enc (φ y) = (if y ∈ p.1 then 1 else 0) - (if y ∈ p.2 then 1 else 0)`!
  have hvec_eq : ∀ {p : Finset (Fin m) × Finset (Fin m)} (P : P22_6'),
      p.1 ⊆ U → p.2 ⊆ U → mask2_6 P.1 = encMask p.1 → mask2_6 P.2 = encMask p.2 →
      ∀ y ∈ U, vec6' P (φ y) = (if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0) := by
    intro p P hp1U hp2U hPm1 hPm2 y hyU
    have hmem1 : hasBit6 (mask2_6 P.1) (φ y) = true ↔ y ∈ p.1 := by
      rw [hPm1, hencMask_bit]
      exact ⟨fun h => by rcases Finset.mem_image.mp h with ⟨z, hz, hzy⟩; rwa [← hφ_inj (hp1U hz) hyU hzy],
        fun h => Finset.mem_image_of_mem φ h⟩
    have hmem2 : hasBit6 (mask2_6 P.2) (φ y) = true ↔ y ∈ p.2 := by
      rw [hPm2, hencMask_bit]
      exact ⟨fun h => by rcases Finset.mem_image.mp h with ⟨z, hz, hzy⟩; rwa [← hφ_inj (hp2U hz) hyU hzy],
        fun h => Finset.mem_image_of_mem φ h⟩
    dsimp [vec6']
    by_cases h1 : y ∈ p.1 <;> by_cases h2 : y ∈ p.2
    · simp [hmem1.mpr h1, hmem2.mpr h2, h1, h2]
    · simp [hmem1.mpr h1, Bool.eq_false_iff.mpr (mt hmem2.mp h2), h1, h2]
    · simp [Bool.eq_false_iff.mpr (mt hmem1.mp h1), hmem2.mpr h2, h1, h2]
    · simp [Bool.eq_false_iff.mpr (mt hmem1.mp h1), Bool.eq_false_iff.mpr (mt hmem2.mp h2), h1, h2]
  -- Helper: outside `U.image φ`, `vec6'` is `0`!
  have hvec_zero : ∀ {p : Finset (Fin m) × Finset (Fin m)} (P : P22_6'),
      p.1 ⊆ U → p.2 ⊆ U → mask2_6 P.1 = encMask p.1 → mask2_6 P.2 = encMask p.2 →
      ∀ x : Fin 6, x ∉ U.image φ → vec6' P x = 0 := by
    intro p P hp1U hp2U hPm1 hPm2 x hx
    have hn1 : hasBit6 (mask2_6 P.1) x = false := Bool.eq_false_iff.mpr fun h => by
      rw [hPm1, hencMask_bit] at h
      exact hx (Finset.image_subset_image hp1U h)
    have hn2 : hasBit6 (mask2_6 P.2) x = false := Bool.eq_false_iff.mpr fun h => by
      rw [hPm2, hencMask_bit] at h
      exact hx (Finset.image_subset_image hp2U h)
    simp [vec6', hn1, hn2]
  -- Split `hok` into its 4 certified branches!
  simp only [okTriple6, Bool.or_eq_true] at hok
  rcases hok with ((hkilled | hage2) | hdisjA) | horbit0
  · -- **Branch 1 (`killedTriple6 q1 q2 = true`)**: contradicts `NoTwoTorsionDiff` or `4 a_i ≠ 0`!
    exfalso
    simp only [killedTriple6, List.any_eq_true, Bool.or_eq_true] at hkilled
    obtain ⟨⟨s0, s1, s2⟩, _, h2T | h4A⟩ := hkilled
    · -- `isKill2T6`: `s0 + s1 + s2 = 0`, one `+2`, one `-2`, rest `0` ⇒ `2(a_x - a_y) = 0`!
      simp only [isKill2T6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h2T
      obtain ⟨⟨⟨hs_sum, hlen2⟩, hlenm2⟩, hall_v⟩ := h2T
      have hex2 : ∃ x2 : Fin 6, tripleVec6 q1 q2 s0 s1 s2 x2 = 2 := by
        have hne : ((List.finRange 6).filter fun x => tripleVec6 q1 q2 s0 s1 s2 x == 2) ≠ [] :=
          fun h => by rw [h] at hlen2; simp at hlen2
        obtain ⟨x2, hx2⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨x2, beq_iff_eq.mp (List.mem_filter.mp hx2).2⟩
      have hexm2 : ∃ xm2 : Fin 6, tripleVec6 q1 q2 s0 s1 s2 xm2 = -2 := by
        have hne : ((List.finRange 6).filter fun x => tripleVec6 q1 q2 s0 s1 s2 x == -2) ≠ [] :=
          fun h => by rw [h] at hlenm2; simp at hlenm2
        obtain ⟨xm2, hxm2⟩ := List.exists_mem_of_ne_nil _ hne
        exact ⟨xm2, beq_iff_eq.mp (List.mem_filter.mp hxm2).2⟩
      obtain ⟨x2, hx2⟩ := hex2
      obtain ⟨xm2, hxm2⟩ := hexm2
      have hx2_mem : x2 ∈ U.image φ := by
        by_contra hnot
        have h0 : tripleVec6 q1 q2 s0 s1 s2 x2 = 0 := by
          simp [tripleVec6, hvec_zero p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 x2 hnot,
            hvec_zero q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m x2 hnot,
            hvec_zero q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m x2 hnot]
        omega
      have hxm2_mem : xm2 ∈ U.image φ := by
        by_contra hnot
        have h0 : tripleVec6 q1 q2 s0 s1 s2 xm2 = 0 := by
          simp [tripleVec6, hvec_zero p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 xm2 hnot,
            hvec_zero q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m xm2 hnot,
            hvec_zero q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m xm2 hnot]
        omega
      obtain ⟨y2, hy2U, hy2φ⟩ := Finset.mem_image.mp hx2_mem
      obtain ⟨ym2, hym2U, hym2φ⟩ := Finset.mem_image.mp hxm2_mem
      have hy_ne : y2 ≠ ym2 := fun h => by
        have hEqx : x2 = xm2 := hy2φ.symm.trans (h ▸ hym2φ)
        rw [hEqx] at hx2; omega
      -- Uniqueness of `x2` and `xm2` in `List.finRange 6`!
      have huniq2 : ∀ x : Fin 6, tripleVec6 q1 q2 s0 s1 s2 x = 2 → x = x2 := by
        intro x hx
        have h1 : x ∈ (List.finRange 6).filter (fun z => tripleVec6 q1 q2 s0 s1 s2 z == 2) :=
          List.mem_filter.mpr ⟨List.mem_finRange x, beq_iff_eq.mpr hx⟩
        have h2 : x2 ∈ (List.finRange 6).filter (fun z => tripleVec6 q1 q2 s0 s1 s2 z == 2) :=
          List.mem_filter.mpr ⟨List.mem_finRange x2, beq_iff_eq.mpr hx2⟩
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen2
        rw [ha, List.mem_singleton] at h1 h2; rw [h1, h2]
      have huniqm2 : ∀ x : Fin 6, tripleVec6 q1 q2 s0 s1 s2 x = -2 → x = xm2 := by
        intro x hx
        have h1 : x ∈ (List.finRange 6).filter (fun z => tripleVec6 q1 q2 s0 s1 s2 z == -2) :=
          List.mem_filter.mpr ⟨List.mem_finRange x, beq_iff_eq.mpr hx⟩
        have h2 : xm2 ∈ (List.finRange 6).filter (fun z => tripleVec6 q1 q2 s0 s1 s2 z == -2) :=
          List.mem_filter.mpr ⟨List.mem_finRange xm2, beq_iff_eq.mpr hxm2⟩
        obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlenm2
        rw [ha, List.mem_singleton] at h1 h2; rw [h1, h2]
      -- Compute linear combination of the 3 `(2, 2)` equations!
      let d : Fin m → ℤ := fun y =>
        s0 * ((if y ∈ p0.1 then 1 else 0) - (if y ∈ p0.2 then 1 else 0)) +
        s1 * ((if y ∈ p1.1 then 1 else 0) - (if y ∈ p1.2 then 1 else 0)) +
        s2 * ((if y ∈ p2.1 then 1 else 0) - (if y ∈ p2.2 then 1 else 0))
      have hd_rel : ∑ y : Fin m, d y • diff g y = 0 := by
        have hterm : ∀ {p : Finset (Fin m) × Finset (Fin m)} (s : ℤ), p ∈ CD1Pairs22 g i →
            ∑ y : Fin m, (s * ((if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0))) • diff g y =
            -(s • (2 • diff g i)) := by
          intro p s hp
          have h1 : ∑ y : Fin m, (s * ((if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0))) • diff g y =
              s • (ssum g p.1 - ssum g p.2) := by
            simp only [mul_zsmul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib,
              ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_mem, Finset.univ_inter]; rfl
          rw [h1, ← heq_of22 hp]
          have h2 : ssum g p.1 - (2 • diff g i + ssum g p.1) = -(2 • diff g i) := by abel
          rw [h2, smul_neg]
        simp only [d, add_smul, Finset.sum_add_distrib, hterm s0 hp0, hterm s1 hp1, hterm s2 hp2]
        rw [← neg_add, ← neg_add, ← add_zsmul, ← add_zsmul, hs_sum, zero_zsmul, neg_zero]
      have hd_val : ∀ y : Fin m, d y = if y = y2 then 2 else if y = ym2 then -2 else 0 := by
        intro y
        by_cases hyU : y ∈ U
        · have heq_v : d y = tripleVec6 q1 q2 s0 s1 s2 (φ y) := by
            dsimp [d, tripleVec6]
            rw [hvec_eq p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 y hyU,
              hvec_eq q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m y hyU,
              hvec_eq q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m y hyU]
          rw [heq_v]
          have hcase := hall_v (φ y) (List.mem_finRange _)
          rcases hcase with (hm | h0) | hp
          · have hφeq : φ y = xm2 := huniqm2 (φ y) hm
            have hyeq : y = ym2 := hφ_inj hyU hym2U (hφeq.trans hym2φ.symm)
            rw [hm]; simp [hyeq, hy_ne.symm]
          · by_cases h1 : y = y2
            · subst h1; rw [hy2φ] at h0; omega
            · by_cases h2 : y = ym2
              · subst h2; rw [hym2φ] at h0; omega
              · simp [h1, h2, h0]
          · have hφeq : φ y = x2 := huniq2 (φ y) hp
            have hyeq : y = y2 := hφ_inj hyU hy2U (hφeq.trans hy2φ.symm)
            rw [hp]; simp [hyeq]
        · have hnot : ∀ {p : Finset (Fin m) × Finset (Fin m)},
              p.1 ⊆ U → p.2 ⊆ U → y ∉ p.1 ∧ y ∉ p.2 := fun h1 h2 => ⟨fun h => hyU (h1 h), fun h => hyU (h2 h)⟩
          have n0 := hnot hp0_sub1 hp0_sub2; have n1 := hnot hp1_sub1 hp1_sub2
          have n2 := hnot hp2_sub1 hp2_sub2
          have h1 : y ≠ y2 := fun h => hyU (h ▸ hy2U)
          have h2 : y ≠ ym2 := fun h => hyU (h ▸ hym2U)
          simp [d, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, h1, h2]
      have hsum_2T : ∑ y : Fin m, d y • diff g y = 2 • (g y2.succ - g ym2.succ) := by
        have h1 : ∑ y : Fin m, d y • diff g y = (2 : ℤ) • diff g y2 + (-2 : ℤ) • diff g ym2 := by
          have hcongr : ∀ y : Fin m, d y • diff g y =
              (if y = y2 then (2 : ℤ) • diff g y2 else 0) +
              (if y = ym2 then (-2 : ℤ) • diff g ym2 else 0) := by
            intro y; rw [hd_val y]
            by_cases h1 : y = y2
            · subst h1; simp [hy_ne]
            · by_cases h2 : y = ym2
              · subst h2; simp [h1]
              · simp [h1, h2]
          simp [hcongr, Finset.sum_add_distrib]
        rw [h1]
        have hd_eq : g y2.succ - g ym2.succ = diff g y2 - diff g ym2 := by simp [diff]
        rw [hd_eq, two_nsmul, show (2 : ℤ) • diff g y2 = diff g y2 + diff g y2 by
          rw [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul],
          show (-2 : ℤ) • diff g ym2 = -(diff g ym2 + diff g ym2) by
          rw [show (-2 : ℤ) = -(1 + 1) by rfl, neg_zsmul, add_zsmul, one_zsmul]]
        abel
      rw [hsum_2T] at hd_rel
      exact hno2 y2.succ ym2.succ (fun h => hy_ne (Fin.succ_injective _ h)) hd_rel
    · -- `isKill4A6`: `s0 + s1 + s2 ∈ {2, -2}` and `v = 0` everywhere ⇒ `4 a_i = 0`!
      simp only [isKill4A6, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h4A
      obtain ⟨hs_sum, hall0⟩ := h4A
      let d : Fin m → ℤ := fun y =>
        s0 * ((if y ∈ p0.1 then 1 else 0) - (if y ∈ p0.2 then 1 else 0)) +
        s1 * ((if y ∈ p1.1 then 1 else 0) - (if y ∈ p1.2 then 1 else 0)) +
        s2 * ((if y ∈ p2.1 then 1 else 0) - (if y ∈ p2.2 then 1 else 0))
      have hd_zero : ∀ y : Fin m, d y = 0 := by
        intro y
        by_cases hyU : y ∈ U
        · have heq_v : d y = tripleVec6 q1 q2 s0 s1 s2 (φ y) := by
            dsimp [d, tripleVec6]
            rw [hvec_eq p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 y hyU,
              hvec_eq q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m y hyU,
              hvec_eq q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m y hyU]
          rw [heq_v]; exact hall0 (φ y) (List.mem_finRange _)
        · have hnot : ∀ {p : Finset (Fin m) × Finset (Fin m)},
              p.1 ⊆ U → p.2 ⊆ U → y ∉ p.1 ∧ y ∉ p.2 := fun h1 h2 => ⟨fun h => hyU (h1 h), fun h => hyU (h2 h)⟩
          have n0 := hnot hp0_sub1 hp0_sub2; have n1 := hnot hp1_sub1 hp1_sub2
          have n2 := hnot hp2_sub1 hp2_sub2
          simp [d, n0.1, n0.2, n1.1, n1.2, n2.1, n2.2]
      have hterm : ∀ {p : Finset (Fin m) × Finset (Fin m)} (s : ℤ), p ∈ CD1Pairs22 g i →
          ∑ y : Fin m, (s * ((if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0))) • diff g y =
          -(s • (2 • diff g i)) := by
        intro p s hp
        have h1 : ∑ y : Fin m, (s * ((if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0))) • diff g y =
            s • (ssum g p.1 - ssum g p.2) := by
          simp only [mul_zsmul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib,
            ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_mem, Finset.univ_inter]; rfl
        rw [h1, ← heq_of22 hp]
        have h2 : ssum g p.1 - (2 • diff g i + ssum g p.1) = -(2 • diff g i) := by abel
        rw [h2, smul_neg]
      have hsum0 : -((s0 + s1 + s2) • (2 • diff g i)) = 0 := by
        calc -((s0 + s1 + s2) • (2 • diff g i))
            = -(s0 • (2 • diff g i)) + -(s1 • (2 • diff g i)) + -(s2 • (2 • diff g i)) := by
                rw [add_zsmul, add_zsmul, neg_add, neg_add]
          _ = ∑ y : Fin m, d y • diff g y := by
                simp only [d, add_smul, Finset.sum_add_distrib, hterm s0 hp0, hterm s1 hp1, hterm s2 hp2]
          _ = 0 := by simp [hd_zero]
      rcases hs_sum with hpos | hneg
      · rw [hpos] at hsum0
        apply h4a
        have h1 : (2 : ℤ) • (2 • diff g i) = 0 := neg_eq_zero.mp hsum0
        calc 4 • diff g i = 2 • (2 • diff g i) := by rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul]
          _ = (2 : ℤ) • (2 • diff g i) := (natCast_zsmul (2 • diff g i) 2).symm
          _ = 0 := h1
      · rw [hneg] at hsum0
        apply h4a
        have h1 : (2 : ℤ) • (2 • diff g i) = 0 := by
          simpa [neg_zsmul, neg_neg] using hsum0
        calc 4 • diff g i = 2 • (2 • diff g i) := by rw [show (4 : ℕ) = 2 * 2 by rfl, mul_nsmul]
          _ = (2 : ℤ) • (2 • diff g i) := (natCast_zsmul (2 • diff g i) 2).symm
          _ = 0 := h1
  · -- **Branch 2 (`age2Ok6 q1 q2 = true`)**: `Super-Age2` gives `32 * |Age2| ≥ 11 * 2^(m - 1)`!
    -- Count subsets `S_in ⊆ U` hitting `Super-Age2` of `p0`, `p1`, or `p2`, then cross with `((univ.erase i) \ U).powerset`!
    let GoodIn := U.powerset.filter fun S =>
      (Disjoint S p0.2 ∧ ¬ p0.1 ⊆ S) ∨ (Disjoint S p1.2 ∧ ¬ p1.1 ⊆ S) ∨ (Disjoint S p2.2 ∧ ¬ p2.1 ⊆ S)
    have hAge2_ge_prod : GoodIn.card * 2 ^ (m - 1 - U.card) ≤ (Age2Subsets g i).card := by
      let Ext := ((Finset.univ.erase i) \ U).powerset
      have hExt_card : Ext.card = 2 ^ (m - 1 - U.card) := by
        rw [Finset.card_powerset, Finset.card_sdiff_of_subset hU_sub_er,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      rw [← hExt_card, ← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun x => x.1 ∪ x.2) ?_ ?_
      · intro ⟨Sin, Sext⟩ hx
        have hSin := (Finset.mem_product.mp hx).1
        have hSext := (Finset.mem_product.mp hx).2
        have hSinU : Sin ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp hSin).1
        have hSext_sub : Sext ⊆ Finset.univ.erase i \ U := Finset.mem_powerset.mp hSext
        have hSext_disjU : Disjoint Sext U := Finset.disjoint_left.mpr fun z hz => (Finset.mem_sdiff.mp (hSext_sub hz)).2
        have hUnion_half : Sin ∪ Sext ∈ HalfSubsets i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hi => ?_⟩
          rcases Finset.mem_union.mp hi with hi1 | hi2
          · exact (Finset.mem_erase.mp (hU_sub_er (hSinU hi1))).1 rfl
          · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hSext_sub hi2)).1).1 rfl
        have hlift : ∀ {p : Finset (Fin m) × Finset (Fin m)},
            p ∈ CD1Pairs22 g i → p.1 ⊆ U → p.2 ⊆ U →
            Disjoint Sin p.2 → ¬ p.1 ⊆ Sin → Sin ∪ Sext ∈ Age2Subsets g i := by
          intro p hp hp1U hp2U hdS hnotA
          refine super_age2_mem g hg i (hcd_of22 hp) hUnion_half ?_ ?_
          · exact Finset.disjoint_union_left.mpr ⟨hdS, Finset.disjoint_of_subset_right hp2U hSext_disjU⟩
          · intro hsub; apply hnotA
            intro z hz
            rcases Finset.mem_union.mp (hsub hz) with hz1 | hz2
            · exact hz1
            · exact False.elim (Finset.disjoint_left.mp hSext_disjU hz2 (hp1U hz))
        rcases (Finset.mem_filter.mp hSin).2 with ⟨hd, hn⟩ | ⟨hd, hn⟩ | ⟨hd, hn⟩
        · exact hlift hp0 hp0_sub1 hp0_sub2 hd hn
        · exact hlift hp1 hp1_sub1 hp1_sub2 hd hn
        · exact hlift hp2 hp2_sub1 hp2_sub2 hd hn
      · intro ⟨S1, E1⟩ h1 ⟨S2, E2⟩ h2 heq
        dsimp only at heq
        have hS1U : S1 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).1
        have hS2U : S2 ⊆ U := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).1
        have hE1 : Disjoint E1 U := Finset.disjoint_left.mpr fun z hz =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_product.mp h1).2 hz)).2
        have hE2 : Disjoint E2 U := Finset.disjoint_left.mpr fun z hz =>
          (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_product.mp h2).2 hz)).2
        have hS_eq : S1 = S2 := by
          have h1' : (S1 ∪ E1) ∩ U = S1 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS1U,
              Finset.disjoint_iff_inter_eq_empty.mp hE1, Finset.union_empty]
          have h2' : (S2 ∪ E2) ∩ U = S2 := by
            rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hS2U,
              Finset.disjoint_iff_inter_eq_empty.mp hE2, Finset.union_empty]
          rw [← h1', ← h2', heq]
        have hE_eq : E1 = E2 := by
          have h1' : (S1 ∪ E1) \ U = E1 := by
            rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hS1U,
              Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hE1]
          have h2' : (S2 ∪ E2) \ U = E2 := by
            rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hS2U,
              Finset.empty_union, Finset.sdiff_eq_self_of_disjoint hE2]
          rw [← h1', ← h2', heq]
        exact Prod.ext hS_eq hE_eq
    -- Relate `GoodIn.card` to `age2Ok6 q1 q2`!
    have hGoodIn_ratio : 11 * 2 ^ U.card ≤ 32 * GoodIn.card := by
      -- Map `S ∈ U.powerset` bijectively to `encMask S ∈ (List.range 64).filter (fun m => (m &&& uMask6 q1 q2) == m)`!
      let subs := (List.range 64).filter fun S => (S &&& uMask6 q1 q2) == S
      let good := subs.filter fun S =>
        hitSuperAge2_6 S p0_6' || hitSuperAge2_6 S q1 || hitSuperAge2_6 S q2
      have hratio_list : 11 * subs.length ≤ 32 * good.length := by
        simpa [age2Ok6, subs, good] using hage2
      have hsub_iff : ∀ S : Finset (Fin 6), S ⊆ U.image φ → mask6 S ∈ subs := by
        intro S hS
        rw [List.mem_filter, List.mem_range, huMask_eq]
        exact ⟨mask6_lt S, mask6_sub_and S (U.image φ) hS⟩
      have henc_injU : Set.InjOn encMask U.powerset := by
        intro S1 hS1 S2 hS2 heq
        have hImg_eq := mask6_injective heq
        ext y; constructor <;> intro hy
        · have hy1 : φ y ∈ S2.image φ := hImg_eq ▸ Finset.mem_image_of_mem φ hy
          rcases Finset.mem_image.mp hy1 with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (Finset.mem_powerset.mp hS2 hz) (Finset.mem_powerset.mp hS1 hy) hzy]
        · have hy2 : φ y ∈ S1.image φ := hImg_eq.symm ▸ Finset.mem_image_of_mem φ hy
          rcases Finset.mem_image.mp hy2 with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (Finset.mem_powerset.mp hS1 hz) (Finset.mem_powerset.mp hS2 hy) hzy]
      have hsubs_card : subs.length = 2 ^ U.card := by
        have hnd : subs.Nodup := List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_powerset U]
        have heq_set : subs.toFinset = U.powerset.image encMask := by
          ext m
          simp only [List.mem_toFinset, Finset.mem_image]
          constructor
          · intro hm
            have ⟨hlt, hand⟩ := List.mem_filter.mp hm
            rw [List.mem_range] at hlt
            rw [huMask_eq] at hand
            obtain ⟨A, hAsub, hAeq⟩ := mask6_surj (U.image φ) m hlt hand
            let S := U.filter fun y => φ y ∈ A
            have hSU : S ⊆ U := Finset.filter_subset _ _
            have hSimg : S.image φ = A := by
              ext x; simp only [S, Finset.mem_image, Finset.mem_filter]
              constructor
              · rintro ⟨y, ⟨_, hyA⟩, rfl⟩; exact hyA
              · intro hxA
                obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp (hAsub hxA)
                exact ⟨y, ⟨hyU, hxA⟩, rfl⟩
            exact ⟨S, Finset.mem_powerset.mpr hSU, by dsimp [encMask]; rw [hSimg, hAeq]⟩
          · rintro ⟨S, hS, rfl⟩
            exact hsub_iff (S.image φ) (Finset.image_subset_image (Finset.mem_powerset.mp hS))
        rw [heq_set, Finset.card_image_of_injOn henc_injU]
      -- Show `good.toFinset ⊆ GoodIn.image encMask`!
      have hhit_iff : ∀ {p : Finset (Fin m) × Finset (Fin m)} (P : P22_6'),
          p.1 ⊆ U → p.2 ⊆ U → mask2_6 P.1 = encMask p.1 → mask2_6 P.2 = encMask p.2 →
          ∀ S ∈ U.powerset, hitSuperAge2_6 (encMask S) P = true ↔ (Disjoint S p.2 ∧ ¬ p.1 ⊆ S) := by
        intro p P hp1U hp2U hPm1 hPm2 S hSU
        have hSsub : S ⊆ U := Finset.mem_powerset.mp hSU
        dsimp only [hitSuperAge2_6]
        rw [hPm1, hPm2]
        dsimp only [encMask]
        rw [mask6_hitSuperAge2 (S.image φ) (p.1.image φ) (p.2.image φ)]
        constructor
        · rintro ⟨hd, hns⟩
          refine ⟨Finset.disjoint_left.mpr fun z hzS hz2 =>
            Finset.disjoint_left.mp hd (Finset.mem_image_of_mem φ hzS) (Finset.mem_image_of_mem φ hz2),
            fun hsub => hns (Finset.image_subset_image hsub)⟩
        · rintro ⟨hd, hns⟩
          refine ⟨Finset.disjoint_left.mpr fun x hx1 hx2 => ?_, fun hsub => hns ?_⟩
          · rcases Finset.mem_image.mp hx1 with ⟨y1, hy1, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨y2, hy2, heq⟩
            exact Finset.disjoint_left.mp hd hy1 ((hφ_inj (hp2U hy2) (hSsub hy1) heq) ▸ hy2)
          · intro y hy1
            have hx : φ y ∈ S.image φ := hsub (Finset.mem_image_of_mem φ hy1)
            rcases Finset.mem_image.mp hx with ⟨z, hzS, hzy⟩
            rwa [← hφ_inj (hSsub hzS) (hp1U hy1) hzy]
      have hgood_le : good.length ≤ GoodIn.card := by
        have hnd : good.Nodup := (List.nodup_range.filter _).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        have hsub_img : good.toFinset ⊆ GoodIn.image encMask := by
          intro m hm
          rw [List.mem_toFinset] at hm
          have ⟨hmsubs, hhit⟩ := List.mem_filter.mp hm
          have ⟨hlt, hand⟩ := List.mem_filter.mp hmsubs
          rw [List.mem_range] at hlt; rw [huMask_eq] at hand
          obtain ⟨A, hAsub, hAeq⟩ := mask6_surj (U.image φ) m hlt hand
          let S := U.filter fun y => φ y ∈ A
          have hSU : S ∈ U.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          have hSimg : S.image φ = A := by
            ext x; simp only [S, Finset.mem_image, Finset.mem_filter]
            exact ⟨fun ⟨_, ⟨_, h⟩, heq⟩ => heq ▸ h,
              fun hxA => by obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp (hAsub hxA); exact ⟨y, ⟨hyU, hxA⟩, rfl⟩⟩
          have hm_eq : encMask S = m := by dsimp [encMask]; rw [hSimg, hAeq]
          rw [← hm_eq] at hhit
          simp only [Bool.or_eq_true] at hhit
          refine Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSU, ?_⟩, hm_eq⟩
          rcases hhit with (h0 | h1) | h2
          · exact Or.inl ((hhit_iff p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 S hSU).mp h0)
          · exact Or.inr (Or.inl ((hhit_iff q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m S hSU).mp h1))
          · exact Or.inr (Or.inr ((hhit_iff q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m S hSU).mp h2))
        calc good.toFinset.card ≤ (GoodIn.image encMask).card := Finset.card_le_card hsub_img
          _ ≤ GoodIn.card := Finset.card_image_le
      rw [hsubs_card] at hratio_list
      omega
    have hU_le_m1 : U.card ≤ m - 1 := by
      calc U.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hU_sub_er
        _ = m - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hpow_split : 2 ^ (m - 1) = 2 ^ U.card * 2 ^ (m - 1 - U.card) := by
      rw [← pow_add, Nat.add_sub_cancel' hU_le_m1]
    have hAge2_1132 : 11 * 2 ^ (m - 1) ≤ 32 * (Age2Subsets g i).card := by
      calc 11 * 2 ^ (m - 1) = (11 * 2 ^ U.card) * 2 ^ (m - 1 - U.card) := by rw [hpow_split]; ring
        _ ≤ (32 * GoodIn.card) * 2 ^ (m - 1 - U.card) := Nat.mul_le_mul_right _ hGoodIn_ratio
        _ = 32 * (GoodIn.card * 2 ^ (m - 1 - U.card)) := by ring
        _ ≤ 32 * (Age2Subsets g i).card := Nat.mul_le_mul_left 32 hAge2_ge_prod
    exact case_age2_ge_eleven_thirtyseconds_four_thirds g hg i hm h2a
      (fun p hp => hge4 p (Finset.mem_union_left _ hp)) (by omega) hAge2_1132
  · -- **Branch 3 (`disjointA_clique4 q1 q2 = true`)**: `p0.1, p1.1, p2.1` pairwise disjoint ⇒ `|CD1Pairs33| ≤ 4`!
    simp only [disjointA_clique4, Bool.and_eq_true, beq_iff_eq] at hdisjA
    obtain ⟨⟨⟨hA01, hA02⟩, hA12⟩, hno5⟩ := hdisjA
    have hdisj_A : ∀ {A B : Finset (Fin m)}, A ⊆ U → B ⊆ U → encMask A &&& encMask B = 0 → Disjoint A B := by
      intro A B hAU hBU h0
      by_contra hnd
      have hne := (hbitand_nz A B hAU hBU).mpr hnd
      simp [h0] at hne
    have hA01_d : Disjoint p0.1 p1.1 := hdisj_A hp0_sub1 hp1_sub1 (by rw [← hp0_mask1, ← hP1a_m]; exact hA01)
    have hA02_d : Disjoint p0.1 p2.1 := hdisj_A hp0_sub1 hp2_sub1 (by rw [← hp0_mask1, ← hP2a_m]; exact hA02)
    have hA12_d : Disjoint p1.1 p2.1 := hdisj_A hp1_sub1 hp2_sub1 (by rw [← hP1a_m, ← hP2a_m]; exact hA12)
    -- Every `q ∈ CD1Pairs33 g i` has `q.2 ⊆ U` (since `q.2` has size 3 and hits 3 pairwise disjoint sets `p0.1, p1.1, p2.1 ⊆ U`)!
    have hB_sub_U : ∀ q ∈ CD1Pairs33 g i, q.2 ⊆ U := by
      intro q hq
      have hqcd := (Finset.mem_filter.mp hq).1
      have ⟨hq1c, hq2c⟩ := (Finset.mem_filter.mp hq).2
      have hq_hit : ∀ {p}, p ∈ CD1Pairs22 g i → ¬ Disjoint p.1 q.2 := by
        intro p hp
        have hne : p ≠ q := fun h => by subst h; have := hcard_of22 hp; omega
        exact shiftPairs_cross_nonempty g hg (2 • diff g i) (hdisj_of22 hp)
          (Finset.mem_filter.mp hqcd).2.1 (heq_of22 hp)
          (Finset.mem_filter.mp hqcd).2.2.2.2.2 (by have := hcard_of22 hp; omega) hne
      obtain ⟨x0, hx0p, hx0q⟩ := Finset.not_disjoint_iff.mp (hq_hit hp0)
      obtain ⟨x1, hx1p, hx1q⟩ := Finset.not_disjoint_iff.mp (hq_hit hp1)
      obtain ⟨x2, hx2p, hx2q⟩ := Finset.not_disjoint_iff.mp (hq_hit hp2)
      have h01' : x0 ≠ x1 := fun h => Finset.disjoint_left.mp hA01_d hx0p (h ▸ hx1p)
      have h02' : x0 ≠ x2 := fun h => Finset.disjoint_left.mp hA02_d hx0p (h ▸ hx2p)
      have h12' : x1 ≠ x2 := fun h => Finset.disjoint_left.mp hA12_d hx1p (h ▸ hx2p)
      have h3_sub : ({x0, x1, x2} : Finset (Fin m)) ⊆ q.2 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3_card : ({x0, x1, x2} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h01', h02']), Finset.card_pair h12']
      have hq2_eq : q.2 = {x0, x1, x2} := (Finset.eq_of_subset_of_card_le h3_sub (by omega)).symm
      rw [hq2_eq]
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp0_sub1 hx0p
      · exact hp1_sub1 hx1p
      · exact hp2_sub1 hx2p
    -- Map `q ∈ CD1Pairs33 g i` injectively to `(encMask (q.1 ∩ U), encMask q.2) ∈ cores6 q1 q2 true`!
    let coreOf : Finset (Fin m) × Finset (Fin m) → Nat × Nat := fun q =>
      (encMask (q.1 ∩ U), encMask q.2)
    have hcore_inj : Set.InjOn coreOf (CD1Pairs33 g i) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hB_m : encMask q₁.2 = encMask q₂.2 := congrArg Prod.snd heq
      have hB_img := mask6_injective hB_m
      have hB_eq : q₁.2 = q₂.2 := by
        ext y; constructor <;> intro hy
        · rcases Finset.mem_image.mp (hB_img ▸ Finset.mem_image_of_mem φ hy) with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (hB_sub_U q₂ hq₂ hz) (hB_sub_U q₁ hq₁ hy) hzy]
        · rcases Finset.mem_image.mp (hB_img.symm ▸ Finset.mem_image_of_mem φ hy) with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (hB_sub_U q₁ hq₁ hz) (hB_sub_U q₂ hq₂ hy) hzy]
      have heq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁).1).2.2.2.2.2
      have heq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂).1).2.2.2.2.2
      have hA_eq : q₁.1 = q₂.1 :=
        ssum_injective g hg (add_left_cancel (heq1.trans (hB_eq ▸ heq2.symm)))
      exact Prod.ext hA_eq hB_eq
    have hpop_eq : ∀ S : Finset (Fin m), S ⊆ U → pop6 (encMask S) = S.card := by
      intro S hSU
      dsimp only [encMask]
      rw [pop6_mask6 (S.image φ), Finset.card_image_of_injOn (hφ_inj.mono hSU)]
    have hmem_cores : ∀ q ∈ CD1Pairs33 g i, coreOf q ∈ cores6 q1 q2 true := by
      intro q hq
      have hqcd := (Finset.mem_filter.mp hq).1
      have ⟨hq1c, hq2c⟩ := (Finset.mem_filter.mp hq).2
      have hq2U := hB_sub_U q hq
      have hq1U : q.1 ∩ U ⊆ U := Finset.inter_subset_right
      have hdisj_in : Disjoint (q.1 ∩ U) q.2 :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left (Finset.mem_filter.mp hqcd).2.1
      have hA_lt : encMask (q.1 ∩ U) < 64 := mask6_lt _
      have hA_sub : (encMask (q.1 ∩ U) &&& encMask U == encMask (q.1 ∩ U)) = true :=
        mask6_sub_and ((q.1 ∩ U).image φ) (U.image φ) (Finset.image_subset_image hq1U)
      have hB_lt : encMask q.2 < 64 := mask6_lt _
      have hB_sub : (encMask q.2 &&& encMask U == encMask q.2) = true :=
        mask6_sub_and (q.2.image φ) (U.image φ) (Finset.image_subset_image hq2U)
      have hAB0 : (encMask (q.1 ∩ U) &&& encMask q.2 == 0) = true := by
        by_contra hne
        have hnz : ((encMask (q.1 ∩ U) &&& encMask q.2) != 0) = true := by simpa using hne
        exact ((hbitand_nz _ _ hq1U hq2U).mp hnz) hdisj_in
      have hhitB : ∀ {p}, p ∈ CD1Pairs22 g i → p.2 ⊆ U →
          ((encMask (q.1 ∩ U) &&& encMask p.2) != 0) = true := by
        intro p hp hp2U
        have hne : q ≠ p := fun h => by subst h; have := hcard_of22 hp; omega
        have hnd := shiftPairs_cross_nonempty g hg (2 • diff g i)
          (Finset.mem_filter.mp hqcd).2.1 (hdisj_of22 hp)
          (Finset.mem_filter.mp hqcd).2.2.2.2.2 (heq_of22 hp)
          (by have := hcard_of22 hp; omega) hne
        refine (hbitand_nz _ _ hq1U hp2U).mpr ?_
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hp2U hx2⟩, hx2⟩
      have hhitA : ∀ {p}, p ∈ CD1Pairs22 g i → p.1 ⊆ U →
          ((encMask q.2 &&& encMask p.1) != 0) = true := by
        intro p hp hp1U
        have hne : p ≠ q := fun h => by subst h; have := hcard_of22 hp; omega
        have hnd := shiftPairs_cross_nonempty g hg (2 • diff g i)
          (hdisj_of22 hp) (Finset.mem_filter.mp hqcd).2.1
          (heq_of22 hp) (Finset.mem_filter.mp hqcd).2.2.2.2.2
          (by have := hcard_of22 hp; omega) hne
        refine (hbitand_nz _ _ hq2U hp1U).mpr (by rw [disjoint_comm]; exact hnd)
      simp only [cores6, coreOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte, Prod.mk.injEq, exists_eq_right_right]
      exact ⟨⟨hA_lt, ⟨⟨⟨⟨by rw [huMask_eq]; exact hA_sub,
          by rw [hpop_eq _ hq1U]; exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)⟩,
          by rw [hp0_mask2]; exact hhitB hp0 hp0_sub2⟩,
          by rw [hP1b_m]; exact hhitB hp1 hp1_sub2⟩,
          by rw [hP2b_m]; exact hhitB hp2 hp2_sub2⟩⟩,
        ⟨⟨hB_lt, ⟨⟨⟨⟨by rw [huMask_eq]; exact hB_sub,
          by rw [hpop_eq _ hq2U]; simp [hq2c]⟩,
          by rw [hp0_mask1]; exact hhitA hp0 hp0_sub1⟩,
          by rw [hP1a_m]; exact hhitA hp1 hp1_sub1⟩,
          by rw [hP2a_m]; exact hhitA hp2 hp2_sub1⟩⟩, hAB0⟩⟩
    -- Pairwise `ciCore6` on `(CD1Pairs33 g i).image coreOf`!
    have hpw_cores : ∀ c₁ ∈ (CD1Pairs33 g i).image coreOf, ∀ c₂ ∈ (CD1Pairs33 g i).image coreOf,
        c₁ ≠ c₂ → ciCore6 c₁ c₂ = true := by
      intro c₁ hc₁ c₂ hc₂ hne
      rcases Finset.mem_image.mp hc₁ with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨q₂, hq₂, rfl⟩
      have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
      have hcd1 := (Finset.mem_filter.mp hq₁).1
      have hcd2 := (Finset.mem_filter.mp hq₂).1
      have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁).2
      have ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hq₂).2
      have hnd12 := shiftPairs_cross_nonempty g hg (2 • diff g i)
        (Finset.mem_filter.mp hcd1).2.1 (Finset.mem_filter.mp hcd2).2.1
        (Finset.mem_filter.mp hcd1).2.2.2.2.2 (Finset.mem_filter.mp hcd2).2.2.2.2.2
        (by omega) hqne
      have hnd21 := shiftPairs_cross_nonempty g hg (2 • diff g i)
        (Finset.mem_filter.mp hcd2).2.1 (Finset.mem_filter.mp hcd1).2.1
        (Finset.mem_filter.mp hcd2).2.2.2.2.2 (Finset.mem_filter.mp hcd1).2.2.2.2.2
        (by omega) (Ne.symm hqne)
      simp only [ciCore6, coreOf, Bool.and_eq_true]
      constructor
      · refine (hbitand_nz (q₁.1 ∩ U) q₂.2 Finset.inter_subset_right (hB_sub_U q₂ hq₂)).mpr ?_
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd12
        exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hB_sub_U q₂ hq₂ hx2⟩, hx2⟩
      · refine (hbitand_nz (q₂.1 ∩ U) q₁.2 Finset.inter_subset_right (hB_sub_U q₁ hq₁)).mpr ?_
        obtain ⟨x, hx2, hx1⟩ := Finset.not_disjoint_iff.mp hnd21
        exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx2, hB_sub_U q₁ hq₁ hx1⟩, hx1⟩
    have hcard33 : (CD1Pairs33 g i).card ≤ 4 := by
      rw [← Finset.card_image_of_injOn hcore_inj]
      exact card_le_four_of_noClique5 (cores6 q1 q2 true) hno5 _
        (fun c hc => by rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩; exact hmem_cores q hq)
        hpw_cores
    have h683 := case_cd1Pairs33_le_four_four_thirds g hg i hm h2a hge4 (by omega) hcard33
    omega
  · -- **Branch 4 (`orbit0_bound4 q1 q2 = true`)**: surviving `(3, 3)` cores give `|CD1Pairs33| ≤ 4`!
    simp only [orbit0_bound4, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, decide_eq_true_eq] at horbit0
    obtain ⟨⟨hall_sz, hc5_le2⟩, hc22_disj⟩ := horbit0
    let coreOf : Finset (Fin m) × Finset (Fin m) → Nat × Nat := fun q =>
      (encMask (q.1 ∩ U), encMask (q.2 ∩ U))
    have hpop_eq : ∀ S : Finset (Fin m), S ⊆ U → pop6 (encMask S) = S.card := by
      intro S hSU
      dsimp only [encMask]
      rw [pop6_mask6 (S.image φ), Finset.card_image_of_injOn (hφ_inj.mono hSU)]
    -- Every `q ∈ CD1Pairs33 g i` maps into `surv` (not killed by `coreKilled6`)!
    have hmem_surv : ∀ q ∈ CD1Pairs33 g i,
        coreOf q ∈ (cores6 q1 q2 false).filter fun c => !(coreKilled6 q1 q2 c.1 c.2) := by
      intro q hq
      have hqcd := (Finset.mem_filter.mp hq).1
      have ⟨hq1c, hq2c⟩ := (Finset.mem_filter.mp hq).2
      have hq1U : q.1 ∩ U ⊆ U := Finset.inter_subset_right
      have hq2U : q.2 ∩ U ⊆ U := Finset.inter_subset_right
      have hdisj_in : Disjoint (q.1 ∩ U) (q.2 ∩ U) :=
        Finset.disjoint_of_subset_left Finset.inter_subset_left
          (Finset.disjoint_of_subset_right Finset.inter_subset_left (Finset.mem_filter.mp hqcd).2.1)
      have hA_lt : encMask (q.1 ∩ U) < 64 := mask6_lt _
      have hA_sub : (encMask (q.1 ∩ U) &&& encMask U == encMask (q.1 ∩ U)) = true :=
        mask6_sub_and ((q.1 ∩ U).image φ) (U.image φ) (Finset.image_subset_image hq1U)
      have hB_lt : encMask (q.2 ∩ U) < 64 := mask6_lt _
      have hB_sub : (encMask (q.2 ∩ U) &&& encMask U == encMask (q.2 ∩ U)) = true :=
        mask6_sub_and ((q.2 ∩ U).image φ) (U.image φ) (Finset.image_subset_image hq2U)
      have hAB0 : (encMask (q.1 ∩ U) &&& encMask (q.2 ∩ U) == 0) = true := by
        by_contra hne
        have hnz : ((encMask (q.1 ∩ U) &&& encMask (q.2 ∩ U)) != 0) = true := by simpa using hne
        exact ((hbitand_nz _ _ hq1U hq2U).mp hnz) hdisj_in
      have hhitB : ∀ {p}, p ∈ CD1Pairs22 g i → p.2 ⊆ U →
          ((encMask (q.1 ∩ U) &&& encMask p.2) != 0) = true := by
        intro p hp hp2U
        have hne : q ≠ p := fun h => by subst h; have := hcard_of22 hp; omega
        have hnd := shiftPairs_cross_nonempty g hg (2 • diff g i)
          (Finset.mem_filter.mp hqcd).2.1 (hdisj_of22 hp)
          (Finset.mem_filter.mp hqcd).2.2.2.2.2 (heq_of22 hp)
          (by have := hcard_of22 hp; omega) hne
        refine (hbitand_nz _ _ hq1U hp2U).mpr ?_
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx1, hp2U hx2⟩, hx2⟩
      have hhitA : ∀ {p}, p ∈ CD1Pairs22 g i → p.1 ⊆ U →
          ((encMask (q.2 ∩ U) &&& encMask p.1) != 0) = true := by
        intro p hp hp1U
        have hne : p ≠ q := fun h => by subst h; have := hcard_of22 hp; omega
        have hnd := shiftPairs_cross_nonempty g hg (2 • diff g i)
          (hdisj_of22 hp) (Finset.mem_filter.mp hqcd).2.1
          (heq_of22 hp) (Finset.mem_filter.mp hqcd).2.2.2.2.2
          (by have := hcard_of22 hp; omega) hne
        refine (hbitand_nz _ _ hq2U hp1U).mpr ?_
        obtain ⟨x, hx1, hx2⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.not_disjoint_iff.mpr ⟨x, Finset.mem_inter.mpr ⟨hx2, hp1U hx1⟩, hx1⟩
      have hmem_c : coreOf q ∈ cores6 q1 q2 false := by
        simp only [cores6, coreOf, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
          Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq,
          exists_eq_right_right]
        exact ⟨⟨hA_lt, ⟨⟨⟨⟨by rw [huMask_eq]; exact hA_sub,
            by rw [hpop_eq _ hq1U]; exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)⟩,
            by rw [hp0_mask2]; exact hhitB hp0 hp0_sub2⟩,
            by rw [hP1b_m]; exact hhitB hp1 hp1_sub2⟩,
            by rw [hP2b_m]; exact hhitB hp2 hp2_sub2⟩⟩,
          ⟨⟨hB_lt, ⟨⟨⟨⟨by rw [huMask_eq]; exact hB_sub,
            by rw [hpop_eq _ hq2U]; exact le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)⟩,
            by rw [hp0_mask1]; exact hhitA hp0 hp0_sub1⟩,
            by rw [hP1a_m]; exact hhitA hp1 hp1_sub1⟩,
            by rw [hP2a_m]; exact hhitA hp2 hp2_sub1⟩⟩, hAB0⟩⟩
      -- Show `coreKilled6 q1 q2 (coreOf q).1 (coreOf q).2 = false` using `no_valid_relation`!
      have hnot_kill : coreKilled6 q1 q2 (coreOf q).1 (coreOf q).2 = false := by
        by_contra hkt
        rw [Bool.not_eq_false] at hkt
        simp only [coreKilled6, List.any_eq_true, isCoreViol6, Bool.and_eq_true,
          List.all_eq_true, decide_eq_true_eq] at hkt
        obtain ⟨⟨cq, c0, c1, c2⟩, hmem_s, hge_m1, ⟨x_nz, _, hx_nz⟩⟩ := hkt
        have hs_spec : (cq = -1 ∨ cq = 1) ∧ cq + c0 + c1 + c2 = 0 := by
          simp only [coreSigns4, List.mem_flatMap, List.mem_filterMap, List.mem_cons,
            List.not_mem_nil, or_false] at hmem_s
          rcases hmem_s with ⟨cq', hcq', c0', _, c1', _, hopt⟩
          split_ifs at hopt with hcond
          · injection hopt with heq
            have h1 : cq' = cq := by cases heq; rfl
            have h2 : c0' = c0 := by cases heq; rfl
            have h3 : c1' = c1 := by cases heq; rfl
            have h4 : -(cq' + c0' + c1') = c2 := by cases heq; rfl
            subst h1 h2 h3; exact ⟨hcq', by omega⟩
        let d : Fin m → ℤ := fun y =>
          cq * ((if y ∈ q.1 then 1 else 0) - (if y ∈ q.2 then 1 else 0)) +
          c0 * ((if y ∈ p0.1 then 1 else 0) - (if y ∈ p0.2 then 1 else 0)) +
          c1 * ((if y ∈ p1.1 then 1 else 0) - (if y ∈ p1.2 then 1 else 0)) +
          c2 * ((if y ∈ p2.1 then 1 else 0) - (if y ∈ p2.2 then 1 else 0))
        have hd_eq_cv : ∀ y ∈ U, d y = coreVec6 q1 q2 (coreOf q).1 (coreOf q).2 cq c0 c1 c2 (φ y) := by
          intro y hyU
          have hq1_bit : hasBit6 (encMask (q.1 ∩ U)) (φ y) = true ↔ y ∈ q.1 := by
            rw [hencMask_bit]
            constructor
            · intro h
              rcases Finset.mem_image.mp h with ⟨z, hz, hzy⟩
              exact (Finset.mem_inter.mp (hφ_inj (hq1U hz) hyU hzy ▸ hz)).1
            · intro h
              exact Finset.mem_image_of_mem φ (Finset.mem_inter.mpr ⟨h, hyU⟩)
          have hq2_bit : hasBit6 (encMask (q.2 ∩ U)) (φ y) = true ↔ y ∈ q.2 := by
            rw [hencMask_bit]
            constructor
            · intro h
              rcases Finset.mem_image.mp h with ⟨z, hz, hzy⟩
              exact (Finset.mem_inter.mp (hφ_inj (hq2U hz) hyU hzy ▸ hz)).1
            · intro h
              exact Finset.mem_image_of_mem φ (Finset.mem_inter.mpr ⟨h, hyU⟩)
          dsimp [d, coreVec6, coreOf]
          rw [hvec_eq p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 y hyU,
            hvec_eq q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m y hyU,
            hvec_eq q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m y hyU]
          by_cases h1 : y ∈ q.1 <;> by_cases h2 : y ∈ q.2
          · simp [hq1_bit.mpr h1, hq2_bit.mpr h2, h1, h2]
          · simp [hq1_bit.mpr h1, Bool.eq_false_iff.mpr (mt hq2_bit.mp h2), h1, h2]
          · simp [Bool.eq_false_iff.mpr (mt hq1_bit.mp h1), hq2_bit.mpr h2, h1, h2]
          · simp [Bool.eq_false_iff.mpr (mt hq1_bit.mp h1), Bool.eq_false_iff.mpr (mt hq2_bit.mp h2), h1, h2]
        have hd_ge : ∀ y : Fin m, (-1 : ℤ) ≤ d y := by
          intro y
          by_cases hyU : y ∈ U
          · rw [hd_eq_cv y hyU]; exact hge_m1 (φ y) (List.mem_finRange _)
          · have hnot : ∀ {p : Finset (Fin m) × Finset (Fin m)},
                p.1 ⊆ U → p.2 ⊆ U → y ∉ p.1 ∧ y ∉ p.2 := fun h1 h2 => ⟨fun h => hyU (h1 h), fun h => hyU (h2 h)⟩
            have n0 := hnot hp0_sub1 hp0_sub2; have n1 := hnot hp1_sub1 hp1_sub2
            have n2 := hnot hp2_sub1 hp2_sub2
            dsimp [d]
            simp only [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, ↓reduceIte, sub_self, mul_zero, add_zero]
            rcases hs_spec.1 with hq_m | hq_p
            · rw [hq_m]; split_ifs <;> omega
            · rw [hq_p]; split_ifs <;> omega
        have hd_sum : ∑ y : Fin m, d y ≤ 1 := by
          have hsum : ∑ y : Fin m, d y =
              cq * ((q.1.card : ℤ) - (q.2.card : ℤ)) +
              c0 * ((p0.1.card : ℤ) - (p0.2.card : ℤ)) +
              c1 * ((p1.1.card : ℤ) - (p1.2.card : ℤ)) +
              c2 * ((p2.1.card : ℤ) - (p2.2.card : ℤ)) := by
            simp [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum, hq1c, hq2c, (hcard_of22 hp0).1, (hcard_of22 hp0).2,
            (hcard_of22 hp1).1, (hcard_of22 hp1).2, (hcard_of22 hp2).1, (hcard_of22 hp2).2]
          omega
        have hd_rel : ∑ y : Fin m, d y • diff g y = 0 := by
          have hterm : ∀ {p : Finset (Fin m) × Finset (Fin m)} (s : ℤ),
              2 • diff g i + ssum g p.1 = ssum g p.2 →
              ∑ y : Fin m, (s * ((if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0))) • diff g y =
              -(s • (2 • diff g i)) := by
            intro p s heq
            have h1 : ∑ y : Fin m, (s * ((if y ∈ p.1 then (1 : ℤ) else 0) - (if y ∈ p.2 then 1 else 0))) • diff g y =
                s • (ssum g p.1 - ssum g p.2) := by
              simp only [mul_zsmul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib,
                ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_mem, Finset.univ_inter]; rfl
            rw [h1, ← heq]
            have h2 : ssum g p.1 - (2 • diff g i + ssum g p.1) = -(2 • diff g i) := by abel
            rw [h2, smul_neg]
          simp only [d, add_smul, Finset.sum_add_distrib,
            hterm cq (Finset.mem_filter.mp hqcd).2.2.2.2.2,
            hterm c0 (heq_of22 hp0), hterm c1 (heq_of22 hp1), hterm c2 (heq_of22 hp2)]
          rw [← neg_add, ← neg_add, ← neg_add, ← add_zsmul, ← add_zsmul, ← add_zsmul,
            hs_spec.2, zero_zsmul, neg_zero]
        have hx_inU : x_nz ∈ U.image φ := by
          by_contra hnot
          have hq1_f : hasBit6 (encMask (q.1 ∩ U)) x_nz = false := Bool.eq_false_iff.mpr fun h => by
            rw [hencMask_bit] at h; exact hnot (Finset.image_subset_image hq1U h)
          have hq2_f : hasBit6 (encMask (q.2 ∩ U)) x_nz = false := Bool.eq_false_iff.mpr fun h => by
            rw [hencMask_bit] at h; exact hnot (Finset.image_subset_image hq2U h)
          have h0 : coreVec6 q1 q2 (coreOf q).1 (coreOf q).2 cq c0 c1 c2 x_nz = 0 := by
            simp [coreVec6, coreOf, hq1_f, hq2_f,
              hvec_zero p0_6' hp0_sub1 hp0_sub2 hp0_mask1 hp0_mask2 x_nz hnot,
              hvec_zero q1 hp1_sub1 hp1_sub2 hP1a_m hP1b_m x_nz hnot,
              hvec_zero q2 hp2_sub1 hp2_sub2 hP2a_m hP2b_m x_nz hnot]
          exact hx_nz h0
        obtain ⟨y_nz, hy_nzU, hy_nzφ⟩ := Finset.mem_image.mp hx_inU
        have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel y_nz
        rw [hd_eq_cv y_nz hy_nzU, hy_nzφ] at hd0
        exact hx_nz hd0
      exact List.mem_filter.mpr ⟨hmem_c, by simp [hnot_kill]⟩
    -- Partition `CD1Pairs33 g i` into `P5` (size-5 cores) and `P22` (`(2, 2)` cores)!
    let P5 := (CD1Pairs33 g i).filter fun q => (q.1 ∩ U).card + (q.2 ∩ U).card = 5
    let P22 := (CD1Pairs33 g i).filter fun q => (q.1 ∩ U).card = 2 ∧ (q.2 ∩ U).card = 2
    have hP_union : CD1Pairs33 g i = P5 ∪ P22 := by
      ext q
      simp only [P5, P22, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hq
        have hcase := hall_sz (coreOf q) (hmem_surv q hq)
        dsimp [coreOf] at hcase
        rw [hpop_eq _ Finset.inter_subset_right, hpop_eq _ Finset.inter_subset_right] at hcase
        rcases hcase with h5 | ⟨h2a', h2b'⟩
        · exact Or.inl ⟨hq, h5⟩
        · exact Or.inr ⟨hq, h2a', h2b'⟩
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    -- (a) `P5.card ≤ 2` (injective into `c5` list of length `≤ 2`!)
    have hP5_inj : Set.InjOn coreOf P5 := by
      intro q₁ hq₁ q₂ hq₂ heq
      have hq₁33 := (Finset.mem_filter.mp hq₁).1
      have hq₂33 := (Finset.mem_filter.mp hq₂).1
      have h5_1 := (Finset.mem_filter.mp hq₁).2
      have hA_in : q₁.1 ∩ U = q₂.1 ∩ U := by
        have hImg := mask6_injective (congrArg Prod.fst heq)
        ext y; constructor <;> intro hy
        · rcases Finset.mem_image.mp (hImg ▸ Finset.mem_image_of_mem φ hy) with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (Finset.inter_subset_right hz) (Finset.inter_subset_right hy) hzy]
        · rcases Finset.mem_image.mp (hImg.symm ▸ Finset.mem_image_of_mem φ hy) with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (Finset.inter_subset_right hz) (Finset.inter_subset_right hy) hzy]
      have hB_in : q₁.2 ∩ U = q₂.2 ∩ U := by
        have hImg := mask6_injective (congrArg Prod.snd heq)
        ext y; constructor <;> intro hy
        · rcases Finset.mem_image.mp (hImg ▸ Finset.mem_image_of_mem φ hy) with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (Finset.inter_subset_right hz) (Finset.inter_subset_right hy) hzy]
        · rcases Finset.mem_image.mp (hImg.symm ▸ Finset.mem_image_of_mem φ hy) with ⟨z, hz, hzy⟩
          rwa [← hφ_inj (Finset.inter_subset_right hz) (Finset.inter_subset_right hy) hzy]
      have ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hq₁33).2
      have ⟨h2a', h2b'⟩ := (Finset.mem_filter.mp hq₂33).2
      have heq1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₁33).1).2.2.2.2.2
      have heq2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq₂33).1).2.2.2.2.2
      have hleA1 : (q₁.1 ∩ U).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
      have hleB1 : (q₁.2 ∩ U).card ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by omega)
      by_cases hA3 : (q₁.1 ∩ U).card = 3
      · have hA1_eq : q₁.1 ∩ U = q₁.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hA2_eq : q₂.1 ∩ U = q₂.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [← hA_in]; omega)
        have hAeq : q₁.1 = q₂.1 := by rw [← hA1_eq, ← hA2_eq, hA_in]
        have hBeq : q₁.2 = q₂.2 := ssum_injective g hg (heq1.symm.trans (hAeq ▸ heq2))
        exact Prod.ext hAeq hBeq
      · have hB3 : (q₁.2 ∩ U).card = 3 := by omega
        have hB1_eq : q₁.2 ∩ U = q₁.2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hB2_eq : q₂.2 ∩ U = q₂.2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [← hB_in]; omega)
        have hBeq : q₁.2 = q₂.2 := by rw [← hB1_eq, ← hB2_eq, hB_in]
        have hAeq : q₁.1 = q₂.1 := ssum_injective g hg (add_left_cancel (heq1.trans (hBeq ▸ heq2.symm)))
        exact Prod.ext hAeq hBeq
    have hP5_le2 : P5.card ≤ 2 := by
      let c5List := ((cores6 q1 q2 false).filter fun c => !(coreKilled6 q1 q2 c.1 c.2)).filter
        fun c => pop6 c.1 + pop6 c.2 == 5
      have hsub : P5.image coreOf ⊆ c5List.toFinset := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨q, hq, rfl⟩
        rw [List.mem_toFinset]
        refine List.mem_filter.mpr ⟨hmem_surv q (Finset.mem_filter.mp hq).1, ?_⟩
        dsimp [coreOf]
        rw [hpop_eq _ Finset.inter_subset_right, hpop_eq _ Finset.inter_subset_right]
        exact beq_iff_eq.mpr (Finset.mem_filter.mp hq).2
      calc P5.card = (P5.image coreOf).card := (Finset.card_image_of_injOn hP5_inj).symm
        _ ≤ c5List.toFinset.card := Finset.card_le_card hsub
        _ ≤ c5List.length := List.toFinset_card_le _
        _ ≤ 2 := hc5_le2
    -- (b) `P22.card ≤ 2` (any 3 distinct pairs force `x_1 = y_3 = x_2 = y_1`, contradicting `Disjoint A_1 B_1`!)
    have hP22_le2 : P22.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ P22.card := by omega
      obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hge3
      obtain ⟨r1, hr1, hr23_card⟩ : ∃ r1 ∈ S3, (S3.erase r1).card = 2 := by
        obtain ⟨r1, hr1⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
        exact ⟨r1, hr1, by rw [Finset.card_erase_of_mem hr1, hS3_card]⟩
      obtain ⟨r2, hr2e, hr3_card⟩ : ∃ r2 ∈ S3.erase r1, ((S3.erase r1).erase r2).card = 1 := by
        obtain ⟨r2, hr2e⟩ := Finset.card_pos.mp (by omega : 0 < (S3.erase r1).card)
        exact ⟨r2, hr2e, by rw [Finset.card_erase_of_mem hr2e, hr23_card]⟩
      obtain ⟨r3, hr3e⟩ := Finset.card_pos.mp (by omega : 0 < ((S3.erase r1).erase r2).card)
      have hr21 : r2 ≠ r1 := (Finset.mem_erase.mp hr2e).1
      have hr32 : r3 ≠ r2 := (Finset.mem_erase.mp hr3e).1
      have hr31 : r3 ≠ r1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr3e).2).1
      have hr1P : r1 ∈ P22 := hS3_sub hr1
      have hr2P : r2 ∈ P22 := hS3_sub (Finset.mem_erase.mp hr2e).2
      have hr3P : r3 ∈ P22 := hS3_sub (Finset.mem_erase.mp (Finset.mem_erase.mp hr3e).2).2
      -- Extract unique external elements `x_k ∈ r_k.1 \ U` and `y_k ∈ r_k.2 \ U`!
      have hext : ∀ {r}, r ∈ P22 → ∃ x y : Fin m, r.1 \ U = {x} ∧ r.2 \ U = {y} ∧ x ≠ y := by
        intro r hr
        have ⟨hr33, ha2, hb2⟩ := Finset.mem_filter.mp hr
        have ⟨ha3, hb3⟩ := (Finset.mem_filter.mp hr33).2
        have hsp1 := Finset.card_sdiff_add_card_inter r.1 U
        have hsp2 := Finset.card_sdiff_add_card_inter r.2 U
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (r.1 \ U).card = 1)
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (by omega : (r.2 \ U).card = 1)
        have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hr33).1).2.1
        have hxy : x ≠ y := fun h => by
          have hx1 : x ∈ r.1 := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
          have hy2 : y ∈ r.2 := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
          exact Finset.disjoint_left.mp hd hx1 (h ▸ hy2)
        exact ⟨x, y, hx, hy, hxy⟩
      obtain ⟨x1, y1, hx1, hy1, hxy1⟩ := hext hr1P
      obtain ⟨x2, y2, hx2, hy2, _⟩ := hext hr2P
      obtain ⟨x3, y3, hx3, hy3, _⟩ := hext hr3P
      -- For any two distinct `r, s ∈ P22`, `r.1 ∩ U` and `s.2 ∩ U` are disjoint, so `r.1 ∩ s.2 ≠ ∅` forces `x_r = y_s`!
      have hforce : ∀ {r s : Finset (Fin m) × Finset (Fin m)} {xr ys : Fin m},
          r ∈ P22 → s ∈ P22 → r ≠ s → r.1 \ U = {xr} → s.2 \ U = {ys} → xr = ys := by
        intro r s xr ys hr hs hne hxr hys
        have hr_mem : coreOf r ∈ ((cores6 q1 q2 false).filter fun c => !(coreKilled6 q1 q2 c.1 c.2)).filter
            fun c => pop6 c.1 == 2 && pop6 c.2 == 2 := by
          refine List.mem_filter.mpr ⟨hmem_surv r (Finset.mem_filter.mp hr).1, ?_⟩
          dsimp [coreOf]
          rw [hpop_eq _ Finset.inter_subset_right, hpop_eq _ Finset.inter_subset_right]
          simp [(Finset.mem_filter.mp hr).2]
        have hs_mem : coreOf s ∈ ((cores6 q1 q2 false).filter fun c => !(coreKilled6 q1 q2 c.1 c.2)).filter
            fun c => pop6 c.1 == 2 && pop6 c.2 == 2 := by
          refine List.mem_filter.mpr ⟨hmem_surv s (Finset.mem_filter.mp hs).1, ?_⟩
          dsimp [coreOf]
          rw [hpop_eq _ Finset.inter_subset_right, hpop_eq _ Finset.inter_subset_right]
          simp [(Finset.mem_filter.mp hs).2]
        have hdisj0 := hc22_disj (coreOf r) hr_mem (coreOf s) hs_mem
        have hdisj_in : Disjoint (r.1 ∩ U) (s.2 ∩ U) := by
          by_contra hnd
          have hnz := (hbitand_nz _ _ Finset.inter_subset_right Finset.inter_subset_right).mpr hnd
          simp [coreOf, hdisj0] at hnz
        have hrcd := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
        have hscd := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).1
        have hnd := shiftPairs_cross_nonempty g hg (2 • diff g i)
          (Finset.mem_filter.mp hrcd).2.1 (Finset.mem_filter.mp hscd).2.1
          (Finset.mem_filter.mp hrcd).2.2.2.2.2 (Finset.mem_filter.mp hscd).2.2.2.2.2
          (by have := (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2
              have := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2; omega) hne
        obtain ⟨z, hzr, hzs⟩ := Finset.not_disjoint_iff.mp hnd
        have hz_notU : z ∉ U := fun hzU =>
          Finset.disjoint_left.mp hdisj_in (Finset.mem_inter.mpr ⟨hzr, hzU⟩) (Finset.mem_inter.mpr ⟨hzs, hzU⟩)
        have h1 : z = xr := Finset.mem_singleton.mp (hxr ▸ Finset.mem_sdiff.mpr ⟨hzr, hz_notU⟩)
        have h2 : z = ys := Finset.mem_singleton.mp (hys ▸ Finset.mem_sdiff.mpr ⟨hzs, hz_notU⟩)
        exact h1.symm.trans h2
      have h13 : x1 = y3 := hforce hr1P hr3P hr31.symm hx1 hy3
      have h23 : x2 = y3 := hforce hr2P hr3P hr32.symm hx2 hy3
      have h21 : x2 = y1 := hforce hr2P hr1P hr21 hx2 hy1
      exact hxy1 (h13.trans (h23.symm.trans h21))
    have hcard33 : (CD1Pairs33 g i).card ≤ 4 := by
      rw [hP_union]
      exact le_trans (Finset.card_union_le P5 P22) (by omega)
    have h683 := case_cd1Pairs33_le_four_four_thirds g hg i hm h2a hge4 (by omega) hcard33
    omega

/-! ### Section 6: Single-Direction Dispatcher, Multi-Direction Assembly, and Headline `(4/3) · 2^(n-1)` Theorems -/

/-- Helper: for any direction `i : Fin m` with `NoTwoTorsionDiff`, EITHER `4 * 2^m ≤ 3 * |G|`,
OR `4 • diff g i ≠ 0` and there exists a `(1, 1)` pair `2 • diff g i + diff g u = diff g v`! -/
private lemma direction_four_thirds_or_one_one (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) :
    4 * 2 ^ m ≤ 3 * Fintype.card G ∨
      (4 • diff g i ≠ 0 ∧
        ∃ u v : Fin m, u ≠ i ∧ v ≠ i ∧ u ≠ v ∧ 2 • diff g i + diff g u = diff g v) := by
  classical
  have h2a : 2 • diff g i ≠ 0 := hno2 i.succ 0 (Fin.succ_ne_zero i)
  -- Case 1: `4 • diff g i = 0` ⇒ `|G| ≥ (3/2) · 2^m`.
  by_cases h4a : 4 • diff g i = 0
  · left; have h32 := four_smul_eq_zero_three_halves_gap g hg i h2a h4a; omega
  -- Case 2a: `(1, 0)` pair in `CD1Pairs g i` ⇒ `|G| ≥ (3/2) · 2^m`.
  by_cases h10 : ∃ p ∈ CD1Pairs g i, p.1.card + p.2.card ≤ 1
  · left; have h32 := case_one_zero_three_halves g hg i (by omega) h10; omega
  -- Case 3: `(0, 1)` pair in `A1pPairs g i` ⇒ `|G| ≥ (11/8) · 2^m > (4/3) · 2^m`.
  by_cases h01 : ∃ p ∈ A1pPairs g i, p.1.card = 0
  · left; have h118 := case_zero_one_three_eighths g hg i (by omega) h2a h01; omega
  -- Case 2b: `(1, 1)` pair in `CD1Pairs g i` ⇒ return `Or.inr`!
  by_cases h11 : ∃ p ∈ CD1Pairs g i, p.1.card + p.2.card = 2
  · right
    refine ⟨h4a, ?_⟩
    obtain ⟨p, hp, hp2⟩ := h11
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨hA_sub, hB_sub⟩, hAB_disj, hA_pos, hB_le_A, hA_le_B1, heqAB⟩ := hp
    have hA1 : p.1.card = 1 := by omega
    have hB1 : p.2.card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hB1
    have hui : u ≠ i := (Finset.mem_erase.mp (hA_sub (hu_eq ▸ Finset.mem_singleton_self u))).1
    have hvi : v ≠ i := (Finset.mem_erase.mp (hB_sub (hv_eq ▸ Finset.mem_singleton_self v))).1
    have huv : u ≠ v := fun h =>
      Finset.disjoint_left.mp hAB_disj (hu_eq ▸ Finset.mem_singleton_self u)
        (hv_eq ▸ h ▸ Finset.mem_singleton_self u)
    rw [hu_eq, hv_eq] at heqAB
    exact ⟨u, v, hui, hvi, huv, by simpa [ssum] using heqAB⟩
  -- Otherwise every `p ∈ JointPairs g i` has `p.1.card + p.2.card ≥ 3`!
  left
  push Not at h10 h01 h11
  have hge3 : ∀ p ∈ JointPairs g i, 3 ≤ p.1.card + p.2.card := by
    intro p hp
    rcases Finset.mem_union.mp hp with hCD | hA1
    · have h1 := h10 p hCD
      have h2 := h11 p hCD
      omega
    · have h0 := h01 p hA1
      have hB := (Finset.mem_filter.mp hA1).2.2.1
      omega
  -- Case 4: `∃ p ∈ JointPairs g i, p.1.card + p.2.card = 3` ⇒ `|G| ≥ (43/32) · 2^m > (4/3) · 2^m`.
  by_cases h3 : ∃ p ∈ JointPairs g i, p.1.card + p.2.card = 3
  · have h43 := case_21_or_12_four_thirds g hg i hm h2a hge3 h3; omega
  push Not at h3
  have hge4 : ∀ p ∈ JointPairs g i, 4 ≤ p.1.card + p.2.card := fun p hp => by
    have := hge3 p hp; have := h3 p hp; omega
  -- Case 5: `|CD1Pairs22 g i| ≤ 3` by `card_cd1Pairs22_le_three`!
  have h22_le3 := card_cd1Pairs22_le_three g hg i hno2 h4a
  by_cases h22_le2 : (CD1Pairs22 g i).card ≤ 2
  · exact case_cd1Pairs22_le_two_four_thirds g hg i hm h2a hge4 h22_le2
  · exact case_cd1Pairs22_eq_three_four_thirds g hg i hm hno2 h4a hge4 (by omega)

/-- **No-2-Torsion-Difference `(4/3) · 2^(n-1)` Bound**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G` with
no order-2 differences (`∀ r ≠ s, 2 • (g r - g s) ≠ 0`), `4 * 2^(n - 1) ≤ 3 * |G|`. -/
theorem no_two_torsion_diff_four_thirds_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin n, r ≠ s → 2 • (g r - g s) ≠ 0) :
    4 * 2 ^ (n - 1) ≤ 3 * Fintype.card G := by
  classical
  -- Small cases `n = 2, 3, 4` follow immediately from `MinModulusGap.lean`:
  by_cases hn2 : n = 2
  · subst hn2
    have h3 := no_two_torsion_diff_two_ge_three g hg hno2; omega
  by_cases hn3 : n = 3
  · subst hn3
    have h7 := no_two_torsion_diff_three_ge_seven g hg hno2; omega
  by_cases hn4 : n = 4
  · subst hn4
    have h14 := no_two_torsion_diff_linear_gap 4 (by omega) g hg hno2; omega
  -- Now `n = m + 1` with `m ≥ 4`: apply `direction_four_thirds_or_one_one` to `i = 0`,
  -- and if `i = 0` has a `(1, 1)` pair `2 a_0 + a_u = a_v`, switch to direction `v`!
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm4 : 4 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  let i : Fin m := ⟨0, by omega⟩
  rcases direction_four_thirds_or_one_one g hg i hm4 hno2 with hdone | ⟨h4a_i, u, v, hui, hvi, huv, h11_i⟩
  · exact hdone
  · rcases direction_four_thirds_or_one_one g hg v hm4 hno2 with hdone | ⟨_, w, z, hwv, hzv, hwz, h11_v⟩
    · exact hdone
    · have h171 := case_both_one_one_four_thirds g hg i u v w z hm4 hno2 h4a_i
        hui hvi huv h11_i hwv hzv hwz h11_v
      omega

/-- **HEADLINE THEOREM (Universal Constant-Factor `(4/3) · 2^(n-1)` Bound for All Non-Elementary-2
Finite Abelian Groups)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
or `4 * 2^(n - 1) ≤ 3 * |G|` (i.e. `|G| ≥ (4 / 3) · 2^(n - 1)`). -/
theorem non_elem2_abelian_four_thirds_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      4 * 2 ^ (n - 1) ≤ 3 * Fintype.card G := by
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
      calc 4 * 2 ^ m ≤ 3 * (2 * 2 ^ m) := by omega
        _ ≤ 3 * (Fintype.card (G ⧸ V) * 2 ^ m) :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hq_ge2)
        _ = 3 * Fintype.card G := by rw [hLag]
    · have ht2 : 2 ≤ t := by omega
      have hq := no_two_torsion_diff_four_thirds_gap t ht2 h hh_val hh_no2
      have hpow : 2 ^ m = 2 ^ (t - 1) * 2 ^ (m + 1 - t) := by
        rw [← pow_add]; congr 1; omega
      calc 4 * 2 ^ m = (4 * 2 ^ (t - 1)) * 2 ^ (m + 1 - t) := by rw [hpow]; ring
        _ ≤ (3 * Fintype.card (G ⧸ V)) * 2 ^ (m + 1 - t) := Nat.mul_le_mul_right _ hq
        _ = 3 * (Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t)) := by ring
        _ = 3 * Fintype.card G := by rw [hLag]

/-- **HEADLINE THEOREM (Cyclic Group Constant-Factor `(4/3) · 2^(n-1)` Bound — Verbatim `IsValidMod`)**:
For every `n ≥ 3`, `N > 0`, and `A : Finset (ZMod N)` with `#A = n` and `IsValidMod A`,
`4 * 2^(n - 1) ≤ 3 * N` (equivalently `N ≥ (4 / 3) · 2^(n - 1)`). -/
theorem cyclic_min_modulus_four_thirds_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    4 * 2 ^ (n - 1) ≤ 3 * N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_four_thirds_gap n (by omega) g hg with ⟨hcardEq, hexp2⟩ | hbound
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

/-- Real-valued corollary of `cyclic_min_modulus_four_thirds_gap`:
`(4 / 3 : ℝ) * 2^(n - 1) ≤ N` for all `n ≥ 3`. -/
theorem cyclic_min_modulus_four_thirds_real (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (4 / 3 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (N : ℝ) := by
  have h := cyclic_min_modulus_four_thirds_gap n N hn hN A hcard hval
  have hR : (4 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (3 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- **Odd-Order Finite Abelian Group Constant-Factor `(4/3) · 2^(n-1)` Bound**:
For every odd-order finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple
`g : Fin n → G`, `4 * 2^(n - 1) ≤ 3 * |G|`. -/
theorem odd_order_abelian_four_thirds_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    4 * 2 ^ (n - 1) ≤ 3 * Fintype.card G := by
  rcases non_elem2_abelian_four_thirds_gap n hn g hg with ⟨hcardEq, _⟩ | hbound
  · exfalso
    have hpow : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
    rw [← hcardEq] at hpow
    rcases hodd with ⟨k, hk⟩
    rcases hpow with ⟨t, ht⟩
    omega
  · exact hbound

end FourThirdsBound

end MinModulusGap
