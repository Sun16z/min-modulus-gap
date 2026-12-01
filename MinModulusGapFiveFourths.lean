import MinModulusGap
import MinModulusGapBollobas
import MinModulusGapConst

/-!
# Universal Constant-Factor Lower Bound `|G| ≥ (5/4) · 2^(n-1)` for the Unique Multiset-Sum Problem

This module sharpens the unconditional constant-factor exponential-gap lower bound from
`(9/8) · 2^(n-1)` (in `MinModulusGapConst.lean`) to **`(5/4) · 2^(n-1)`** (`ε = 1/4 = 0.25`,
doubling the constant excess and capturing half of the entire gap to the abelian ceiling
`(3/2) · 2^(n-1)` attained by `ℤ/3ℤ × (ℤ/2ℤ)^(n-2)`):

> For **every** finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
> either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`), or
> `5 * 2^(n - 1) ≤ 4 * |G|` (i.e. `|G| ≥ (5 / 4) · 2^(n - 1)`).

In particular, for every `n ≥ 3`, every `N > 0`, and every `A : Finset (ZMod N)` with `#A = n`
and `IsValidMod A` (verbatim from `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`),
`5 * 2^(n - 1) ≤ 4 * N` (equivalently `(5 / 4 : ℝ) * 2^(n - 1) ≤ N`).

## Proof Architecture (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **Iterated 2-Torsion Quotient Reduction**: Reduces any non-elementary-2 finite abelian group
   (preserving `|G| / 2^(n-1)` exactly) to `NoTwoTorsionDiff g` (`∀ r ≠ s, 2 • (g r - g s) ≠ 0`).
   Cases `n ≤ 4` already satisfy `|G| ≥ (3/2) · 2^(n-1)` via `MinModulusGap.lean`.
2. **Refined Weighted Orbit-Potential Telescoping & Disjoint Holes**:
   Partition `HalfSubsets i` into five classes `(CD1, D2, A1p, A1le, Age2)`.
   Refining `orbitPot` yields `|D1| + 2|D2| + |A1le| ≤ |E|`, while disjointness of `+2a_i` and
   `+3a_i` hole images gives `|A1p| + |A1le| + 2|Age2| ≤ |E|`. Combining them yields two integer
   master inequalities:
   - **Master A**: `2^m ≤ 2|CD1| + |A1p| + 2|E|`,
   - **Master B**: `2^m + 2|Age2| ≤ 2|CD1| + 3|E|`.
3. **Symmetric Bollobás Families & `Q_00 ⊆ Age2` Forcing**:
   Both `CD1Pairs` (for `+2a_i`, drops `∈ {0, 1}`) and `A1pPairs` (for `+3a_i`, rise `+1`) satisfy
   Bollobás's symmetric two-families condition, AND every pair `(A, B)` with `A.Nonempty` forces
   every `S ∈ HalfSubsets i` disjoint from `A ∪ B` into `Age2Subsets g i`.
4. **Order-4 Bonus (`4 • a_i = 0 ⇒ |G| ≥ (3/2) · 2^m`) & No-4-Clique `(2, 2)` Lemma**:
   When `4 • a_i ≠ 0` and `NoTwoTorsionDiff g`, any four `(2, 2)` pairs in `CD1Pairs` have union
   of size `≤ 6`, where a kernel-verified finite check on `Fin 6` produces a `2+2` relation
   violating `no_valid_relation`. Thus at most `3` pairs of type `(2, 2)` exist, giving
   `|CD1| ≤ (11/32) · 2^(m-1)` and `|A1p| ≤ (5/16) · 2^(m-1)`, which closes `|G| ≥ (5/4) · 2^m`
   via Master A and Master B across all six cases.
-/

open Finset
open scoped BigOperators

namespace MinModulusGap

section FiveFourthsBound

variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-! ### Section 1: Five-Way Partition, Weighted Orbit Potential, and Master Inequalities -/

open Classical in
private noncomputable def sigmaWt5 (g : Fin (m + 1) → G) (z : G) : ℤ :=
  if h : ∃ S : Finset (Fin m), ssum g S = z then ((Classical.choose h).card : ℤ) else 0

private lemma sigmaWt5_ssum (g : Fin (m + 1) → G) (hg : ValidTuple g) (S : Finset (Fin m)) :
    sigmaWt5 g (ssum g S) = (S.card : ℤ) := by
  have hex : ∃ T : Finset (Fin m), ssum g T = ssum g S := ⟨S, rfl⟩
  have h1 : sigmaWt5 g (ssum g S) = ((Classical.choose hex).card : ℤ) := by
    unfold sigmaWt5; simp [hex]
  rw [h1, ssum_injective g hg (Classical.choose_spec hex)]

variable [Fintype G] [DecidableEq G]

open Classical in
private noncomputable def orbitPot5 (g : Fin (m + 1) → G) (i : Fin m) (z : G) : ℤ :=
  if z ∈ SigmaSet g then sigmaWt5 g z
  else if h : ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g then
    sigmaWt5 g (z - Nat.find h • diff g i) + ((Nat.find h : ℤ) - 1)
  else 0

omit [Fintype G] in
private lemma orbitPot5_of_mem (g : Fin (m + 1) → G) (i : Fin m) {z : G} (hz : z ∈ SigmaSet g) :
    orbitPot5 g i z = sigmaWt5 g z := by
  classical
  unfold orbitPot5
  simp [hz]

omit [Fintype G] in
private lemma orbitPot5_of_notMem_pos (g : Fin (m + 1) → G) (i : Fin m) {z : G}
    (hz : z ∉ SigmaSet g) (h : ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g) :
    orbitPot5 g i z = sigmaWt5 g (z - Nat.find h • diff g i) + ((Nat.find h : ℤ) - 1) := by
  classical
  unfold orbitPot5
  simp [hz, h]

omit [Fintype G] in
private lemma orbitPot5_of_notMem_neg (g : Fin (m + 1) → G) (i : Fin m) {z : G}
    (hz : z ∉ SigmaSet g) (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g) :
    orbitPot5 g i z = 0 := by
  classical
  unfold orbitPot5
  simp [hz, h]

omit [Fintype G] in
private lemma card_halfSubsets_eq5 (i : Fin m) : (HalfSubsets i).card = 2 ^ (m - 1) := by
  have hU : HalfSubsets i = (Finset.univ.erase i).powerset := by
    ext S
    simp only [HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro hiS j hjS; exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hjS), Finset.mem_univ j⟩
    · intro hsub hiS; exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
  rw [hU, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

omit [Fintype G] in
/-- Helper: `2 • diff g i + ssum g S ∈ SigmaSet g` iff `2 • diff g i + ssum g S ∈ HalfCube g i`
(for `S ∈ HalfSubsets i`). -/
private lemma two_smul_add_mem_sigma_iff_halfCube (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) {S : Finset (Fin m)} (hS : S ∈ HalfSubsets i) :
    2 • diff g i + ssum g S ∈ SigmaSet g ↔ 2 • diff g i + ssum g S ∈ HalfCube g i := by
  have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
  constructor
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨T, _, hTeq⟩
    by_cases hiT : i ∈ T
    · have h1 : ssum g T = diff g i + ssum g (T.erase i) := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
      exact False.elim (two_smul_ne_one_smul g hg i hiS (Finset.notMem_erase i T)
        (hTeq.symm.trans h1))
    · exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, hTeq⟩
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨T, _, hTeq⟩
    exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hTeq⟩

omit [Fintype G] in
/-- Helper: if `2 • diff g i + ssum g S ∉ SigmaSet g` and `3 • diff g i + ssum g S ∈ SigmaSet g`,
then `3 • diff g i + ssum g S ∈ HalfCube g i` (it cannot land in `H1`). -/
private lemma three_smul_add_mem_halfCube_of_exit (g : Fin (m + 1) → G) (i : Fin m)
    {S : Finset (Fin m)} (hnot2 : 2 • diff g i + ssum g S ∉ SigmaSet g)
    (hmem3 : 3 • diff g i + ssum g S ∈ SigmaSet g) :
    3 • diff g i + ssum g S ∈ HalfCube g i := by
  rcases Finset.mem_image.mp hmem3 with ⟨T, _, hTeq⟩
  by_cases hiT : i ∈ T
  · exfalso
    apply hnot2
    have h1 : ssum g T = diff g i + ssum g (T.erase i) := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
    have h2 : 2 • diff g i + ssum g S = ssum g (T.erase i) := by
      have h3 : diff g i + (2 • diff g i + ssum g S) = diff g i + ssum g (T.erase i) := by
        calc diff g i + (2 • diff g i + ssum g S)
            = 3 • diff g i + ssum g S := by rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul, add_assoc]
          _ = ssum g T := hTeq.symm
          _ = diff g i + ssum g (T.erase i) := h1
      exact add_left_cancel h3
    exact Finset.mem_image.mpr ⟨T.erase i, Finset.mem_univ _, h2.symm⟩
  · exact Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, hTeq⟩

/-- Subsets `S ∈ HalfSubsets i` with exact drop `1`: `2 • a_i + Φ(S) = Φ(T)` with `|S| = |T| + 1`. -/
def D1Subsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S =>
    ∃ T ∈ HalfSubsets i, 2 • diff g i + ssum g S = ssum g T ∧ S.card = T.card + 1

/-- Subsets `S ∈ HalfSubsets i` with drop `∈ {0, 1}`: `SameLayerSubsets ∪ D1Subsets`. -/
def CD1Subsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  SameLayerSubsets g i ∪ D1Subsets g i

/-- Subsets `S ∈ HalfSubsets i` with drop `≥ 2`: `2 • a_i + Φ(S) = Φ(T)` with `|T| + 2 ≤ |S|`. -/
def D2Subsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S =>
    ∃ T ∈ HalfSubsets i, 2 • diff g i + ssum g S = ssum g T ∧ T.card + 2 ≤ S.card

/-- Length-1 exit subsets with maximum weight rise `+1`:
`2 • a_i + Φ(S) ∉ Σ` and `3 • a_i + Φ(S) = Φ(T)` (`T ∈ HalfSubsets i`, `|T| = |S| + 1`). -/
def A1pSubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S =>
    2 • diff g i + ssum g S ∉ SigmaSet g ∧
      ∃ T ∈ HalfSubsets i, 3 • diff g i + ssum g S = ssum g T ∧ T.card = S.card + 1

/-- Length-1 exit subsets with non-positive weight change `|T| ≤ |S|`. -/
def A1leSubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S =>
    2 • diff g i + ssum g S ∉ SigmaSet g ∧
      ∃ T ∈ HalfSubsets i, 3 • diff g i + ssum g S = ssum g T ∧ T.card ≤ S.card

/-- Exit subsets with hole run length `≥ 2`: both `2 • a_i + Φ(S)` and `3 • a_i + Φ(S)` lie in `E`. -/
def Age2Subsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter fun S =>
    2 • diff g i + ssum g S ∉ SigmaSet g ∧ 3 • diff g i + ssum g S ∉ SigmaSet g

omit [Fintype G] in
private lemma sameLayer_disjoint_d1 (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    Disjoint (SameLayerSubsets g i) (D1Subsets g i) := by
  rw [Finset.disjoint_left]
  intro S hSame hD1
  have hlay := (Finset.mem_filter.mp hSame).2
  rw [HalfLayer, Finset.mem_image] at hlay
  obtain ⟨T₁, hT₁, hEq₁⟩ := hlay
  have hT₁card : T₁.card = S.card := (Finset.mem_filter.mp hT₁).2
  obtain ⟨T₂, _, hEq₂, hT₂card⟩ := (Finset.mem_filter.mp hD1).2
  have hTeq : T₁ = T₂ := ssum_injective g hg (hEq₁.trans hEq₂)
  subst hTeq; omega

omit [Fintype G] in
private lemma card_cd1_eq (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (CD1Subsets g i).card = (SameLayerSubsets g i).card + (D1Subsets g i).card :=
  Finset.card_union_of_disjoint (sameLayer_disjoint_d1 g hg i)

omit [Fintype G] in
private lemma exitSubsets_eq_union (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    ExitSubsets g i = A1pSubsets g i ∪ A1leSubsets g i ∪ Age2Subsets g i := by
  ext S
  simp only [ExitSubsets, A1pSubsets, A1leSubsets, Age2Subsets, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hShalf, hnotH⟩
    have hnot2 : 2 • diff g i + ssum g S ∉ SigmaSet g :=
      fun h => hnotH ((two_smul_add_mem_sigma_iff_halfCube g hg i hShalf).mp h)
    by_cases hmem3 : 3 • diff g i + ssum g S ∈ SigmaSet g
    · have hH3 := three_smul_add_mem_halfCube_of_exit g i hnot2 hmem3
      rcases Finset.mem_image.mp hH3 with ⟨T, hThalf, hTeq⟩
      have hstep : ssum g S + (2 + 1) • diff g i = ssum g T := by
        rw [show (2 + 1 : ℕ) = 3 by rfl, add_comm, ← hTeq]
      have hdrop := multi_step_level_drop g hg i (L := 2) (by omega) hstep
      have hTle : T.card ≤ S.card + 1 := by omega
      by_cases hTeq1 : T.card = S.card + 1
      · left; left; exact ⟨hShalf, hnot2, T, hThalf, hTeq.symm, hTeq1⟩
      · left; right; exact ⟨hShalf, hnot2, T, hThalf, hTeq.symm, by omega⟩
    · right; exact ⟨hShalf, hnot2, hmem3⟩
  · rintro ((⟨hShalf, hnot2, _⟩ | ⟨hShalf, hnot2, _⟩) | ⟨hShalf, hnot2, _⟩)
    all_goals exact ⟨hShalf, fun hH => hnot2 ((two_smul_add_mem_sigma_iff_halfCube g hg i hShalf).mpr hH)⟩

omit [Fintype G] in
private lemma exit_parts_disjoint (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    Disjoint (A1pSubsets g i) (A1leSubsets g i) ∧
    Disjoint (A1pSubsets g i ∪ A1leSubsets g i) (Age2Subsets g i) := by
  constructor
  · rw [Finset.disjoint_left]
    intro S h1 h2
    obtain ⟨_, _, T₁, _, hEq₁, hC₁⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, T₂, _, hEq₂, hC₂⟩ := Finset.mem_filter.mp h2
    have := ssum_injective g hg (hEq₁.symm.trans hEq₂)
    subst this; omega
  · rw [Finset.disjoint_left]
    intro S h1 h2
    have hnot3 := (Finset.mem_filter.mp h2).2.2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · obtain ⟨_, _, T, _, hEq, _⟩ := Finset.mem_filter.mp h1a
      exact hnot3 (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hEq.symm⟩)
    · obtain ⟨_, _, T, _, hEq, _⟩ := Finset.mem_filter.mp h1b
      exact hnot3 (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hEq.symm⟩)

omit [Fintype G] in
private lemma card_exitSubsets_eq (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (ExitSubsets g i).card =
      (A1pSubsets g i).card + (A1leSubsets g i).card + (Age2Subsets g i).card := by
  have ⟨hd1, hd2⟩ := exit_parts_disjoint g hg i
  rw [exitSubsets_eq_union g hg i, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]

omit [Fintype G] in
private lemma halfSubsets_eq_five_union (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    HalfSubsets i = (ExitSubsets g i ∪ CD1Subsets g i) ∪ D2Subsets g i := by
  ext S
  simp only [ExitSubsets, CD1Subsets, SameLayerSubsets, D1Subsets, D2Subsets,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · intro hShalf
    by_cases hH : 2 • diff g i + ssum g S ∈ HalfCube g i
    · rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
      have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
      have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
      have hle : T.card ≤ S.card := level_drop g hg i hiS hiT hTeq.symm
      by_cases h0 : T.card = S.card
      · left; right; left
        refine ⟨hShalf, ?_⟩
        rw [HalfLayer, Finset.mem_image]
        exact ⟨T, Finset.mem_filter.mpr ⟨hThalf, h0⟩, hTeq⟩
      · by_cases h1 : S.card = T.card + 1
        · left; right; right
          exact ⟨hShalf, T, hThalf, hTeq.symm, h1⟩
        · right
          exact ⟨hShalf, T, hThalf, hTeq.symm, by omega⟩
    · left; left; exact ⟨hShalf, hH⟩
  · rintro ((⟨h, _⟩ | (⟨h, _⟩ | ⟨h, _⟩)) | ⟨h, _⟩) <;> exact h

omit [Fintype G] in
private lemma exit_disjoint_cd1 (g : Fin (m + 1) → G) (i : Fin m) :
    Disjoint (ExitSubsets g i) (CD1Subsets g i) := by
  rw [Finset.disjoint_left]
  intro S hEx hCD
  have hnotH := (Finset.mem_filter.mp hEx).2
  rcases Finset.mem_union.mp hCD with hSame | hD1
  · have hlay := (Finset.mem_filter.mp hSame).2
    rw [HalfLayer, Finset.mem_image] at hlay
    obtain ⟨T, hT, hEq⟩ := hlay
    exact hnotH (Finset.mem_image.mpr ⟨T, (Finset.mem_filter.mp hT).1, hEq⟩)
  · obtain ⟨T, hT, hEq, _⟩ := (Finset.mem_filter.mp hD1).2
    exact hnotH (Finset.mem_image.mpr ⟨T, hT, hEq.symm⟩)

omit [Fintype G] in
private lemma exit_cd1_disjoint_d2 (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    Disjoint (ExitSubsets g i ∪ CD1Subsets g i) (D2Subsets g i) := by
  rw [Finset.disjoint_left]
  intro S h1 hD2
  obtain ⟨_, T₂, hT₂, hEq₂, hC₂⟩ := Finset.mem_filter.mp hD2
  rcases Finset.mem_union.mp h1 with hEx | hCD
  · exact (Finset.mem_filter.mp hEx).2 (Finset.mem_image.mpr ⟨T₂, hT₂, hEq₂.symm⟩)
  · rcases Finset.mem_union.mp hCD with hSame | hD1
    · have hlay := (Finset.mem_filter.mp hSame).2
      rw [HalfLayer, Finset.mem_image] at hlay
      obtain ⟨T₁, hT₁, hEq₁⟩ := hlay
      have hC₁ : T₁.card = S.card := (Finset.mem_filter.mp hT₁).2
      have := ssum_injective g hg (hEq₁.trans hEq₂)
      subst this; omega
    · obtain ⟨_, T₁, _, hEq₁, hC₁⟩ := Finset.mem_filter.mp hD1
      have := ssum_injective g hg (hEq₁.symm.trans hEq₂)
      subst this; omega

omit [Fintype G] in
lemma five_way_partition_card (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (CD1Subsets g i).card + (D2Subsets g i).card +
      (A1pSubsets g i).card + (A1leSubsets g i).card + (Age2Subsets g i).card = 2 ^ (m - 1) := by
  have h1 := congrArg Finset.card (halfSubsets_eq_five_union g hg i)
  rw [card_halfSubsets_eq5 i, Finset.card_union_of_disjoint (exit_cd1_disjoint_d2 g hg i),
    Finset.card_union_of_disjoint (exit_disjoint_cd1 g i), card_exitSubsets_eq g hg i] at h1
  omega

/-- **Refined Weighted Orbit-Potential Inequality (`★₁`)**:
`|D1| + 2 * |D2| + |A1le| ≤ |G| - 2^m`. -/
lemma weighted_orbit_pot_le_excess (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (D1Subsets g i).card + 2 * (D2Subsets g i).card + (A1leSubsets g i).card ≤
      Fintype.card G - 2 ^ m := by
  classical
  let a : G := diff g i
  let E : Finset G := Finset.univ \ SigmaSet g
  have hE_card : E.card = Fintype.card G - 2 ^ m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_sigmaSet g hg]
  have hcard_ge2 : 2 ≤ Fintype.card G := by
    have hge := card_ge_two_pow g hg
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
    have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
    omega
  have htel : ∑ z : G, (orbitPot5 g i (z + a) - orbitPot5 g i z) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ z : G, orbitPot5 g i (z + a) = ∑ z : G, orbitPot5 g i z :=
      Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  let H0 : Finset G := (HalfSubsets i).image (ssum g)
  let H1 : Finset G := (HalfSubsets i).image (fun U => ssum g (insert i U))
  have hH0_disj_H1 : Disjoint H0 H1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨U, _, hEq⟩
    exact (Finset.mem_filter.mp hS).2 (ssum_injective g hg hEq ▸ Finset.mem_insert_self i U)
  have hSigma_eq : SigmaSet g = H0 ∪ H1 := by
    ext z
    simp only [SigmaSet, H0, H1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, rfl⟩
      by_cases hiS : i ∈ S
      · right; exact ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩,
          by rw [Finset.insert_erase hiS]⟩
      · left; exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
    · rintro (⟨S, _, rfl⟩ | ⟨U, _, rfl⟩)
      · exact ⟨S, rfl⟩
      · exact ⟨insert i U, rfl⟩
  have hUniv_eq : (Finset.univ : Finset G) = SigmaSet g ∪ E := by ext z; simp [E]
  have hSigma_disj_E : Disjoint (SigmaSet g) E := Finset.disjoint_sdiff
  -- Sum over `H0`: `= 2^(m - 1)`.
  have hsum_H0 : ∑ z ∈ H0, (orbitPot5 g i (z + a) - orbitPot5 g i z) = (2 ^ (m - 1) : ℤ) := by
    rw [Finset.sum_image (fun S _ T _ h => ssum_injective g hg h)]
    have hterm : ∀ S ∈ HalfSubsets i,
        orbitPot5 g i (ssum g S + a) - orbitPot5 g i (ssum g S) = 1 := by
      intro S hS
      have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
      have h1 : ssum g S + a = ssum g (insert i S) := by
        unfold ssum; rw [Finset.sum_insert hiS, add_comm]
      have hmem1 : ssum g S ∈ SigmaSet g := Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩
      have hmem2 : ssum g S + a ∈ SigmaSet g := by
        rw [h1]; exact Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, rfl⟩
      rw [orbitPot5_of_mem g i hmem2, orbitPot5_of_mem g i hmem1, h1,
        sigmaWt5_ssum g hg, sigmaWt5_ssum g hg, Finset.card_insert_of_notMem hiS,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, card_halfSubsets_eq5 i]
    norm_cast
  -- Sum over `H1`: Exit (`0`), SameLayer (`≤ -1`), D1 (`≤ -2`), D2 (`≤ -3`).
  have hH1_inj : Set.InjOn (fun U : Finset (Fin m) => ssum g (insert i U)) (HalfSubsets i) := by
    intro U hU V hV heq
    have hiU : i ∉ (U : Finset (Fin m)) := (Finset.mem_filter.mp hU).2
    have hiV : i ∉ (V : Finset (Fin m)) := (Finset.mem_filter.mp hV).2
    have h1 := congrArg (fun X => X.erase i) (ssum_injective g hg heq)
    simpa [Finset.erase_insert hiU, Finset.erase_insert hiV] using h1
  have hstep_eq : ∀ U ∈ HalfSubsets i, ssum g (insert i U) + a = 2 • a + ssum g U := by
    intro U hU
    have hiU : i ∉ U := (Finset.mem_filter.mp hU).2
    unfold ssum; rw [Finset.sum_insert hiU, two_smul]; abel
  have hsum_H1 : ∑ z ∈ H1, (orbitPot5 g i (z + a) - orbitPot5 g i z) ≤
      -((SameLayerSubsets g i).card : ℤ) - 2 * ((D1Subsets g i).card : ℤ) -
      3 * ((D2Subsets g i).card : ℤ) := by
    rw [Finset.sum_image hH1_inj, halfSubsets_eq_five_union g hg i,
      Finset.sum_union (exit_cd1_disjoint_d2 g hg i),
      Finset.sum_union (exit_disjoint_cd1 g i)]
    unfold CD1Subsets
    rw [Finset.sum_union (sameLayer_disjoint_d1 g hg i)]
    have hExit_sum : ∑ U ∈ ExitSubsets g i,
        (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U))) = 0 := by
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
      have hnotS : ssum g (insert i U) + a ∉ SigmaSet g := by
        rw [hstep_eq U hUhalf]
        exact fun h => (Finset.mem_filter.mp hU).2
          ((two_smul_add_mem_sigma_iff_halfCube g hg i hUhalf).mp h)
      have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
        Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
      have hex1 : ∃ k : ℕ, 1 ≤ k ∧ (ssum g (insert i U) + a) - k • diff g i ∈ SigmaSet g :=
        ⟨1, le_rfl, by simpa [a] using hmemZ⟩
      have hfind1 : Nat.find hex1 = 1 :=
        le_antisymm (Nat.find_min' hex1 ⟨le_rfl, by simpa [a] using hmemZ⟩) (Nat.find_spec hex1).1
      rw [orbitPot5_of_notMem_pos g i hnotS hex1, orbitPot5_of_mem g i hmemZ, hfind1]
      simp [a]
    have hSame_sum : ∑ U ∈ SameLayerSubsets g i,
        (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U))) ≤
        -((SameLayerSubsets g i).card : ℤ) := by
      calc ∑ U ∈ SameLayerSubsets g i,
              (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U)))
          ≤ ∑ _U ∈ SameLayerSubsets g i, (-1 : ℤ) := Finset.sum_le_sum fun U hU => by
            have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
            have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
            have hlay := (Finset.mem_filter.mp hU).2
            rw [HalfLayer, Finset.mem_image] at hlay
            obtain ⟨T, hT, hTeq⟩ := hlay
            have hTcard : T.card = U.card := (Finset.mem_filter.mp hT).2
            have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
              Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
            have hza : ssum g (insert i U) + a = ssum g T := (hstep_eq U hUhalf).trans hTeq.symm
            have hmemZa : ssum g (insert i U) + a ∈ SigmaSet g := by
              rw [hza]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
            rw [orbitPot5_of_mem g i hmemZa, orbitPot5_of_mem g i hmemZ, hza,
              sigmaWt5_ssum g hg, sigmaWt5_ssum g hg, Finset.card_insert_of_notMem hiU, hTcard,
              Nat.cast_add, Nat.cast_one]
            omega
        _ = -((SameLayerSubsets g i).card : ℤ) := by simp
    have hD1_sum : ∑ U ∈ D1Subsets g i,
        (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U))) ≤
        -2 * ((D1Subsets g i).card : ℤ) := by
      calc ∑ U ∈ D1Subsets g i,
              (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U)))
          ≤ ∑ _U ∈ D1Subsets g i, (-2 : ℤ) := Finset.sum_le_sum fun U hU => by
            obtain ⟨hUhalf, T, _, hTeq, hC⟩ := Finset.mem_filter.mp hU
            have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
            have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
              Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
            have hza : ssum g (insert i U) + a = ssum g T := (hstep_eq U hUhalf).trans hTeq
            have hmemZa : ssum g (insert i U) + a ∈ SigmaSet g := by
              rw [hza]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
            rw [orbitPot5_of_mem g i hmemZa, orbitPot5_of_mem g i hmemZ, hza,
              sigmaWt5_ssum g hg, sigmaWt5_ssum g hg, Finset.card_insert_of_notMem hiU,
              Nat.cast_add, Nat.cast_one]
            omega
        _ = -2 * ((D1Subsets g i).card : ℤ) := by simp [mul_comm]
    have hD2_sum : ∑ U ∈ D2Subsets g i,
        (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U))) ≤
        -3 * ((D2Subsets g i).card : ℤ) := by
      calc ∑ U ∈ D2Subsets g i,
              (orbitPot5 g i (ssum g (insert i U) + a) - orbitPot5 g i (ssum g (insert i U)))
          ≤ ∑ _U ∈ D2Subsets g i, (-3 : ℤ) := Finset.sum_le_sum fun U hU => by
            obtain ⟨hUhalf, T, _, hTeq, hC⟩ := Finset.mem_filter.mp hU
            have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
            have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
              Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
            have hza : ssum g (insert i U) + a = ssum g T := (hstep_eq U hUhalf).trans hTeq
            have hmemZa : ssum g (insert i U) + a ∈ SigmaSet g := by
              rw [hza]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
            rw [orbitPot5_of_mem g i hmemZa, orbitPot5_of_mem g i hmemZ, hza,
              sigmaWt5_ssum g hg, sigmaWt5_ssum g hg, Finset.card_insert_of_notMem hiU,
              Nat.cast_add, Nat.cast_one]
            omega
        _ = -3 * ((D2Subsets g i).card : ℤ) := by simp [mul_comm]
    linarith
  -- Sum over `E`: split into `E_stay` (`≤ |E| - |ExitSubsets|`) and `E_ret` (`≤ -|A1leSubsets|`).
  let E_stay : Finset G := E.filter (fun z => z + a ∈ E)
  let E_ret : Finset G := E.filter (fun z => z + a ∉ E)
  have hE_part : E = E_stay ∪ E_ret := by
    ext z; simp only [E_stay, E_ret, Finset.mem_union, Finset.mem_filter]; tauto
  have hE_disj : Disjoint E_stay E_ret := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hEstay_card : E_stay.card + (ExitSubsets g i).card = E.card := by
    let ExImg : Finset G := (ExitSubsets g i).image (fun U => 2 • a + ssum g U)
    have hExImg_card : ExImg.card = (ExitSubsets g i).card :=
      Finset.card_image_of_injective _ fun U V hUV => ssum_injective g hg (add_left_cancel hUV)
    have hExImg_sub : ExImg ⊆ E := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨U, hU, rfl⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
        (Finset.mem_filter.mp hU).2 ((two_smul_add_mem_sigma_iff_halfCube g hg i
          (Finset.mem_filter.mp hU).1).mp hmem)⟩
    have hEstay_img : E_stay.image (fun z => z + a) = E \ ExImg := by
      ext y
      simp only [E_stay, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨z, ⟨hzE, hzaE⟩, rfl⟩
        refine ⟨hzaE, fun hEx => ?_⟩
        rcases Finset.mem_image.mp hEx with ⟨U, hU, hUeq⟩
        have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
        have hz_eq : z = ssum g (insert i U) :=
          add_right_cancel (by rw [hstep_eq U hUhalf, hUeq])
        exact (Finset.mem_sdiff.mp hzE).2
          (by rw [hz_eq]; exact Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩)
      · rintro ⟨hyE, hyNotEx⟩
        refine ⟨y - a, ⟨?_, by simpa using hyE⟩, sub_add_cancel y a⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmemSig => ?_⟩
        rcases Finset.mem_image.mp hmemSig with ⟨S, _, hSeq⟩
        by_cases hiS : i ∈ S
        · let U := S.erase i
          have hUhalf : U ∈ HalfSubsets i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩
          have hy_eq : 2 • a + ssum g U = y := by
            have h1 : ssum g S = a + ssum g U := by unfold ssum; rw [← Finset.add_sum_erase _ _ hiS]
            calc 2 • a + ssum g U = (a + ssum g U) + a := by rw [two_smul]; abel
              _ = ssum g S + a := by rw [h1]
              _ = (y - a) + a := by rw [hSeq]
              _ = y := sub_add_cancel y a
          have hUexit : U ∈ ExitSubsets g i :=
            Finset.mem_filter.mpr ⟨hUhalf, fun hH =>
              (Finset.mem_sdiff.mp hyE).2 (by
                rw [← hy_eq]
                exact (two_smul_add_mem_sigma_iff_halfCube g hg i hUhalf).mpr hH)⟩
          exact hyNotEx (Finset.mem_image.mpr ⟨U, hUexit, hy_eq⟩)
        · have hySig : y ∈ SigmaSet g := by
            refine Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, ?_⟩
            unfold ssum; rw [Finset.sum_insert hiS]
            calc a + ∑ x ∈ S, diff g x = ssum g S + a := by unfold ssum; abel
              _ = (y - a) + a := by rw [hSeq]
              _ = y := sub_add_cancel y a
          exact (Finset.mem_sdiff.mp hyE).2 hySig
    have hcard_img : (E_stay.image (fun z => z + a)).card = E_stay.card :=
      Finset.card_image_of_injective _ (add_left_injective a)
    have hsdiff := Finset.card_sdiff_add_card_eq_card hExImg_sub
    rw [← hEstay_img, hcard_img, hExImg_card] at hsdiff
    exact hsdiff
  have hsum_Estay : ∑ z ∈ E_stay, (orbitPot5 g i (z + a) - orbitPot5 g i z) ≤ (E_stay.card : ℤ) := by
    calc ∑ z ∈ E_stay, (orbitPot5 g i (z + a) - orbitPot5 g i z)
        ≤ ∑ _z ∈ E_stay, (1 : ℤ) := Finset.sum_le_sum fun z hz => by
          have hzNotS : z ∉ SigmaSet g := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
          have hzaNotS : z + a ∉ SigmaSet g := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).2).2
          by_cases hAnc : ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g
          · have hAncNext : ∃ k : ℕ, 1 ≤ k ∧ (z + a) - k • diff g i ∈ SigmaSet g := by
              refine ⟨Nat.find hAnc + 1, by omega, ?_⟩
              have hsub : (z + a) - (Nat.find hAnc + 1) • diff g i = z - Nat.find hAnc • diff g i := by
                rw [add_nsmul, one_nsmul]; dsimp [a]; abel
              rw [hsub]; exact (Nat.find_spec hAnc).2
            have hfind_next : Nat.find hAncNext = Nat.find hAnc + 1 := by
              apply le_antisymm
              · refine Nat.find_min' hAncNext ⟨by omega, ?_⟩
                have hsub : (z + a) - (Nat.find hAnc + 1) • diff g i = z - Nat.find hAnc • diff g i := by
                  rw [add_nsmul, one_nsmul]; dsimp [a]; abel
                rw [hsub]; exact (Nat.find_spec hAnc).2
              · obtain ⟨hk1, hkmem⟩ := Nat.find_spec hAncNext
                have hne1 : Nat.find hAncNext ≠ 1 := by
                  intro h1; rw [h1, one_nsmul] at hkmem
                  have : (z + a) - diff g i = z := by dsimp [a]; abel
                  rw [this] at hkmem; exact hzNotS hkmem
                have hprev : Nat.find hAnc ≤ Nat.find hAncNext - 1 := by
                  refine Nat.find_min' hAnc ⟨by omega, ?_⟩
                  have hsub : z - (Nat.find hAncNext - 1) • diff g i =
                      (z + a) - Nat.find hAncNext • diff g i := by
                    have hk_eq : Nat.find hAncNext = (Nat.find hAncNext - 1) + 1 := by omega
                    conv_rhs => rw [hk_eq, add_nsmul, one_nsmul]
                    dsimp [a]; abel
                  rw [hsub]; exact hkmem
                omega
            rw [orbitPot5_of_notMem_pos g i hzaNotS hAncNext, orbitPot5_of_notMem_pos g i hzNotS hAnc,
              hfind_next]
            have hsub : (z + a) - (Nat.find hAnc + 1) • diff g i = z - Nat.find hAnc • diff g i := by
              rw [add_nsmul, one_nsmul]; dsimp [a]; abel
            rw [hsub, Nat.cast_add, Nat.cast_one]; omega
          · have hNotNext : ¬ ∃ k : ℕ, 1 ≤ k ∧ (z + a) - k • diff g i ∈ SigmaSet g := by
              rintro ⟨k, hk1, hkmem⟩
              by_cases hk_eq1 : k = 1
              · rw [hk_eq1, one_nsmul] at hkmem
                have : (z + a) - diff g i = z := by dsimp [a]; abel
                rw [this] at hkmem; exact hzNotS hkmem
              · apply hAnc
                refine ⟨k - 1, by omega, ?_⟩
                have hsub : z - (k - 1) • diff g i = (z + a) - k • diff g i := by
                  have hk_eq : k = (k - 1) + 1 := by omega
                  conv_rhs => rw [hk_eq, add_nsmul, one_nsmul]
                  dsimp [a]; abel
                rw [hsub]; exact hkmem
            rw [orbitPot5_of_notMem_neg g i hzaNotS hNotNext, orbitPot5_of_notMem_neg g i hzNotS hAnc]
            omega
      _ = (E_stay.card : ℤ) := by simp
  -- Refined `E_ret` bound: `≤ -|A1leSubsets g i|`.
  let A1leImg : Finset G := (A1leSubsets g i).image (fun S => 2 • a + ssum g S)
  have hA1leImg_sub : A1leImg ⊆ E_ret := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
    obtain ⟨_, hnot2, T, _, hEq3, _⟩ := Finset.mem_filter.mp hS
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot2⟩, fun hzaE => ?_⟩
    have hza3 : (2 • a + ssum g S) + a = ssum g T := by
      calc (2 • a + ssum g S) + a = 3 • a + ssum g S := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]; abel
        _ = ssum g T := hEq3
    exact (Finset.mem_sdiff.mp hzaE).2 (by rw [hza3]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩)
  have hA1leImg_card : A1leImg.card = (A1leSubsets g i).card :=
    Finset.card_image_of_injective _ fun S₁ S₂ h => ssum_injective g hg (add_left_cancel h)
  have hEret_nonpos : ∀ z ∈ E_ret, orbitPot5 g i (z + a) - orbitPot5 g i z ≤ 0 := by
    intro z hz
    have hzNotS : z ∉ SigmaSet g := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2
    have hzaS : z + a ∈ SigmaSet g := by
      by_contra h
      exact (Finset.mem_filter.mp hz).2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    have hcard0 : Fintype.card G • a = 0 := by
      obtain ⟨t, ht⟩ := addOrderOf_dvd_card (x := a)
      rw [ht, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hAnc : ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g := by
      refine ⟨Fintype.card G - 1, by omega, ?_⟩
      have hsub : z - (Fintype.card G - 1) • diff g i = z + a := by
        have hq : Fintype.card G = (Fintype.card G - 1) + 1 := by omega
        have h0 : ((Fintype.card G - 1) + 1) • a = 0 := by rwa [← hq]
        rw [add_nsmul, one_nsmul] at h0
        calc z - (Fintype.card G - 1) • diff g i
            = z - (Fintype.card G - 1) • a + ((Fintype.card G - 1) • a + a) := by rw [h0, add_zero]
          _ = z + a := by abel
      rwa [hsub]
    obtain ⟨hL1, hAncMem⟩ := Nat.find_spec hAnc
    rcases Finset.mem_image.mp hAncMem with ⟨S, _, hSeq⟩
    rcases Finset.mem_image.mp hzaS with ⟨T, _, hTeq⟩
    have hstep : ssum g S + (Nat.find hAnc + 1) • diff g i = ssum g T := by
      rw [hSeq, hTeq, add_nsmul, one_nsmul]; dsimp [a]; abel
    have hdrop := multi_step_level_drop g hg i hL1 hstep
    rw [orbitPot5_of_mem g i hzaS, orbitPot5_of_notMem_pos g i hzNotS hAnc,
      ← hSeq, ← hTeq, sigmaWt5_ssum g hg, sigmaWt5_ssum g hg]
    omega
  have hA1le_le_neg1 : ∀ z ∈ A1leImg, orbitPot5 g i (z + a) - orbitPot5 g i z ≤ -1 := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
    obtain ⟨hShalf, hnot2, T, _, hEq3, hTle⟩ := Finset.mem_filter.mp hS
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have hza3 : (2 • a + ssum g S) + a = ssum g T := by
      calc (2 • a + ssum g S) + a = 3 • a + ssum g S := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]; abel
        _ = ssum g T := hEq3
    have hzaS : (2 • a + ssum g S) + a ∈ SigmaSet g := by
      rw [hza3]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
    have hprev_eq : (2 • a + ssum g S) - 1 • diff g i = ssum g (insert i S) := by
      rw [one_nsmul, two_smul]; unfold ssum; rw [Finset.sum_insert hiS]; dsimp [a]; abel
    have hAnc : ∃ k : ℕ, 1 ≤ k ∧ (2 • a + ssum g S) - k • diff g i ∈ SigmaSet g :=
      ⟨1, le_rfl, by rw [hprev_eq]; exact Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, rfl⟩⟩
    have hfind1 : Nat.find hAnc = 1 :=
      le_antisymm (Nat.find_min' hAnc ⟨le_rfl, by
        rw [hprev_eq]; exact Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, rfl⟩⟩)
        (Nat.find_spec hAnc).1
    rw [orbitPot5_of_mem g i hzaS, orbitPot5_of_notMem_pos g i hnot2 hAnc,
      hza3, hfind1, hprev_eq, sigmaWt5_ssum g hg, sigmaWt5_ssum g hg,
      Finset.card_insert_of_notMem hiS, Nat.cast_add, Nat.cast_one]
    omega
  have hsum_Eret : ∑ z ∈ E_ret, (orbitPot5 g i (z + a) - orbitPot5 g i z) ≤
      -((A1leSubsets g i).card : ℤ) := by
    have hsplit : E_ret = A1leImg ∪ (E_ret \ A1leImg) := (Finset.union_sdiff_of_subset hA1leImg_sub).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have h1 : ∑ z ∈ A1leImg, (orbitPot5 g i (z + a) - orbitPot5 g i z) ≤
        -((A1leSubsets g i).card : ℤ) := by
      calc ∑ z ∈ A1leImg, (orbitPot5 g i (z + a) - orbitPot5 g i z)
          ≤ ∑ _z ∈ A1leImg, (-1 : ℤ) := Finset.sum_le_sum hA1le_le_neg1
        _ = -(A1leImg.card : ℤ) := by simp
        _ = -((A1leSubsets g i).card : ℤ) := by rw [hA1leImg_card]
    have h2 : ∑ z ∈ E_ret \ A1leImg, (orbitPot5 g i (z + a) - orbitPot5 g i z) ≤ 0 :=
      Finset.sum_nonpos fun z hz => hEret_nonpos z (Finset.mem_sdiff.mp hz).1
    linarith
  have hsum_all :
      (∑ z ∈ H0, (orbitPot5 g i (z + a) - orbitPot5 g i z)) +
      (∑ z ∈ H1, (orbitPot5 g i (z + a) - orbitPot5 g i z)) +
      (∑ z ∈ E_stay, (orbitPot5 g i (z + a) - orbitPot5 g i z)) +
      (∑ z ∈ E_ret, (orbitPot5 g i (z + a) - orbitPot5 g i z)) = 0 := by
    rw [← Finset.sum_union hH0_disj_H1, ← hSigma_eq, add_assoc,
      ← Finset.sum_union hE_disj, ← hE_part, ← Finset.sum_union hSigma_disj_E, ← hUniv_eq]
    exact htel
  have hpart : (ExitSubsets g i).card + (SameLayerSubsets g i).card +
      (D1Subsets g i).card + (D2Subsets g i).card = 2 ^ (m - 1) := by
    have h1 := five_way_partition_card g hg i
    have h2 := card_cd1_eq g hg i
    have h3 := card_exitSubsets_eq g hg i
    omega
  have hZ : ((D1Subsets g i).card : ℤ) + 2 * ((D2Subsets g i).card : ℤ) +
      ((A1leSubsets g i).card : ℤ) ≤ (E.card : ℤ) := by
    have h1 : (E_stay.card : ℤ) + ((ExitSubsets g i).card : ℤ) = (E.card : ℤ) := by
      exact_mod_cast hEstay_card
    have h2 : ((ExitSubsets g i).card : ℤ) + ((SameLayerSubsets g i).card : ℤ) +
        ((D1Subsets g i).card : ℤ) + ((D2Subsets g i).card : ℤ) = (2 ^ (m - 1) : ℤ) := by
      exact_mod_cast hpart
    linarith
  have hN : (D1Subsets g i).card + 2 * (D2Subsets g i).card + (A1leSubsets g i).card ≤ E.card := by
    exact_mod_cast hZ
  rwa [← hE_card]

/-- **Disjoint-Holes Inequality (`★₂`)**:
`|A1p| + |A1le| + 2 * |Age2| ≤ |G| - 2^m`. -/
lemma disjoint_holes_le_excess (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (A1pSubsets g i).card + (A1leSubsets g i).card + 2 * (Age2Subsets g i).card ≤
      Fintype.card G - 2 ^ m := by
  classical
  let a : G := diff g i
  let E : Finset G := Finset.univ \ SigmaSet g
  have hE_card : E.card = Fintype.card G - 2 ^ m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_sigmaSet g hg]
  let E1 : Finset G := (ExitSubsets g i).image (fun S => 2 • a + ssum g S)
  let E2 : Finset G := (Age2Subsets g i).image (fun S => 3 • a + ssum g S)
  have hE1_sub : E1 ⊆ E := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
      (Finset.mem_filter.mp hS).2 ((two_smul_add_mem_sigma_iff_halfCube g hg i
        (Finset.mem_filter.mp hS).1).mp hmem)⟩
  have hE2_sub : E2 ⊆ E := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨S, hS, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2.2⟩
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨S₁, hS₁, hEq₁⟩
    rcases Finset.mem_image.mp hz2 with ⟨S₂, hS₂, hEq₂⟩
    have hi1 : i ∉ S₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₁).1).2
    have hi2 : i ∉ S₂ := (Finset.mem_filter.mp (Finset.mem_filter.mp hS₂).1).2
    have hsum_eq : ssum g S₁ = ssum g (insert i S₂) := by
      have h3 : 2 • a + ssum g S₁ = 2 • a + (a + ssum g S₂) := by
        calc 2 • a + ssum g S₁ = z := hEq₁
          _ = 3 • a + ssum g S₂ := hEq₂.symm
          _ = 2 • a + (a + ssum g S₂) := by
                rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul, add_assoc]
      have h4 := add_left_cancel h3
      rw [h4]; unfold ssum; rw [Finset.sum_insert hi2]
    have hS1_eq := ssum_injective g hg hsum_eq
    exact hi1 (hS1_eq ▸ Finset.mem_insert_self i S₂)
  have hE1_card : E1.card = (ExitSubsets g i).card :=
    Finset.card_image_of_injective _ fun S₁ S₂ h => ssum_injective g hg (add_left_cancel h)
  have hE2_card : E2.card = (Age2Subsets g i).card :=
    Finset.card_image_of_injective _ fun S₁ S₂ h => ssum_injective g hg (add_left_cancel h)
  have hle : E1.card + E2.card ≤ E.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hE1_sub hE2_sub)
  rw [hE1_card, hE2_card, card_exitSubsets_eq g hg i, hE_card] at hle
  omega

/-- **Master Inequality A**: `2^m ≤ 2 * |CD1| + |A1p| + 2 * (|G| - 2^m)`. -/
lemma master_ineq_A (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    2 ^ m ≤ 2 * (CD1Subsets g i).card + (A1pSubsets g i).card + 2 * (Fintype.card G - 2 ^ m) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpart := five_way_partition_card g hg i
  have h1 := weighted_orbit_pot_le_excess g hg i
  have h2 := disjoint_holes_le_excess g hg i
  omega

/-- **Master Inequality B**: `2^m + 2 * |Age2| ≤ 2 * |CD1| + 3 * (|G| - 2^m)`. -/
lemma master_ineq_B (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    2 ^ m + 2 * (Age2Subsets g i).card ≤
      2 * (CD1Subsets g i).card + 3 * (Fintype.card G - 2 ^ m) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpart := five_way_partition_card g hg i
  have h1 := weighted_orbit_pot_le_excess g hg i
  have h2 := disjoint_holes_le_excess g hg i
  omega

/-! ### Section 2: Generalized Symmetric Bollobás Density Bounds -/

private lemma eight_mul_choose_le_three_mul_two_pow :
    ∀ N : ℕ, 3 ≤ N → ∀ k : ℕ, 8 * Nat.choose N k ≤ 3 * 2 ^ N := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro hn k
    by_cases h3 : n = 2
    · subst h3
      by_cases hk : k ≤ 3
      · interval_cases k <;> decide
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    · have hn3 : 3 ≤ n := by omega
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, mul_one]
        have : 2 ^ 3 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      | succ j =>
        rw [Nat.choose_succ_succ, mul_add, pow_succ']
        have h1 := ih hn3 j
        have h2 := ih hn3 (j + 1)
        linarith

private lemma sixteen_mul_choose_le_five_mul_two_pow :
    ∀ N : ℕ, 5 ≤ N → ∀ k : ℕ, 16 * Nat.choose N k ≤ 5 * 2 ^ N := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro hn k
    by_cases h5 : n = 4
    · subst h5
      by_cases hk : k ≤ 5
      · interval_cases k <;> decide
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    · have hn5 : 5 ≤ n := by omega
      cases k with
      | zero =>
        simp only [Nat.choose_zero_right, mul_one]
        have : 2 ^ 5 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      | succ j =>
        rw [Nat.choose_succ_succ, mul_add, pow_succ']
        have h1 := ih hn5 j
        have h2 := ih hn5 (j + 1)
        linarith

/-- Reduced disjoint pairs `(A, B)` in `univ.erase i` for `CD1Subsets g i`:
`A ∩ B = ∅`, `1 ≤ |A|`, `|B| ≤ |A| ≤ |B| + 1`, and `2 • a_i + Φ(A) = Φ(B)`. -/
def CD1Pairs (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  let U := Finset.univ.erase i
  (U.powerset ×ˢ U.powerset).filter fun p =>
    Disjoint p.1 p.2 ∧ 1 ≤ p.1.card ∧ p.2.card ≤ p.1.card ∧ p.1.card ≤ p.2.card + 1 ∧
      2 • diff g i + ssum g p.1 = ssum g p.2

/-- The `(2, 2)` pairs inside `CD1Pairs g i`. -/
def CD1Pairs22 (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  (CD1Pairs g i).filter fun p => p.1.card = 2 ∧ p.2.card = 2

/-- Reduced disjoint pairs `(A, B)` in `univ.erase i` for `A1pSubsets g i`:
`A ∩ B = ∅`, `|B| = |A| + 1`, and `3 • a_i + Φ(A) = Φ(B)`. -/
def A1pPairs (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  let U := Finset.univ.erase i
  (U.powerset ×ˢ U.powerset).filter fun p =>
    Disjoint p.1 p.2 ∧ p.2.card = p.1.card + 1 ∧ 3 • diff g i + ssum g p.1 = ssum g p.2

omit [Fintype G] [DecidableEq G] in
/-- Generic Bollobás cross-intersection lemma for any fixed shift `c : G` and any two distinct
disjoint pairs `(A₁, B₁) ≠ (A₂, B₂)` with `(|A₂| - |B₂|) - (|A₁| - |B₁|) ≤ 1`. -/
private lemma shiftPairs_cross_nonempty (g : Fin (m + 1) → G) (hg : ValidTuple g) (c : G)
    {p₁ p₂ : Finset (Fin m) × Finset (Fin m)}
    (hd1 : Disjoint p₁.1 p₁.2) (hd2 : Disjoint p₂.1 p₂.2)
    (heq1 : c + ssum g p₁.1 = ssum g p₁.2) (heq2 : c + ssum g p₂.1 = ssum g p₂.2)
    (hdiff : (p₂.1.card : ℤ) + (p₁.2.card : ℤ) - (p₁.1.card : ℤ) - (p₂.2.card : ℤ) ≤ 1)
    (hne : p₁ ≠ p₂) :
    ¬ Disjoint p₁.1 p₂.2 := by
  intro hdisj
  let d : Fin m → ℤ := fun k =>
    (if k ∈ p₂.1 then 1 else 0) + (if k ∈ p₁.2 then 1 else 0) -
      (if k ∈ p₁.1 then 1 else 0) - (if k ∈ p₂.2 then 1 else 0)
  have hd_ge : ∀ k : Fin m, (-1 : ℤ) ≤ d k := by
    intro k
    by_cases h1 : k ∈ p₁.1
    · have h2 : k ∉ p₂.2 := Finset.disjoint_left.mp hdisj h1
      dsimp [d]; simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
    · dsimp [d]; simp only [h1, ↓reduceIte]; split_ifs <;> omega
  have hd_sum : ∑ k : Fin m, d k ≤ 1 := by
    have hsum : ∑ k : Fin m, d k =
        (p₂.1.card : ℤ) + (p₁.2.card : ℤ) - (p₁.1.card : ℤ) - (p₂.2.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    omega
  have hd_rel : ∑ k : Fin m, d k • diff g k = 0 := by
    have h1 : ∑ k : Fin m, d k • diff g k =
        ssum g p₂.1 + ssum g p₁.2 - ssum g p₁.1 - ssum g p₂.2 := by
      simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, ssum]
    rw [h1]
    have hsub : ssum g p₂.1 + ssum g p₁.2 - ssum g p₁.1 - ssum g p₂.2 =
        (c + ssum g p₂.1 - ssum g p₂.2) - (c + ssum g p₁.1 - ssum g p₁.2) := by abel
    rw [hsub, heq2, heq1, sub_self, sub_self, sub_self]
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel
  have hx_eq : p₁.1 = p₂.1 := by
    ext k
    have hk := hd0 k
    dsimp [d] at hk
    constructor
    · intro hk1
      have h12 : k ∉ p₁.2 := Finset.disjoint_left.mp hd1 hk1
      have h22 : k ∉ p₂.2 := Finset.disjoint_left.mp hdisj hk1
      simp only [hk1, h12, h22, ↓reduceIte] at hk
      by_contra hk2; simp [hk2] at hk
    · intro hk2
      have h22 : k ∉ p₂.2 := Finset.disjoint_left.mp hd2 hk2
      simp only [hk2, h22, ↓reduceIte] at hk
      by_contra hk1; simp only [hk1, ↓reduceIte] at hk; split_ifs at hk <;> omega
  have hy_eq : p₁.2 = p₂.2 := by
    ext k
    have hk := hd0 k
    dsimp [d] at hk
    rw [hx_eq] at hk
    by_cases h1 : k ∈ p₁.2 <;> by_cases h2 : k ∈ p₂.2 <;> simp [h1, h2] at hk ⊢
  exact hne (Prod.ext hx_eq hy_eq)

omit [Fintype G] in
private lemma cd1Pairs_bollobas (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    ∑ p ∈ CD1Pairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤ 1 := by
  let U := Finset.univ.erase i
  refine bollobas_two_families U.card U rfl (CD1Pairs g i) ?_ ?_
  · intro p hp
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    simp only [CD1Pairs, Finset.mem_filter] at hp₁ hp₂
    exact shiftPairs_cross_nonempty g hg (2 • diff g i) hp₁.2.1 hp₂.2.1
      hp₁.2.2.2.2.2 hp₂.2.2.2.2.2 (by omega) hne

omit [Fintype G] in
private lemma a1pPairs_bollobas (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    ∑ p ∈ A1pPairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤ 1 := by
  let U := Finset.univ.erase i
  refine bollobas_two_families U.card U rfl (A1pPairs g i) ?_ ?_
  · intro p hp
    simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    simp only [A1pPairs, Finset.mem_filter] at hp₁ hp₂
    exact shiftPairs_cross_nonempty g hg (3 • diff g i) hp₁.2.1 hp₂.2.1
      hp₁.2.2.2 hp₂.2.2.2 (by omega) hne

omit [Fintype G] in
/-- Generic subcube cardinality bound: if every `S ∈ S_set ⊆ HalfSubsets i` maps via `S ↦ (S \ T, T \ S)`
into a valid disjoint pair set `P_set` on `U = univ.erase i`, then
`|S_set| ≤ ∑ p ∈ P_set, 2 ^ (m - 1 - (p.1.card + p.2.card))`. -/
private lemma card_subsets_le_sum_subcubes (g : Fin (m + 1) → G) (i : Fin m)
    (c : G) (S_set : Finset (Finset (Fin m))) (P_set : Finset (Finset (Fin m) × Finset (Fin m)))
    (hS_sub : S_set ⊆ HalfSubsets i)
    (hP_valid : ∀ p ∈ P_set, p.1 ⊆ Finset.univ.erase i ∧ p.2 ⊆ Finset.univ.erase i ∧ Disjoint p.1 p.2)
    (hmap : ∀ S ∈ S_set, ∃ T ∈ HalfSubsets i, c + ssum g S = ssum g T ∧ (S \ T, T \ S) ∈ P_set) :
    S_set.card ≤ ∑ p ∈ P_set, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  classical
  let U : Finset (Fin m) := Finset.univ.erase i
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  let Target := P_set.sigma fun p => (U \ (p.1 ∪ p.2)).powerset
  have hTarget_card : Target.card = ∑ p ∈ P_set, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨h1, h2, hdisj⟩ := hP_valid p hp
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.union_subset h1 h2),
      Finset.card_union_of_disjoint hdisj, hU_card]
  rw [← hTarget_card]
  let f : Finset (Fin m) → Sigma (fun _ : Finset (Fin m) × Finset (Fin m) => Finset (Fin m)) :=
    fun S =>
      if h : ∃ T ∈ HalfSubsets i, c + ssum g S = ssum g T ∧ (S \ T, T \ S) ∈ P_set then
        let T := Classical.choose h
        ⟨(S \ T, T \ S), S ∩ T⟩
      else ⟨(∅, ∅), ∅⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro S hS
    have hex := hmap S hS
    have hf : f S = ⟨(S \ Classical.choose hex, Classical.choose hex \ S),
        S ∩ Classical.choose hex⟩ := by
      dsimp [f]; simp [hex]
    rw [hf]
    obtain ⟨_, _, hPmem⟩ := Classical.choose_spec hex
    refine Finset.mem_sigma.mpr ⟨hPmem, Finset.mem_powerset.mpr ?_⟩
    intro x hx
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxT : x ∈ Classical.choose hex := (Finset.mem_inter.mp hx).2
    have hiS : i ∉ S := (Finset.mem_filter.mp (hS_sub hS)).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hxS), Finset.mem_univ _⟩, ?_⟩
    simp [hxS, hxT]
  · intro S₁ hS₁ S₂ hS₂ hfeq
    have hex₁ := hmap S₁ hS₁
    have hex₂ := hmap S₂ hS₂
    have hf₁ : f S₁ = ⟨(S₁ \ Classical.choose hex₁, Classical.choose hex₁ \ S₁),
        S₁ ∩ Classical.choose hex₁⟩ := by dsimp [f]; simp [hex₁]
    have hf₂ : f S₂ = ⟨(S₂ \ Classical.choose hex₂, Classical.choose hex₂ \ S₂),
        S₂ ∩ Classical.choose hex₂⟩ := by dsimp [f]; simp [hex₂]
    rw [hf₁, hf₂] at hfeq
    have hp_eq : (S₁ \ Classical.choose hex₁, Classical.choose hex₁ \ S₁) =
        (S₂ \ Classical.choose hex₂, Classical.choose hex₂ \ S₂) := congrArg Sigma.fst hfeq
    have hdiff_eq : S₁ \ Classical.choose hex₁ = S₂ \ Classical.choose hex₂ := congrArg Prod.fst hp_eq
    have hinter_eq : S₁ ∩ Classical.choose hex₁ = S₂ ∩ Classical.choose hex₂ := by
      simpa using eq_of_heq (Sigma.ext_iff.mp hfeq).2
    calc S₁ = (S₁ \ Classical.choose hex₁) ∪ (S₁ ∩ Classical.choose hex₁) :=
          (Finset.sdiff_union_inter S₁ _).symm
      _ = (S₂ \ Classical.choose hex₂) ∪ (S₂ ∩ Classical.choose hex₂) := by
          rw [hdiff_eq, hinter_eq]
      _ = S₂ := Finset.sdiff_union_inter S₂ _

omit [Fintype G] [DecidableEq G] in
private lemma ssum_sdiff_eq (g : Fin (m + 1) → G) (c : G) {S T : Finset (Fin m)}
    (heq : c + ssum g S = ssum g T) :
    c + ssum g (S \ T) = ssum g (T \ S) := by
  have hd1 : Disjoint (S \ T) (S ∩ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hd2 : Disjoint (T \ S) (S ∩ T) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hS : ssum g S = ssum g (S \ T) + ssum g (S ∩ T) := by
    unfold ssum
    rw [← Finset.sum_union hd1, Finset.sdiff_union_inter]
  have hT : ssum g T = ssum g (T \ S) + ssum g (S ∩ T) := by
    unfold ssum
    rw [← Finset.sum_union hd2, Finset.inter_comm S T, Finset.sdiff_union_inter]
  rw [hS, hT] at heq
  have h1 : (c + ssum g (S \ T)) + ssum g (S ∩ T) = ssum g (T \ S) + ssum g (S ∩ T) := by
    rw [add_assoc]; exact heq
  exact add_right_cancel h1

omit [Fintype G] in
private lemma card_cd1_le_sum_subcubes (g : Fin (m + 1) → G) (_hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) :
    (CD1Subsets g i).card ≤ ∑ p ∈ CD1Pairs g i, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  refine card_subsets_le_sum_subcubes g i (2 • diff g i) (CD1Subsets g i) (CD1Pairs g i) ?_ ?_ ?_
  · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  · intro p hp
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  · intro S hS
    have hT_ex : ∃ T ∈ HalfSubsets i, 2 • diff g i + ssum g S = ssum g T ∧
        T.card ≤ S.card ∧ S.card ≤ T.card + 1 := by
      rcases Finset.mem_union.mp hS with hSame | hD1
      · have hlay := (Finset.mem_filter.mp hSame).2
        rw [HalfLayer, Finset.mem_image] at hlay
        obtain ⟨T, hT, hTeq⟩ := hlay
        have hTc : T.card = S.card := (Finset.mem_filter.mp hT).2
        exact ⟨T, (Finset.mem_filter.mp hT).1, hTeq.symm, by omega, by omega⟩
      · obtain ⟨_, T, hThalf, hTeq, hC⟩ := Finset.mem_filter.mp hD1
        exact ⟨T, hThalf, hTeq, by omega, by omega⟩
    obtain ⟨T, hThalf, hTeq, hle1, hle2⟩ := hT_ex
    refine ⟨T, hThalf, hTeq, ?_⟩
    have hShalf : S ∈ HalfSubsets i :=
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) hS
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
      have : 2 • diff g i + ssum g S = 0 + ssum g S := by simpa using hTeq
      exact h2a (add_right_cancel this)
    have h1le : 1 ≤ (S \ T).card := by
      by_contra h0
      have hST0 : S \ T = ∅ := Finset.card_eq_zero.mp (by omega)
      have hTS0 : (T \ S).card = 0 := by omega
      have hTS_emp : T \ S = ∅ := Finset.card_eq_zero.mp hTS0
      exact hST_ne (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hST0)
        (Finset.sdiff_eq_empty_iff_subset.mp hTS_emp))
    simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hS_subU, hT_subU⟩,
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
      h1le, by omega, by omega, ssum_sdiff_eq g (2 • diff g i) hTeq⟩

omit [Fintype G] in
private lemma card_a1p_le_sum_subcubes (g : Fin (m + 1) → G) (i : Fin m) :
    (A1pSubsets g i).card ≤ ∑ p ∈ A1pPairs g i, 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
  refine card_subsets_le_sum_subcubes g i (3 • diff g i) (A1pSubsets g i) (A1pPairs g i)
    (Finset.filter_subset _ _) ?_ ?_
  · intro p hp
    simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2.1⟩
  · intro S hS
    obtain ⟨hShalf, _, T, hThalf, hTeq, hC⟩ := Finset.mem_filter.mp hS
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
    simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
    exact ⟨⟨hS_subU, hT_subU⟩,
      Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1,
      by omega, ssum_sdiff_eq g (3 • diff g i) hTeq⟩

omit [Fintype G] in
/-- Helper converting a pair's subcube size `2^(m - 1 - (a+b))` into `(2^(m-1) : ℝ) / 2^(a+b)`. -/
private lemma subcube_cast_eq {m a b : ℕ} (hle : a + b ≤ m - 1) :
    ((2 ^ (m - 1 - (a + b)) : ℕ) : ℝ) = ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (a + b) : ℕ) : ℝ) := by
  have hpow : 2 ^ (m - 1 - (a + b)) * 2 ^ (a + b) = 2 ^ (m - 1) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  have hpos : ((2 ^ (a + b) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hpos]
  exact_mod_cast hpow

omit [Fintype G] in
/-- If every pair in `CD1Pairs g i` has `|A| + |B| ≥ 3`, then `8 * |CD1| ≤ 3 * 2^(m-1)`. -/
private lemma card_cd1_le_three_eighths (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ CD1Pairs g i, 3 ≤ p.1.card + p.2.card) :
    8 * (CD1Subsets g i).card ≤ 3 * 2 ^ (m - 1) := by
  have hsum_nat := card_cd1_le_sum_subcubes g hg i h2a
  have hbol := cd1Pairs_bollobas g hg i
  have hR : (8 : ℝ) * ((CD1Subsets g i).card : ℝ) ≤ (3 : ℝ) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have h1 : ((CD1Subsets g i).card : ℝ) ≤
        ∑ p ∈ CD1Pairs g i, ((2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ∑ p ∈ CD1Pairs g i, ((2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((3 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ∑ p ∈ CD1Pairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := hp
      simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp'
      have hleU : p.1.card + p.2.card ≤ m - 1 := by
        have hU : (Finset.univ.erase i).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [← hU, ← Finset.card_union_of_disjoint hp'.2.1]
        exact Finset.card_le_card (Finset.union_subset hp'.1.1 hp'.1.2)
      rw [subcube_cast_eq hleU]
      have hbin : 8 * Nat.choose (p.1.card + p.2.card) p.1.card ≤ 3 * 2 ^ (p.1.card + p.2.card) :=
        eight_mul_choose_le_three_mul_two_pow _ (hge3 p hp) p.1.card
      have hbinR : (8 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (3 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by exact_mod_cast hbin
      have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
      have h2_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
      have hpow_nn : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
      have hfrac : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((3 : ℝ) / 8) * ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
        have h38 : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
            (3 : ℝ) / (8 * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
          (div_le_div_iff₀ h2_pos (by positivity)).mpr (by linarith)
        have heq : (3 : ℝ) / (8 * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) =
            ((3 : ℝ) / 8) * ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
        linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((3 : ℝ) / 8) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac hpow_nn
        _ = (3 : ℝ) / 8 * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
    have h3 : ((3 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) *
        ∑ p ∈ CD1Pairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
        ((3 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 8) * ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  exact_mod_cast hR

omit [Fintype G] in
/-- If every pair in `CD1Pairs g i` has `|A| + |B| ≥ 4` and at most `3` pairs have type `(2, 2)`,
then `32 * |CD1| ≤ 11 * 2^(m-1)`. -/
private lemma card_cd1_le_eleven_thirtyseconds (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0)
    (hge4 : ∀ p ∈ CD1Pairs g i, 4 ≤ p.1.card + p.2.card)
    (h22 : (CD1Pairs22 g i).card ≤ 3) :
    32 * (CD1Subsets g i).card ≤ 11 * 2 ^ (m - 1) := by
  have hsum_nat := card_cd1_le_sum_subcubes g hg i h2a
  have hbol := cd1Pairs_bollobas g hg i
  have hR : (32 : ℝ) * ((CD1Subsets g i).card : ℝ) ≤ (11 : ℝ) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have h1 : ((CD1Subsets g i).card : ℝ) ≤
        ∑ p ∈ CD1Pairs g i, ((2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ∑ p ∈ CD1Pairs g i, ((2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ∑ p ∈ CD1Pairs g i,
          (((5 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) +
           (if p ∈ CD1Pairs22 g i then ((1 : ℝ) / 96) * ((2 ^ (m - 1) : ℕ) : ℝ) else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := hp
      simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp'
      have hleU : p.1.card + p.2.card ≤ m - 1 := by
        have hU : (Finset.univ.erase i).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [← hU, ← Finset.card_union_of_disjoint hp'.2.1]
        exact Finset.card_le_card (Finset.union_subset hp'.1.1 hp'.1.2)
      rw [subcube_cast_eq hleU]
      by_cases h22p : p ∈ CD1Pairs22 g i
      · simp only [h22p, ↓reduceIte]
        have hc := (Finset.mem_filter.mp h22p).2
        rw [hc.1, hc.2]
        have hch6 : Nat.choose (2 + 2) 2 = 6 := by decide
        rw [hch6]
        norm_num
        linarith
      · simp only [h22p, ↓reduceIte, add_zero]
        have hge5 : 5 ≤ p.1.card + p.2.card := by
          have h4 := hge4 p hp
          by_contra hlt
          apply h22p
          refine Finset.mem_filter.mpr ⟨hp, ?_, ?_⟩ <;> omega
        have hbin : 16 * Nat.choose (p.1.card + p.2.card) p.1.card ≤ 5 * 2 ^ (p.1.card + p.2.card) :=
          sixteen_mul_choose_le_five_mul_two_pow _ hge5 p.1.card
        have hbinR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
            (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by exact_mod_cast hbin
        have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
        have h2_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
        have hpow_nn : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
        have hfrac : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
            ((5 : ℝ) / 16) * ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
          have h516 : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
              (5 : ℝ) / (16 * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
            (div_le_div_iff₀ h2_pos (by positivity)).mpr (by linarith)
          have heq : (5 : ℝ) / (16 * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) =
              ((5 : ℝ) / 16) * ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
          linarith
        calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
            = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
          _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 16) *
              ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_left hfrac hpow_nn
          _ = (5 : ℝ) / 16 * ((2 ^ (m - 1) : ℕ) : ℝ) *
              ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
    have hsub22 : CD1Pairs22 g i ⊆ CD1Pairs g i := Finset.filter_subset _ _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub22,
      Finset.sum_const, nsmul_eq_mul] at h2
    have h22R : ((CD1Pairs22 g i).card : ℝ) ≤ 3 := by exact_mod_cast h22
    have hpow_nn : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
    have h3 : (5 : ℝ) / 16 * ((2 ^ (m - 1) : ℕ) : ℝ) *
        ∑ p ∈ CD1Pairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
        (5 : ℝ) / 16 * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ (5 : ℝ) / 16 * ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
      nlinarith
    have h4 : ((CD1Pairs22 g i).card : ℝ) * ((1 : ℝ) / 96 * ((2 ^ (m - 1) : ℕ) : ℝ)) ≤
        3 * ((1 : ℝ) / 96 * ((2 ^ (m - 1) : ℕ) : ℝ)) := by
      nlinarith
    linarith
  exact_mod_cast hR

omit [Fintype G] in
/-- If every pair in `A1pPairs g i` has `|A| + |B| ≥ 5`, then `16 * |A1p| ≤ 5 * 2^(m-1)`. -/
private lemma card_a1p_le_five_sixteenths (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hge5 : ∀ p ∈ A1pPairs g i, 5 ≤ p.1.card + p.2.card) :
    16 * (A1pSubsets g i).card ≤ 5 * 2 ^ (m - 1) := by
  have hsum_nat := card_a1p_le_sum_subcubes g i
  have hbol := a1pPairs_bollobas g hg i
  have hR : (16 : ℝ) * ((A1pSubsets g i).card : ℝ) ≤ (5 : ℝ) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have h1 : ((A1pSubsets g i).card : ℝ) ≤
        ∑ p ∈ A1pPairs g i, ((2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_nat
    have h2 : ∑ p ∈ A1pPairs g i, ((2 ^ (m - 1 - (p.1.card + p.2.card)) : ℕ) : ℝ) ≤
        ((5 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
          ∑ p ∈ A1pPairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp' := hp
      simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp'
      have hleU : p.1.card + p.2.card ≤ m - 1 := by
        have hU : (Finset.univ.erase i).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
        rw [← hU, ← Finset.card_union_of_disjoint hp'.2.1]
        exact Finset.card_le_card (Finset.union_subset hp'.1.1 hp'.1.2)
      rw [subcube_cast_eq hleU]
      have hbin : 16 * Nat.choose (p.1.card + p.2.card) p.1.card ≤ 5 * 2 ^ (p.1.card + p.2.card) :=
        sixteen_mul_choose_le_five_mul_two_pow _ (hge5 p hp) p.1.card
      have hbinR : (16 : ℝ) * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
          (5 : ℝ) * ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by exact_mod_cast hbin
      have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
      have h2_pos : (0 : ℝ) < ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) := by positivity
      have hpow_nn : (0 : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
      have hfrac : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
          ((5 : ℝ) / 16) * ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
        have h516 : (1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ) ≤
            (5 : ℝ) / (16 * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
          (div_le_div_iff₀ h2_pos (by positivity)).mpr (by linarith)
        have heq : (5 : ℝ) / (16 * ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) =
            ((5 : ℝ) / 16) * ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
        linarith
      calc ((2 ^ (m - 1) : ℕ) : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)
          = ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (p.1.card + p.2.card) : ℕ) : ℝ)) := by ring
        _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * (((5 : ℝ) / 16) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left hfrac hpow_nn
        _ = (5 : ℝ) / 16 * ((2 ^ (m - 1) : ℕ) : ℝ) *
            ((1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by ring
    have h3 : ((5 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) *
        ∑ p ∈ A1pPairs g i, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤
        ((5 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) := by
      have hnn : (0 : ℝ) ≤ ((5 : ℝ) / 16) * ((2 ^ (m - 1) : ℕ) : ℝ) := by positivity
      nlinarith
    linarith
  exact_mod_cast hR

/-! ### Section 3: Universal `Q_00 ⊆ Age2` Forcing and Small-Pair Cases -/

omit [Fintype G] in
/-- **Universal `Q_00 ⊆ Age2` Forcing for `CD1Pairs`**:
Every `(A, B) ∈ CD1Pairs g i` forces every `S ∈ HalfSubsets i` disjoint from `A ∪ B` into
`Age2Subsets g i`, hence `2^(m - 1 - (|A| + |B|)) ≤ |Age2Subsets g i|`. -/
private lemma card_age2_ge_of_cd1_pair (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p : Finset (Fin m) × Finset (Fin m)} (hp : p ∈ CD1Pairs g i) :
    2 ^ (m - 1 - (p.1.card + p.2.card)) ≤ (Age2Subsets g i).card := by
  classical
  simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
  obtain ⟨⟨hA_sub, hB_sub⟩, hAB_disj, hA_pos, _, hA_le_B1, heqAB⟩ := hp
  let U : Finset (Fin m) := Finset.univ.erase i
  let Q00 : Finset (Finset (Fin m)) := (U \ (p.1 ∪ p.2)).powerset
  have hQ_card : Q00.card = 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
    have hU : U.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.union_subset hA_sub hB_sub),
      Finset.card_union_of_disjoint hAB_disj, hU]
  rw [← hQ_card]
  refine Finset.card_le_card fun S hS => ?_
  have hS_sub : S ⊆ U \ (p.1 ∪ p.2) := Finset.mem_powerset.mp hS
  have hiS : i ∉ S := fun hi => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hS_sub hi)).1).1 rfl
  have hShalf : S ∈ HalfSubsets i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
  have hSA : Disjoint S p.1 := Finset.disjoint_left.mpr fun x hxS hxA =>
    (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_left _ hxA)
  have hSB : Disjoint S p.2 := Finset.disjoint_left.mpr fun x hxS hxB =>
    (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_right _ hxB)
  have hiA : i ∉ p.1 := fun hi => (Finset.mem_erase.mp (hA_sub hi)).1 rfl
  have hiB : i ∉ p.2 := fun hi => (Finset.mem_erase.mp (hB_sub hi)).1 rfl
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < p.1.card)
  let SP : Finset (Fin m) := S ∪ p.2
  have hSP_card : SP.card = S.card + p.2.card := Finset.card_union_of_disjoint hSB
  have hSP_sum : ssum g SP = ssum g S + ssum g p.2 := by
    dsimp [SP]; unfold ssum; exact Finset.sum_union hSB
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
      rw [h1, hSP_sum, hTeq, ← heqAB]; abel
    have h0 := no_valid_relation g hg d hd_ge hd_sum hd_rel a₀
    have ha₀_notSP : a₀ ∉ SP := by
      intro hmem'
      rcases Finset.mem_union.mp hmem' with h1 | h2
      · exact Finset.disjoint_left.mp hSA h1 ha₀
      · exact Finset.disjoint_left.mp hAB_disj ha₀ h2
    dsimp [d] at h0
    simp only [ha₀, ha₀_notSP, ↓reduceIte] at h0
    split_ifs at h0 <;> omega
  -- (2) `3 • a_i + Φ(S) ∉ SigmaSet g`
  have hnot3 : 3 • diff g i + ssum g S ∉ SigmaSet g := by
    intro hmem
    have hH := three_smul_add_mem_halfCube_of_exit g i hnot2 hmem
    rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
    have hstep : ssum g S + (2 + 1) • diff g i = ssum g T := by
      rw [show (2 + 1 : ℕ) = 3 by rfl, add_comm, ← hTeq]
    have hdrop := multi_step_level_drop g hg i (L := 2) (by omega) hstep
    let SB : Finset (Fin m) := insert i SP
    have hiSB : i ∉ SP := by dsimp [SP]; simp [hiS, hiB]
    let d : Fin m → ℤ := fun k =>
      (if k ∈ T then 1 else 0) + (if k ∈ p.1 then 1 else 0) - (if k ∈ SB then 1 else 0)
    have hd_ge : ∀ k, (-1 : ℤ) ≤ d k := fun k => by dsimp [d]; split_ifs <;> omega
    have hd_sum : ∑ k, d k ≤ 1 := by
      have h1 : ∑ k, d k = (T.card : ℤ) + (p.1.card : ℤ) - (SB.card : ℤ) := by
        simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hcard : SB.card = S.card + p.2.card + 1 := by
        dsimp [SB]; rw [Finset.card_insert_of_notMem hiSB, hSP_card]
      omega
    have hd_rel : ∑ k, d k • diff g k = 0 := by
      have h1 : ∑ k, d k • diff g k = ssum g T + ssum g p.1 - ssum g SB := by
        simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, ssum]
      have hSB_sum : ssum g SB = diff g i + (ssum g S + ssum g p.2) := by
        dsimp [SB]; unfold ssum; rw [Finset.sum_insert hiSB]; exact congrArg (diff g i + ·) hSP_sum
      have h3 : 3 • diff g i = diff g i + 2 • diff g i := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      rw [h1, hSB_sum, hTeq, h3, ← heqAB]; abel
    have h0 := no_valid_relation g hg d hd_ge hd_sum hd_rel a₀
    have ha₀_notSB : a₀ ∉ SB := by
      dsimp [SB, SP]; simp only [Finset.mem_insert, Finset.mem_union]
      rintro (rfl | h1 | h2)
      · exact hiA ha₀
      · exact Finset.disjoint_left.mp hSA h1 ha₀
      · exact Finset.disjoint_left.mp hAB_disj ha₀ h2
    dsimp [d] at h0
    simp only [ha₀, ha₀_notSB, ↓reduceIte] at h0
    split_ifs at h0 <;> omega
  exact Finset.mem_filter.mpr ⟨hShalf, hnot2, hnot3⟩

omit [Fintype G] in
/-- **Universal `Q_00 ⊆ Age2` Forcing for `A1pPairs`**:
Every `(A, B) ∈ A1pPairs g i` with `1 ≤ |A|` forces every `S ∈ HalfSubsets i` disjoint from
`A ∪ B` into `Age2Subsets g i`, hence `2^(m - 1 - (|A| + |B|)) ≤ |Age2Subsets g i|`. -/
private lemma card_age2_ge_of_a1p_pair (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p : Finset (Fin m) × Finset (Fin m)} (hp : p ∈ A1pPairs g i) (hA_pos : 1 ≤ p.1.card) :
    2 ^ (m - 1 - (p.1.card + p.2.card)) ≤ (Age2Subsets g i).card := by
  classical
  simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
  obtain ⟨⟨hA_sub, hB_sub⟩, hAB_disj, hB_card, heqAB⟩ := hp
  let U : Finset (Fin m) := Finset.univ.erase i
  let Q00 : Finset (Finset (Fin m)) := (U \ (p.1 ∪ p.2)).powerset
  have hQ_card : Q00.card = 2 ^ (m - 1 - (p.1.card + p.2.card)) := by
    have hU : U.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.card_powerset, Finset.card_sdiff_of_subset (Finset.union_subset hA_sub hB_sub),
      Finset.card_union_of_disjoint hAB_disj, hU]
  rw [← hQ_card]
  refine Finset.card_le_card fun S hS => ?_
  have hS_sub : S ⊆ U \ (p.1 ∪ p.2) := Finset.mem_powerset.mp hS
  have hiS : i ∉ S := fun hi => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hS_sub hi)).1).1 rfl
  have hShalf : S ∈ HalfSubsets i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
  have hSA : Disjoint S p.1 := Finset.disjoint_left.mpr fun x hxS hxA =>
    (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_left _ hxA)
  have hSB : Disjoint S p.2 := Finset.disjoint_left.mpr fun x hxS hxB =>
    (Finset.mem_sdiff.mp (hS_sub hxS)).2 (Finset.mem_union_right _ hxB)
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < p.1.card)
  let SP : Finset (Fin m) := S ∪ p.2
  have hSP_card : SP.card = S.card + p.2.card := Finset.card_union_of_disjoint hSB
  have hSP_sum : ssum g SP = ssum g S + ssum g p.2 := by
    dsimp [SP]; unfold ssum; exact Finset.sum_union hSB
  have ha₀_notSP : a₀ ∉ SP := by
    intro hmem'
    rcases Finset.mem_union.mp hmem' with h1 | h2
    · exact Finset.disjoint_left.mp hSA h1 ha₀
    · exact Finset.disjoint_left.mp hAB_disj ha₀ h2
  -- (1) `2 • a_i + Φ(S) ∉ SigmaSet g`
  have hnot2 : 2 • diff g i + ssum g S ∉ SigmaSet g := by
    intro hmem
    have hH := (two_smul_add_mem_sigma_iff_halfCube g hg i hShalf).mp hmem
    rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hTle : T.card ≤ S.card := level_drop g hg i hiS hiT hTeq.symm
    let Ti : Finset (Fin m) := insert i T
    let d : Fin m → ℤ := fun k =>
      (if k ∈ Ti then 1 else 0) + (if k ∈ p.1 then 1 else 0) - (if k ∈ SP then 1 else 0)
    have hd_ge : ∀ k, (-1 : ℤ) ≤ d k := fun k => by dsimp [d]; split_ifs <;> omega
    have hd_sum : ∑ k, d k ≤ 1 := by
      have h1 : ∑ k, d k = (Ti.card : ℤ) + (p.1.card : ℤ) - (SP.card : ℤ) := by
        simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hcardTi : Ti.card = T.card + 1 := Finset.card_insert_of_notMem hiT
      omega
    have hd_rel : ∑ k, d k • diff g k = 0 := by
      have h1 : ∑ k, d k • diff g k = ssum g Ti + ssum g p.1 - ssum g SP := by
        simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, ssum]
      have hTi_sum : ssum g Ti = diff g i + ssum g T := by
        dsimp [Ti]; unfold ssum; exact Finset.sum_insert hiT
      have h3 : 3 • diff g i = diff g i + 2 • diff g i := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      rw [h1, hTi_sum, hSP_sum, hTeq, ← heqAB, h3]; abel
    have h0 := no_valid_relation g hg d hd_ge hd_sum hd_rel a₀
    dsimp [d] at h0
    simp only [ha₀, ha₀_notSP, ↓reduceIte] at h0
    split_ifs at h0 <;> omega
  -- (2) `3 • a_i + Φ(S) ∉ SigmaSet g`
  have hnot3 : 3 • diff g i + ssum g S ∉ SigmaSet g := by
    intro hmem
    have hH := three_smul_add_mem_halfCube_of_exit g i hnot2 hmem
    rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
    have hstep : ssum g S + (2 + 1) • diff g i = ssum g T := by
      rw [show (2 + 1 : ℕ) = 3 by rfl, add_comm, ← hTeq]
    have hdrop := multi_step_level_drop g hg i (L := 2) (by omega) hstep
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
      rw [h1, hSP_sum, hTeq, ← heqAB]; abel
    have h0 := no_valid_relation g hg d hd_ge hd_sum hd_rel a₀
    dsimp [d] at h0
    simp only [ha₀, ha₀_notSP, ↓reduceIte] at h0
    split_ifs at h0 <;> omega
  exact Finset.mem_filter.mpr ⟨hShalf, hnot2, hnot3⟩

/-- If `∃ u ≠ i, 3 • diff g i = diff g u`, then `2^(m - 2) ≤ |G| - 2^m`. -/
private lemma excess_ge_of_three_smul_eq_diff (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {u : Fin m} (hui : u ≠ i) (h3 : 3 • diff g i = diff g u) :
    2 ^ (m - 2) ≤ Fintype.card G - 2 ^ m := by
  classical
  let Q : Finset (Finset (Fin m)) := ((Finset.univ.erase i).erase u).powerset
  have hQ_card : Q.card = 2 ^ (m - 2) := by
    have hu_mem : u ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hui, Finset.mem_univ _⟩
    rw [Finset.card_powerset, Finset.card_erase_of_mem hu_mem,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rfl
  have hQ_sub : Q ⊆ ExitSubsets g i := by
    intro S hS
    have hSub := Finset.mem_powerset.mp hS
    have hiS : i ∉ S := fun hi =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hSub hi)).2).1 rfl
    have huS : u ∉ S := fun hu => (Finset.mem_erase.mp (hSub hu)).1 rfl
    have hShalf : S ∈ HalfSubsets i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩
    refine Finset.mem_filter.mpr ⟨hShalf, fun hH => ?_⟩
    rcases Finset.mem_image.mp hH with ⟨T, hThalf, hTeq⟩
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hEq_ins : ssum g (insert i T) = ssum g (insert u S) := by
      unfold ssum
      rw [Finset.sum_insert hiT, Finset.sum_insert huS, ← h3]
      have h3' : 3 • diff g i = diff g i + 2 • diff g i := by
        rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
      have hT' : ∑ x ∈ T, diff g x = 2 • diff g i + ∑ x ∈ S, diff g x := hTeq
      rw [hT', h3']; abel
    have heqSet := ssum_injective g hg hEq_ins
    have : i ∈ insert u S := heqSet ▸ Finset.mem_insert_self i T
    rcases Finset.mem_insert.mp this with rfl | hmemS
    · exact hui rfl
    · exact hiS hmemS
  have hEx_le : (ExitSubsets g i).card ≤ Fintype.card G - 2 ^ m := by
    have h2 := disjoint_holes_le_excess g hg i
    have h3' := card_exitSubsets_eq g hg i
    omega
  calc 2 ^ (m - 2) = Q.card := hQ_card.symm
    _ ≤ (ExitSubsets g i).card := Finset.card_le_card hQ_sub
    _ ≤ Fintype.card G - 2 ^ m := hEx_le

/-! ### Section 4: Order-4 Bonus (`3/2`) and Kernel-Verified No-4-Clique `(2, 2)` Lemma -/

/-- **Order-4 Bonus Theorem**: if `2 • diff g i ≠ 0` and `4 • diff g i = 0`, then
`3 * 2^m ≤ 2 * |G|` (attaining the sharp abelian ceiling `(3/2) · 2^(n-1)`). -/
theorem four_smul_eq_zero_three_halves_gap (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (h2a : 2 • diff g i ≠ 0) (h4a : 4 • diff g i = 0) :
    3 * 2 ^ m ≤ 2 * Fintype.card G := by
  classical
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hcard_ge := card_ge_two_pow g hg
  -- Every `S ∈ HalfSubsets i` with `2a + Φ(S) = Φ(T)` has `|T| = |S|` (since `2a + Φ(T) = Φ(S)`).
  have hD1_zero : (D1Subsets g i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hShalf, T, hThalf, hTeq, hC⟩ := Finset.mem_filter.mp hS
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hrev : 2 • diff g i + ssum g T = ssum g S := by
      calc 2 • diff g i + ssum g T = 2 • diff g i + (2 • diff g i + ssum g S) := by rw [← hTeq]
        _ = 4 • diff g i + ssum g S := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, add_assoc]
        _ = ssum g S := by rw [h4a, zero_add]
    have hSle : S.card ≤ T.card := level_drop g hg i hiT hiS hrev
    omega
  have hD2_zero : (D2Subsets g i).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro S hS
    obtain ⟨hShalf, T, hThalf, hTeq, hC⟩ := Finset.mem_filter.mp hS
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hrev : 2 • diff g i + ssum g T = ssum g S := by
      calc 2 • diff g i + ssum g T = 2 • diff g i + (2 • diff g i + ssum g S) := by rw [← hTeq]
        _ = 4 • diff g i + ssum g S := by
              rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul, add_assoc]
        _ = ssum g S := by rw [h4a, zero_add]
    have hSle : S.card ≤ T.card := level_drop g hg i hiT hiS hrev
    omega
  -- Every exit `S ∈ ExitSubsets g i` is in `Age2Subsets g i` (since `(3a + Φ(S)) + a = Φ(S) ∈ H0`).
  have hEx_sub : ExitSubsets g i ⊆ Age2Subsets g i := by
    intro S hS
    have hShalf := (Finset.mem_filter.mp hS).1
    have hiS : i ∉ S := (Finset.mem_filter.mp hShalf).2
    have hnot2 : 2 • diff g i + ssum g S ∉ SigmaSet g := fun h =>
      (Finset.mem_filter.mp hS).2 ((two_smul_add_mem_sigma_iff_halfCube g hg i hShalf).mp h)
    refine Finset.mem_filter.mpr ⟨hShalf, hnot2, fun hmem3 => ?_⟩
    have hH3 := three_smul_add_mem_halfCube_of_exit g i hnot2 hmem3
    rcases Finset.mem_image.mp hH3 with ⟨T, hThalf, hTeq⟩
    have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
    have hEq : ssum g (insert i T) = ssum g S := by
      unfold ssum; rw [Finset.sum_insert hiT]
      have hT' : ∑ x ∈ T, diff g x = 3 • diff g i + ssum g S := hTeq
      rw [hT']
      calc diff g i + (3 • diff g i + ssum g S)
          = 4 • diff g i + ssum g S := by
              rw [show (4 : ℕ) = 1 + 3 by rfl, add_nsmul, one_nsmul, add_assoc]
        _ = ssum g S := by rw [h4a, zero_add]
    exact hiS (ssum_injective g hg hEq ▸ Finset.mem_insert_self i T)
  have hSame_le : 2 * (SameLayerSubsets g i).card ≤ 2 ^ (m - 1) := by
    by_cases hm2 : 2 ≤ m
    · have hbol := card_sameLayer_le_quarter_pow hm2 g hg i h2a
      have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
        have : m - 1 = (m - 2) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      omega
    · have hm_eq1 : m = 1 := by omega
      subst hm_eq1
      have h0 : (SameLayerSubsets g i).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro S hS
        have hlay := (Finset.mem_filter.mp hS).2
        rw [HalfLayer, Finset.mem_image] at hlay
        obtain ⟨T, hT, hTeq⟩ := hlay
        have hiS : i ∉ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
        have hiT : i ∉ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
        have hSeq : S = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; exact hiS ((Subsingleton.elim x i) ▸ hx)
        have hTeq' : T = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; exact hiT ((Subsingleton.elim x i) ▸ hx)
        rw [hSeq, hTeq'] at hTeq
        exact h2a (by simpa [ssum] using hTeq.symm)
      omega
  have hpart := five_way_partition_card g hg i
  have hcd := card_cd1_eq g hg i
  have hex := card_exitSubsets_eq g hg i
  have hAge2_ge : (ExitSubsets g i).card ≤ (Age2Subsets g i).card := Finset.card_le_card hEx_sub
  have hdisj := disjoint_holes_le_excess g hg i
  omega

/-! #### Kernel-Verified Finite Check on `Fin 6` for No 4-Clique of `(2, 2)` Pairs -/

private abbrev P22_6 := (Fin 6 × Fin 6) × (Fin 6 × Fin 6)

private def pairs2_fin6 : List (Fin 6 × Fin 6) :=
  (List.finRange 6).flatMap fun a =>
    ((List.finRange 6).filter (fun b => decide (a < b))).map fun b => (a, b)

private def allPairs6 : List P22_6 :=
  pairs2_fin6.flatMap fun A =>
    (pairs2_fin6.filter fun B =>
      decide (A.1 ≠ B.1 ∧ A.1 ≠ B.2 ∧ A.2 ≠ B.1 ∧ A.2 ≠ B.2)).map fun B => (A, B)

private def hits6 (A B : Fin 6 × Fin 6) : Bool :=
  A.1 == B.1 || A.1 == B.2 || A.2 == B.1 || A.2 == B.2

private def inPair6 (x : Fin 6) (P : Fin 6 × Fin 6) : Bool :=
  x == P.1 || x == P.2

private def pairDiff6 (p1 p2 : P22_6) (x : Fin 6) : Int :=
  (if inPair6 x p1.2 then 1 else 0) + (if inPair6 x p2.1 then 1 else 0) -
    (if inPair6 x p2.2 then 1 else 0) - (if inPair6 x p1.1 then 1 else 0)

private def no2tors6 (p1 p2 : P22_6) : Bool :=
  let vals := (List.finRange 6).map (pairDiff6 p1 p2)
  let pos2 := vals.countP (fun v => v == 2)
  let neg2 := vals.countP (fun v => v == -2)
  let other := vals.countP (fun v => v != 0 && v != 2 && v != -2)
  !(pos2 == 1 && neg2 == 1 && other == 0)

private def compat6 (p1 p2 : P22_6) : Bool :=
  p1 != p2 && !(p1.1 == p2.2 && p1.2 == p2.1) &&
    hits6 p1.1 p2.2 && hits6 p1.2 p2.1 && no2tors6 p1 p2

private def signVec6 (p0 p1 p2 p3 : P22_6) (s0 s1 s2 s3 : Int) (x : Fin 6) : Int :=
  s0 * ((if inPair6 x p0.2 then 1 else 0) - (if inPair6 x p0.1 then 1 else 0)) +
  s1 * ((if inPair6 x p1.2 then 1 else 0) - (if inPair6 x p1.1 then 1 else 0)) +
  s2 * ((if inPair6 x p2.2 then 1 else 0) - (if inPair6 x p2.1 then 1 else 0)) +
  s3 * ((if inPair6 x p3.2 then 1 else 0) - (if inPair6 x p3.1 then 1 else 0))

private def isViol6 (p0 p1 p2 p3 : P22_6) (s0 s1 s2 s3 : Int) : Bool :=
  (List.finRange 6).any (fun x => signVec6 p0 p1 p2 p3 s0 s1 s2 s3 x != 0) &&
  (List.finRange 6).all (fun x => decide (-1 ≤ signVec6 p0 p1 p2 p3 s0 s1 s2 s3 x))

private def signPatterns : List (Int × Int × Int × Int) :=
  [(1, 1, -1, -1), (-1, -1, 1, 1), (1, -1, 1, -1), (-1, 1, -1, 1), (1, -1, -1, 1), (-1, 1, 1, -1)]

private def hasValidViol6 (p0 p1 p2 p3 : P22_6) : Bool :=
  signPatterns.any fun (s0, s1, s2, s3) => isViol6 p0 p1 p2 p3 s0 s1 s2 s3

private def p0_6 : P22_6 := ((0, 1), (2, 3))

private def cands6 : List P22_6 := allPairs6.filter (compat6 p0_6)

private def checkAll4Cliques6 : Bool :=
  cands6.all fun p1 =>
    cands6.all fun p2 =>
      if compat6 p1 p2 then
        cands6.all fun p3 =>
          if compat6 p1 p3 && compat6 p2 p3 then hasValidViol6 p0_6 p1 p2 p3 else true
      else true

private lemma mem_allPairs6_of_valid (a1 a2 b1 b2 : Fin 6)
    (ha : a1 < a2) (hb : b1 < b2)
    (h1 : a1 ≠ b1) (h2 : a1 ≠ b2) (h3 : a2 ≠ b1) (h4 : a2 ≠ b2) :
    ((a1, a2), (b1, b2)) ∈ allPairs6 := by
  revert a1 a2 b1 b2 ha hb h1 h2 h3 h4; decide

private lemma checkAll4Cliques6_true : checkAll4Cliques6 = true := by decide

private lemma fin6_four_clique_has_viol (p1 p2 p3 : P22_6)
    (h1 : p1 ∈ allPairs6) (h2 : p2 ∈ allPairs6) (h3 : p3 ∈ allPairs6)
    (hc01 : compat6 p0_6 p1 = true) (hc02 : compat6 p0_6 p2 = true) (hc03 : compat6 p0_6 p3 = true)
    (hc12 : compat6 p1 p2 = true) (hc13 : compat6 p1 p3 = true) (hc23 : compat6 p2 p3 = true) :
    hasValidViol6 p0_6 p1 p2 p3 = true := by
  have hm1 : p1 ∈ cands6 := List.mem_filter.mpr ⟨h1, hc01⟩
  have hm2 : p2 ∈ cands6 := List.mem_filter.mpr ⟨h2, hc02⟩
  have hm3 : p3 ∈ cands6 := List.mem_filter.mpr ⟨h3, hc03⟩
  have hA := List.all_eq_true.mp checkAll4Cliques6_true p1 hm1
  have hB := List.all_eq_true.mp hA p2 hm2
  simp only [hc12, ↓reduceIte] at hB
  have hC := List.all_eq_true.mp hB p3 hm3
  rw [hc13, hc23] at hC
  simpa using hC

omit [Fintype G] in
/-- For any two distinct pairs in `CD1Pairs22 g i` (with `NoTwoTorsionDiff g`),
either `p₁.1 ∩ p₂.1 = ∅` or `p₁.2 ∩ p₂.2 = ∅`. -/
private lemma cd1Pairs22_disjoint_left_or_right (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    {p₁ p₂ : Finset (Fin m) × Finset (Fin m)}
    (hp₁ : p₁ ∈ CD1Pairs22 g i) (hp₂ : p₂ ∈ CD1Pairs22 g i) (hne : p₁ ≠ p₂) :
    Disjoint p₁.1 p₂.1 ∨ Disjoint p₁.2 p₂.2 := by
  by_contra hboth
  rw [not_or, Finset.not_disjoint_iff, Finset.not_disjoint_iff] at hboth
  obtain ⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩ := hboth
  have hp₁' := Finset.mem_filter.mp hp₁
  have hp₂' := Finset.mem_filter.mp hp₂
  have hc₁ := hp₁'.2
  have hc₂ := hp₂'.2
  have hcd₁ := hp₁'.1
  have hcd₂ := hp₂'.1
  simp only [CD1Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hcd₁ hcd₂
  have hhit12 : ¬ Disjoint p₁.1 p₂.2 :=
    shiftPairs_cross_nonempty g hg (2 • diff g i) hcd₁.2.1 hcd₂.2.1
      hcd₁.2.2.2.2.2 hcd₂.2.2.2.2.2 (by omega) hne
  have hhit21 : ¬ Disjoint p₂.1 p₁.2 :=
    shiftPairs_cross_nonempty g hg (2 • diff g i) hcd₂.2.1 hcd₁.2.1
      hcd₂.2.2.2.2.2 hcd₁.2.2.2.2.2 (by omega) hne.symm
  obtain ⟨d, hd1, hd2⟩ := Finset.not_disjoint_iff.mp hhit12
  obtain ⟨c, hc21, hc12⟩ := Finset.not_disjoint_iff.mp hhit21
  have had : a ≠ d := fun h => Finset.disjoint_left.mp hcd₂.2.1 ha2 (h ▸ hd2)
  have hbc : b ≠ c := fun h => Finset.disjoint_left.mp hcd₂.2.1 hc21 (h ▸ hb2)
  have hcd_ne : c ≠ d := fun h => Finset.disjoint_left.mp hcd₁.2.1 hd1 (h ▸ hc12)
  have hp1_1 : p₁.1 = {a, d} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha1
      · rw [Finset.mem_singleton.mp hx']; exact hd1
    · rw [Finset.card_pair had, hc₁.1]
  have hp1_2 : p₁.2 = {b, c} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hb1
      · rw [Finset.mem_singleton.mp hx']; exact hc12
    · rw [Finset.card_pair hbc, hc₁.2]
  have hp2_1 : p₂.1 = {a, c} := by
    have hac : a ≠ c := fun h => Finset.disjoint_left.mp hcd₁.2.1 ha1 (h ▸ hc12)
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ha2
      · rw [Finset.mem_singleton.mp hx']; exact hc21
    · rw [Finset.card_pair hac, hc₂.1]
  have hp2_2 : p₂.2 = {b, d} := by
    have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hcd₁.2.1 hd1 (h ▸ hb1)
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hb2
      · rw [Finset.mem_singleton.mp hx']; exact hd2
    · rw [Finset.card_pair hbd, hc₂.2]
  have hac : a ≠ c := fun h => Finset.disjoint_left.mp hcd₁.2.1 ha1 (h ▸ hc12)
  have hbd : b ≠ d := fun h => Finset.disjoint_left.mp hcd₁.2.1 hd1 (h ▸ hb1)
  have heq1 := hcd₁.2.2.2.2.2
  have heq2 := hcd₂.2.2.2.2.2
  rw [hp1_1, hp1_2] at heq1
  rw [hp2_1, hp2_2] at heq2
  unfold ssum at heq1 heq2
  rw [Finset.sum_pair had, Finset.sum_pair hbc] at heq1
  rw [Finset.sum_pair hac, Finset.sum_pair hbd] at heq2
  have h2cd : 2 • (g c.succ - g d.succ) = 0 := by
    have hdiff : g c.succ - g d.succ = diff g c - diff g d := by unfold diff; abel
    rw [hdiff, two_smul]
    have hsub : (2 • diff g i + (diff g a + diff g d)) - (2 • diff g i + (diff g a + diff g c)) =
        (diff g b + diff g c) - (diff g b + diff g d) := by rw [heq1, heq2]
    have h1 : diff g d - diff g c = diff g c - diff g d := by
      calc diff g d - diff g c
          = (2 • diff g i + (diff g a + diff g d)) - (2 • diff g i + (diff g a + diff g c)) := by abel
        _ = (diff g b + diff g c) - (diff g b + diff g d) := hsub
        _ = diff g c - diff g d := by abel
    calc (diff g c - diff g d) + (diff g c - diff g d)
        = (diff g d - diff g c) + (diff g c - diff g d) := by rw [← h1]
      _ = 0 := by abel
  exact hno2 c.succ d.succ (fun h => hcd_ne (Fin.succ_injective _ h)) h2cd

omit [Fintype G] in
/-- For any four pairwise distinct pairs `p₀, p₁, p₂, p₃ ∈ CD1Pairs22 g i` (with `NoTwoTorsionDiff g`),
`p₂.1 ∪ p₂.2 ⊆ p₀.1 ∪ p₀.2 ∪ p₁.1 ∪ p₁.2`. -/
private lemma cd1Pairs22_four_subset_union (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    {p₀ p₁ p₂ p₃ : Finset (Fin m) × Finset (Fin m)}
    (h0 : p₀ ∈ CD1Pairs22 g i) (h1 : p₁ ∈ CD1Pairs22 g i)
    (h2 : p₂ ∈ CD1Pairs22 g i) (h3 : p₃ ∈ CD1Pairs22 g i)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h03 : p₀ ≠ p₃)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    p₂.1 ∪ p₂.2 ⊆ (p₀.1 ∪ p₀.2) ∪ (p₁.1 ∪ p₁.2) := by
  have hcross : ∀ {q₁ q₂}, q₁ ∈ CD1Pairs22 g i → q₂ ∈ CD1Pairs22 g i → q₁ ≠ q₂ →
      ¬ Disjoint q₁.1 q₂.2 := by
    intro q₁ q₂ hq₁ hq₂ hne
    have hq₁' := (Finset.mem_filter.mp hq₁).1
    have hq₂' := (Finset.mem_filter.mp hq₂).1
    simp only [CD1Pairs, Finset.mem_filter] at hq₁' hq₂'
    exact shiftPairs_cross_nonempty g hg (2 • diff g i) hq₁'.2.1 hq₂'.2.1
      hq₁'.2.2.2.2.2 hq₂'.2.2.2.2.2 (by omega) hne
  have hdisj_self : ∀ {q}, q ∈ CD1Pairs22 g i → Disjoint q.1 q.2 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    simp only [CD1Pairs, Finset.mem_filter] at hq'
    exact hq'.2.1
  have hcard2 : ∀ {q}, q ∈ CD1Pairs22 g i → q.1.card = 2 ∧ q.2.card = 2 :=
    fun hq => (Finset.mem_filter.mp hq).2
  have hlor := cd1Pairs22_disjoint_left_or_right g hg i hno2 h0 h1 h01
  intro x hx
  by_contra hx_not
  rcases Finset.mem_union.mp hx with hxA2 | hxB2
  · -- `x ∈ p₂.1 \ U`: then `p₂.1` hits `p₀.2` and `p₁.2` at the same element `z ∈ p₀.2 ∩ p₁.2`.
    obtain ⟨z0, hz0_A2, hz0_B0⟩ := Finset.not_disjoint_iff.mp (hcross h2 h0 h02.symm)
    obtain ⟨z1, hz1_A2, hz1_B1⟩ := Finset.not_disjoint_iff.mp (hcross h2 h1 h12.symm)
    have hzx0 : z0 ≠ x := fun h => hx_not (Finset.mem_union_left _ (Finset.mem_union_right _ (h ▸ hz0_B0)))
    have hzx1 : z1 ≠ x := fun h => hx_not (Finset.mem_union_right _ (Finset.mem_union_right _ (h ▸ hz1_B1)))
    have hz01 : z0 = z1 := by
      by_contra hne
      have hsub : ({x, z0, z1} : Finset (Fin m)) ⊆ p₂.1 := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have h3card : ({x, z0, z1} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hzx0.symm, hzx1.symm]
      have := Finset.card_le_card hsub
      rw [h3card, (hcard2 h2).1] at this; omega
    subst hz01
    have hA01_disj : Disjoint p₀.1 p₁.1 := by
      rcases hlor with h | h
      · exact h
      · exact False.elim (Finset.disjoint_left.mp h hz0_B0 hz1_B1)
    -- `p₃.2` has size 2 and hits disjoint `p₀.1` and `p₁.1`, so `p₃.2 ⊆ p₀.1 ∪ p₁.1`.
    obtain ⟨u0, hu0_A0, hu0_B3⟩ := Finset.not_disjoint_iff.mp (hcross h0 h3 h03)
    obtain ⟨u1, hu1_A1, hu1_B3⟩ := Finset.not_disjoint_iff.mp (hcross h1 h3 h13)
    have hu01 : u0 ≠ u1 := fun h => Finset.disjoint_left.mp hA01_disj hu0_A0 (h ▸ hu1_A1)
    have hB3_eq : p₃.2 = {u0, u1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hu0_B3
        · rw [Finset.mem_singleton.mp hy']; exact hu1_B3
      · rw [Finset.card_pair hu01, (hcard2 h3).2]
    have hA2_eq : p₂.1 = {x, z0} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxA2
        · rw [Finset.mem_singleton.mp hy']; exact hz0_A2
      · rw [Finset.card_pair hzx0.symm, (hcard2 h2).1]
    obtain ⟨w, hwA2, hwB3⟩ := Finset.not_disjoint_iff.mp (hcross h2 h3 h23)
    rw [hA2_eq] at hwA2; rw [hB3_eq] at hwB3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA2 hwB3
    rcases hwA2 with rfl | rfl <;> rcases hwB3 with rfl | rfl
    · exact hx_not (Finset.mem_union_left _ (Finset.mem_union_left _ hu0_A0))
    · exact hx_not (Finset.mem_union_right _ (Finset.mem_union_left _ hu1_A1))
    · exact Finset.disjoint_left.mp (hdisj_self h0) hu0_A0 hz0_B0
    · exact Finset.disjoint_left.mp (hdisj_self h1) hu1_A1 hz1_B1
  · -- Dual case: `x ∈ p₂.2 \ U`.
    obtain ⟨z0, hz0_A0, hz0_B2⟩ := Finset.not_disjoint_iff.mp (hcross h0 h2 h02)
    obtain ⟨z1, hz1_A1, hz1_B2⟩ := Finset.not_disjoint_iff.mp (hcross h1 h2 h12)
    have hzx0 : z0 ≠ x := fun h => hx_not (Finset.mem_union_left _ (Finset.mem_union_left _ (h ▸ hz0_A0)))
    have hzx1 : z1 ≠ x := fun h => hx_not (Finset.mem_union_right _ (Finset.mem_union_left _ (h ▸ hz1_A1)))
    have hz01 : z0 = z1 := by
      by_contra hne
      have hsub : ({x, z0, z1} : Finset (Fin m)) ⊆ p₂.2 := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have h3card : ({x, z0, z1} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp [hzx0.symm, hzx1.symm]
      have := Finset.card_le_card hsub
      rw [h3card, (hcard2 h2).2] at this; omega
    subst hz01
    have hB01_disj : Disjoint p₀.2 p₁.2 := by
      rcases hlor with h | h
      · exact False.elim (Finset.disjoint_left.mp h hz0_A0 hz1_A1)
      · exact h
    obtain ⟨u0, hu0_A3, hu0_B0⟩ := Finset.not_disjoint_iff.mp (hcross h3 h0 h03.symm)
    obtain ⟨u1, hu1_A3, hu1_B1⟩ := Finset.not_disjoint_iff.mp (hcross h3 h1 h13.symm)
    have hu01 : u0 ≠ u1 := fun h => Finset.disjoint_left.mp hB01_disj hu0_B0 (h ▸ hu1_B1)
    have hA3_eq : p₃.1 = {u0, u1} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hu0_A3
        · rw [Finset.mem_singleton.mp hy']; exact hu1_A3
      · rw [Finset.card_pair hu01, (hcard2 h3).1]
    have hB2_eq : p₂.2 = {x, z0} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hxB2
        · rw [Finset.mem_singleton.mp hy']; exact hz0_B2
      · rw [Finset.card_pair hzx0.symm, (hcard2 h2).2]
    obtain ⟨w, hwA3, hwB2⟩ := Finset.not_disjoint_iff.mp (hcross h3 h2 h23.symm)
    rw [hA3_eq] at hwA3; rw [hB2_eq] at hwB2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hwA3 hwB2
    rcases hwB2 with rfl | rfl <;> rcases hwA3 with rfl | rfl
    · exact hx_not (Finset.mem_union_left _ (Finset.mem_union_right _ hu0_B0))
    · exact hx_not (Finset.mem_union_right _ (Finset.mem_union_right _ hu1_B1))
    · exact Finset.disjoint_left.mp (hdisj_self h0) hz0_A0 hu0_B0
    · exact Finset.disjoint_left.mp (hdisj_self h1) hz1_A1 hu1_B1

omit [Fintype G] in
/-- **No-4-Clique `(2, 2)` Lemma**:
If `NoTwoTorsionDiff g` and `4 • diff g i ≠ 0`, then `(CD1Pairs22 g i).card ≤ 3`. -/
private lemma card_cd1Pairs22_le_three (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h4a : 4 • diff g i ≠ 0) :
    (CD1Pairs22 g i).card ≤ 3 := by
  classical
  by_contra hgt
  have hge4 : 4 ≤ (CD1Pairs22 g i).card := by omega
  obtain ⟨S4, hS4_sub, hS4_card⟩ := Finset.exists_subset_card_eq hge4
  -- Extract 4 distinct elements `p0, p1, p2, p3 ∈ CD1Pairs22 g i`.
  obtain ⟨p0, hp0_S4⟩ := Finset.card_pos.mp (by omega : 0 < S4.card)
  obtain ⟨p1, hp1_S4⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp0_S4]; omega : 0 < (S4.erase p0).card)
  obtain ⟨p2, hp2_S4⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp1_S4, Finset.card_erase_of_mem hp0_S4]; omega :
      0 < ((S4.erase p0).erase p1).card)
  obtain ⟨p3, hp3_S4⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hp2_S4, Finset.card_erase_of_mem hp1_S4,
      Finset.card_erase_of_mem hp0_S4]; omega :
      0 < (((S4.erase p0).erase p1).erase p2).card)
  have h0 : p0 ∈ CD1Pairs22 g i := hS4_sub hp0_S4
  have h1 : p1 ∈ CD1Pairs22 g i := hS4_sub (Finset.mem_of_mem_erase hp1_S4)
  have h2 : p2 ∈ CD1Pairs22 g i := hS4_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2_S4))
  have h3 : p3 ∈ CD1Pairs22 g i :=
    hS4_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3_S4)))
  have h01 : p0 ≠ p1 := (Finset.mem_erase.mp hp1_S4).1.symm
  have h02 : p0 ≠ p2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp2_S4)).1.symm
  have h12 : p1 ≠ p2 := (Finset.mem_erase.mp hp2_S4).1.symm
  have h03 : p0 ≠ p3 :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3_S4))).1.symm
  have h13 : p1 ≠ p3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp3_S4)).1.symm
  have h23 : p2 ≠ p3 := (Finset.mem_erase.mp hp3_S4).1.symm
  -- Helper lemmas on `CD1Pairs22 g i`:
  have hcross : ∀ {q₁ q₂}, q₁ ∈ CD1Pairs22 g i → q₂ ∈ CD1Pairs22 g i → q₁ ≠ q₂ →
      ¬ Disjoint q₁.1 q₂.2 := by
    intro q₁ q₂ hq₁ hq₂ hne
    have hq₁' := (Finset.mem_filter.mp hq₁).1
    have hq₂' := (Finset.mem_filter.mp hq₂).1
    simp only [CD1Pairs, Finset.mem_filter] at hq₁' hq₂'
    exact shiftPairs_cross_nonempty g hg (2 • diff g i) hq₁'.2.1 hq₂'.2.1
      hq₁'.2.2.2.2.2 hq₂'.2.2.2.2.2 (by omega) hne
  have hcard2 : ∀ {q}, q ∈ CD1Pairs22 g i → q.1.card = 2 ∧ q.2.card = 2 :=
    fun hq => (Finset.mem_filter.mp hq).2
  have hdisj_self : ∀ {q}, q ∈ CD1Pairs22 g i → Disjoint q.1 q.2 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    simp only [CD1Pairs, Finset.mem_filter] at hq'
    exact hq'.2.1
  have heq_sum : ∀ {q}, q ∈ CD1Pairs22 g i → 2 • diff g i + ssum g q.1 = ssum g q.2 := by
    intro q hq
    have hq' := (Finset.mem_filter.mp hq).1
    simp only [CD1Pairs, Finset.mem_filter] at hq'
    exact hq'.2.2.2.2.2
  -- Show `U = (p0.1 ∪ p0.2) ∪ (p1.1 ∪ p1.2)` has `|U| ≤ 6` and contains all 4 pairs.
  let U0 : Finset (Fin m) := p0.1 ∪ p0.2
  let U : Finset (Fin m) := U0 ∪ (p1.1 ∪ p1.2)
  have hp2_sub : p2.1 ∪ p2.2 ⊆ U :=
    cd1Pairs22_four_subset_union g hg i hno2 h0 h1 h2 h3 h01 h02 h03 h12 h13 h23
  have hp3_sub : p3.1 ∪ p3.2 ⊆ U :=
    cd1Pairs22_four_subset_union g hg i hno2 h0 h1 h3 h2 h01 h03 h02 h13 h12 h23.symm
  have hU0_card : U0.card = 4 := by
    rw [Finset.card_union_of_disjoint (hdisj_self h0), (hcard2 h0).1, (hcard2 h0).2]
  have hU_diff_le : (U \ U0).card ≤ 2 := by
    have hsub : U \ U0 ⊆ (p1.1 \ p0.2) ∪ (p1.2 \ p0.1) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxnot0⟩
      rcases Finset.mem_union.mp hxU with hx0 | hx1
      · exact False.elim (hxnot0 hx0)
      · rcases Finset.mem_union.mp hx1 with hx1a | hx1b
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨hx1a, fun h => hxnot0 (Finset.mem_union_right _ h)⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
            ⟨hx1b, fun h => hxnot0 (Finset.mem_union_left _ h)⟩)
    obtain ⟨w1, hw1a, hw1b⟩ := Finset.not_disjoint_iff.mp (hcross h1 h0 h01.symm)
    obtain ⟨w2, hw2a, hw2b⟩ := Finset.not_disjoint_iff.mp (hcross h0 h1 h01)
    have hc1 : (p1.1 \ p0.2).card ≤ 1 := by
      have : (p1.1 \ p0.2) ⊆ p1.1.erase w1 := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hw1b),
          (Finset.mem_sdiff.mp hy).1⟩
      calc (p1.1 \ p0.2).card ≤ (p1.1.erase w1).card := Finset.card_le_card this
        _ = 1 := by rw [Finset.card_erase_of_mem hw1a, (hcard2 h1).1]
    have hc2 : (p1.2 \ p0.1).card ≤ 1 := by
      have : (p1.2 \ p0.1) ⊆ p1.2.erase w2 := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hy).2 (h ▸ hw2a),
          (Finset.mem_sdiff.mp hy).1⟩
      calc (p1.2 \ p0.1).card ≤ (p1.2.erase w2).card := Finset.card_le_card this
        _ = 1 := by rw [Finset.card_erase_of_mem hw2b, (hcard2 h1).2]
    calc (U \ U0).card ≤ ((p1.1 \ p0.2) ∪ (p1.2 \ p0.1)).card := Finset.card_le_card hsub
      _ ≤ (p1.1 \ p0.2).card + (p1.2 \ p0.1).card := Finset.card_union_le _ _
      _ ≤ 2 := by omega
  -- Construct an explicit embedding `φ : U → Fin 6` sending `p0.1` to `{0, 1}`, `p0.2` to `{2, 3}`,
  -- and `U \ U0` into `{4, 5}`!
  rcases Finset.card_eq_two.mp (hcard2 h0).1 with ⟨x0, x1, hx01, hA0_eq⟩
  rcases Finset.card_eq_two.mp (hcard2 h0).2 with ⟨x2, x3, hx23, hB0_eq⟩
  have hdisj0 := hdisj_self h0
  rw [hA0_eq, hB0_eq] at hdisj0
  have hx02 : x0 ≠ x2 := fun h =>
    Finset.disjoint_left.mp hdisj0 (Finset.mem_insert_self x0 {x1})
      (by rw [h]; exact Finset.mem_insert_self x2 {x3})
  have hx03 : x0 ≠ x3 := fun h =>
    Finset.disjoint_left.mp hdisj0 (Finset.mem_insert_self x0 {x1})
      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x3))
  have hx12 : x1 ≠ x2 := fun h =>
    Finset.disjoint_left.mp hdisj0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x1))
      (by rw [h]; exact Finset.mem_insert_self x2 {x3})
  have hx13 : x1 ≠ x3 := fun h =>
    Finset.disjoint_left.mp hdisj0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x1))
      (by rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x3))
  -- List the `≤ 2` elements of `U \ U0` via `Finset.toList` or `card ≤ 2` split:
  let D : Finset (Fin m) := U \ U0
  have hD_ex : ∃ (x4 x5 : Fin m), ∀ y ∈ D, y = x4 ∨ y = x5 := by
    have hDc : D.card ≤ 2 := hU_diff_le
    by_cases h0c : D.card = 0
    · refine ⟨x0, x0, fun y hy => False.elim ?_⟩
      rw [Finset.card_eq_zero.mp h0c] at hy; exact Finset.notMem_empty y hy
    · by_cases h1c : D.card = 1
      · obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h1c
        exact ⟨y, y, fun z hz => by rw [hy, Finset.mem_singleton] at hz; exact Or.inl hz⟩
      · have h2c : D.card = 2 := by omega
        obtain ⟨y1, y2, _, hD2⟩ := Finset.card_eq_two.mp h2c
        exact ⟨y1, y2, fun z hz => by rw [hD2] at hz; simpa using hz⟩
  obtain ⟨x4, x5, hD_cover⟩ := hD_ex
  -- Define `φ : Fin m → Fin 6` injective on `U`!
  let φ : Fin m → Fin 6 := fun y =>
    if y = x0 then 0
    else if y = x1 then 1
    else if y = x2 then 2
    else if y = x3 then 3
    else if y = x4 then 4
    else 5
  have hφ_inj : Set.InjOn φ U := by
    have hmem_cases : ∀ w ∈ U, w = x0 ∨ w = x1 ∨ w = x2 ∨ w = x3 ∨ w = x4 ∨ w = x5 := by
      intro w hw
      by_cases hw0 : w ∈ U0
      · rcases Finset.mem_union.mp hw0 with hA | hB
        · rw [hA0_eq] at hA; rcases Finset.mem_insert.mp hA with rfl | hA'
          · exact Or.inl rfl
          · rw [Finset.mem_singleton.mp hA']; exact Or.inr (Or.inl rfl)
        · rw [hB0_eq] at hB; rcases Finset.mem_insert.mp hB with rfl | hB'
          · exact Or.inr (Or.inr (Or.inl rfl))
          · rw [Finset.mem_singleton.mp hB']; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rcases hD_cover w (Finset.mem_sdiff.mpr ⟨hw, hw0⟩) with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hinv : ∀ w ∈ U, ∀ c : Fin 6, φ w = c →
        (c = 0 → w = x0) ∧ (c = 1 → w = x1) ∧ (c = 2 → w = x2) ∧
        (c = 3 → w = x3) ∧ (c = 4 → w = x4) ∧ (c = 5 → w = x5) := by
      intro w hw c hφw
      dsimp only [φ] at hφw
      split_ifs at hφw with h0w h1w h2w h3w h4w
      · subst hφw
        refine ⟨fun _ => h0w, fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · subst hφw
        refine ⟨fun h => absurd h (by decide), fun _ => h1w, fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · subst hφw
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => h2w,
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · subst hφw
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun _ => h3w, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · subst hφw
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun _ => h4w, fun h => absurd h (by decide)⟩
      · subst hφw
        have hw5 : w = x5 := by
          rcases hmem_cases w hw with h | h | h | h | h | h
          · exact False.elim (h0w h)
          · exact False.elim (h1w h)
          · exact False.elim (h2w h)
          · exact False.elim (h3w h)
          · exact False.elim (h4w h)
          · exact h
        refine ⟨fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
          fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => hw5⟩
    intro y hy z hz hEq
    obtain ⟨c, hc⟩ : ∃ c : Fin 6, φ y = c := ⟨φ y, rfl⟩
    have hyi := hinv y hy c hc
    have hzi := hinv z hz c (hEq.symm.trans hc)
    fin_cases c
    · exact (hyi.1 rfl).trans (hzi.1 rfl).symm
    · exact (hyi.2.1 rfl).trans (hzi.2.1 rfl).symm
    · exact (hyi.2.2.1 rfl).trans (hzi.2.2.1 rfl).symm
    · exact (hyi.2.2.2.1 rfl).trans (hzi.2.2.2.1 rfl).symm
    · exact (hyi.2.2.2.2.1 rfl).trans (hzi.2.2.2.2.1 rfl).symm
    · exact (hyi.2.2.2.2.2 rfl).trans (hzi.2.2.2.2.2 rfl).symm
  -- Encode any `(2, 2)` pair `q` with `q.1 ∪ q.2 ⊆ U` into `P22_6`!
  let enc2 (S : Finset (Fin m)) : Fin 6 × Fin 6 :=
    let imgs := S.image φ
    if h : imgs.card = 2 then
      let a := imgs.min' (Finset.card_pos.mp (by omega))
      let b := imgs.max' (Finset.card_pos.mp (by omega))
      (a, b)
    else (0, 1)
  have henc2_spec : ∀ {S : Finset (Fin m)}, S ⊆ U → S.card = 2 →
      (enc2 S).1 < (enc2 S).2 ∧
      ∀ x : Fin 6, inPair6 x (enc2 S) = true ↔ ∃ y ∈ S, φ y = x := by
    intro S hSU hSc
    have himg_card : (S.image φ).card = 2 := by
      rw [Finset.card_image_of_injOn (hφ_inj.mono hSU), hSc]
    have hne : (S.image φ).Nonempty := Finset.card_pos.mp (by omega)
    let a := (S.image φ).min' hne
    let b := (S.image φ).max' hne
    have henc_eq : enc2 S = (a, b) := by dsimp [enc2]; simp [himg_card, a, b]
    rw [henc_eq]
    have hab_lt : a < b := by
      have hle := Finset.min'_le (S.image φ) b (Finset.max'_mem _ hne)
      by_contra hnot
      have hab_eq : a = b := le_antisymm hle (not_lt.mp hnot)
      have hsub1 : S.image φ ⊆ {a} := by
        intro z hz
        rw [Finset.mem_singleton]
        exact le_antisymm (hab_eq ▸ Finset.le_max' _ z hz) (Finset.min'_le _ z hz)
      have := Finset.card_le_card hsub1
      rw [himg_card, Finset.card_singleton] at this; omega
    have himg_eq : S.image φ = {a, b} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.min'_mem _ hne
        · rw [Finset.mem_singleton.mp hz']; exact Finset.max'_mem _ hne
      · rw [Finset.card_pair (ne_of_lt hab_lt), himg_card]
    refine ⟨hab_lt, fun x => ?_⟩
    rw [inPair6, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
    rw [← Finset.mem_image, himg_eq, Finset.mem_insert, Finset.mem_singleton]
  let encP (q : Finset (Fin m) × Finset (Fin m)) : P22_6 := (enc2 q.1, enc2 q.2)
  have hencP0 : encP p0 = p0_6 := by
    have h1 : p0.1 ⊆ U := fun y hy => Finset.mem_union_left _ (Finset.mem_union_left _ hy)
    have h2 : p0.2 ⊆ U := fun y hy => Finset.mem_union_left _ (Finset.mem_union_right _ hy)
    have ⟨hlt1, hs1⟩ := henc2_spec h1 (hcard2 h0).1
    have ⟨hlt2, hs2⟩ := henc2_spec h2 (hcard2 h0).2
    have hA_0 : inPair6 0 (enc2 p0.1) = true := (hs1 0).mpr ⟨x0, by rw [hA0_eq]; simp, by simp [φ]⟩
    have hA_1 : inPair6 1 (enc2 p0.1) = true :=
      (hs1 1).mpr ⟨x1, by rw [hA0_eq]; simp, by simp [φ, hx01.symm]⟩
    have hB_2 : inPair6 2 (enc2 p0.2) = true :=
      (hs2 2).mpr ⟨x2, by rw [hB0_eq]; simp, by simp [φ, hx02.symm, hx12.symm]⟩
    have hB_3 : inPair6 3 (enc2 p0.2) = true :=
      (hs2 3).mpr ⟨x3, by rw [hB0_eq]; simp, by simp [φ, hx03.symm, hx13.symm, hx23.symm]⟩
    dsimp [encP, p0_6, inPair6] at hA_0 hA_1 hB_2 hB_3 ⊢
    simp only [Bool.or_eq_true, beq_iff_eq] at hA_0 hA_1 hB_2 hB_3
    have hA_eq : enc2 p0.1 = (0, 1) := by
      rcases hA_0 with h | h <;> rcases hA_1 with h' | h'
      · exact False.elim (absurd (h.trans h'.symm) (by decide))
      · exact Prod.ext h.symm h'.symm
      · rw [← h, ← h'] at hlt1; exact False.elim (absurd hlt1 (by decide))
      · exact False.elim (absurd (h.trans h'.symm) (by decide))
    have hB_eq : enc2 p0.2 = (2, 3) := by
      rcases hB_2 with h | h <;> rcases hB_3 with h' | h'
      · exact False.elim (absurd (h.trans h'.symm) (by decide))
      · exact Prod.ext h.symm h'.symm
      · rw [← h, ← h'] at hlt2; exact False.elim (absurd hlt2 (by decide))
      · exact False.elim (absurd (h.trans h'.symm) (by decide))
    exact Prod.ext hA_eq hB_eq
  -- Helper: `encP q ∈ allPairs6` and `compat6 (encP q₁) (encP q₂) = true`.
  have hmem_all : ∀ {q}, q ∈ CD1Pairs22 g i → q.1 ∪ q.2 ⊆ U → encP q ∈ allPairs6 := by
    intro q hq hqU
    have h1 : q.1 ⊆ U := Finset.Subset.trans Finset.subset_union_left hqU
    have h2 : q.2 ⊆ U := Finset.Subset.trans Finset.subset_union_right hqU
    have ⟨hlt1, hs1⟩ := henc2_spec h1 (hcard2 hq).1
    have ⟨hlt2, hs2⟩ := henc2_spec h2 (hcard2 hq).2
    have hne : ∀ x y, inPair6 x (enc2 q.1) = true → inPair6 y (enc2 q.2) = true → x ≠ y := by
      intro x y hx hy hxy; subst hxy
      obtain ⟨u, hu1, huφ⟩ := (hs1 x).mp hx
      obtain ⟨v, hv2, hvφ⟩ := (hs2 x).mp hy
      have huv : u = v := hφ_inj (h1 hu1) (h2 hv2) (huφ.trans hvφ.symm)
      exact Finset.disjoint_left.mp (hdisj_self hq) hu1 (huv ▸ hv2)
    have h11 : (enc2 q.1).1 ≠ (enc2 q.2).1 :=
      hne _ _ (by simp [inPair6]) (by simp [inPair6])
    have h12 : (enc2 q.1).1 ≠ (enc2 q.2).2 :=
      hne _ _ (by simp [inPair6]) (by simp [inPair6])
    have h21 : (enc2 q.1).2 ≠ (enc2 q.2).1 :=
      hne _ _ (by simp [inPair6]) (by simp [inPair6])
    have h22 : (enc2 q.1).2 ≠ (enc2 q.2).2 :=
      hne _ _ (by simp [inPair6]) (by simp [inPair6])
    exact mem_allPairs6_of_valid _ _ _ _ hlt1 hlt2 h11 h12 h21 h22
  have hcompat : ∀ {q₁ q₂}, q₁ ∈ CD1Pairs22 g i → q₂ ∈ CD1Pairs22 g i →
      q₁.1 ∪ q₁.2 ⊆ U → q₂.1 ∪ q₂.2 ⊆ U → q₁ ≠ q₂ → compat6 (encP q₁) (encP q₂) = true := by
    intro q₁ q₂ hq₁ hq₂ hU1 hU2 hne
    have h1a : q₁.1 ⊆ U := Finset.Subset.trans Finset.subset_union_left hU1
    have h1b : q₁.2 ⊆ U := Finset.Subset.trans Finset.subset_union_right hU1
    have h2a : q₂.1 ⊆ U := Finset.Subset.trans Finset.subset_union_left hU2
    have h2b : q₂.2 ⊆ U := Finset.Subset.trans Finset.subset_union_right hU2
    have ⟨_, hs1a⟩ := henc2_spec h1a (hcard2 hq₁).1
    have ⟨_, hs1b⟩ := henc2_spec h1b (hcard2 hq₁).2
    have ⟨_, hs2a⟩ := henc2_spec h2a (hcard2 hq₂).1
    have ⟨_, hs2b⟩ := henc2_spec h2b (hcard2 hq₂).2
    have hset_eq_of_enc : ∀ {S T : Finset (Fin m)}, S ⊆ U → T ⊆ U → S.card = 2 → T.card = 2 →
        enc2 S = enc2 T → S = T := by
      intro S T hSU hTU hSc hTc hEq
      have ⟨_, hS⟩ := henc2_spec hSU hSc
      have ⟨_, hT⟩ := henc2_spec hTU hTc
      ext u
      constructor
      · intro hu
        have : inPair6 (φ u) (enc2 T) = true := by rw [← hEq]; exact (hS _).mpr ⟨u, hu, rfl⟩
        obtain ⟨v, hv, hφv⟩ := (hT _).mp this
        rwa [hφ_inj (hTU hv) (hSU hu) hφv] at hv
      · intro hu
        have : inPair6 (φ u) (enc2 S) = true := by rw [hEq]; exact (hT _).mpr ⟨u, hu, rfl⟩
        obtain ⟨v, hv, hφv⟩ := (hS _).mp this
        rwa [hφ_inj (hSU hv) (hTU hu) hφv] at hv
    -- 1) `encP q₁ ≠ encP q₂`
    have hne_enc : (encP q₁ != encP q₂) = true := by
      rw [bne_iff_ne]; intro hEq
      apply hne
      exact Prod.ext
        (hset_eq_of_enc h1a h2a (hcard2 hq₁).1 (hcard2 hq₂).1 (congrArg Prod.fst hEq))
        (hset_eq_of_enc h1b h2b (hcard2 hq₁).2 (hcard2 hq₂).2 (congrArg Prod.snd hEq))
    -- 2) Not reverse (`4 • diff g i ≠ 0`)
    have hnot_rev : (!(enc2 q₁.1 == enc2 q₂.2 && enc2 q₁.2 == enc2 q₂.1)) = true := by
      rw [Bool.not_eq_true', Bool.and_eq_false_iff]
      by_contra hboth
      rw [not_or] at hboth
      have hA : enc2 q₁.1 = enc2 q₂.2 := by simpa using hboth.1
      have hB : enc2 q₁.2 = enc2 q₂.1 := by simpa using hboth.2
      have hqA : q₁.1 = q₂.2 := hset_eq_of_enc h1a h2b (hcard2 hq₁).1 (hcard2 hq₂).2 hA
      have hqB : q₁.2 = q₂.1 := hset_eq_of_enc h1b h2a (hcard2 hq₁).2 (hcard2 hq₂).1 hB
      have he1 := heq_sum hq₁
      have he2 := heq_sum hq₂
      rw [hqA, hqB] at he1
      apply h4a
      have hadd : (2 • diff g i + ssum g q₂.2) + (2 • diff g i + ssum g q₂.1) =
          ssum g q₂.1 + ssum g q₂.2 := by rw [he1, he2]
      have h4 : 4 • diff g i + (ssum g q₂.1 + ssum g q₂.2) = 0 + (ssum g q₂.1 + ssum g q₂.2) := by
        calc 4 • diff g i + (ssum g q₂.1 + ssum g q₂.2)
            = (2 • diff g i + ssum g q₂.2) + (2 • diff g i + ssum g q₂.1) := by
                rw [show (4 : ℕ) = 2 + 2 by rfl, add_nsmul]; abel
          _ = 0 + (ssum g q₂.1 + ssum g q₂.2) := by rw [hadd, zero_add]
      exact add_right_cancel h4
    -- 3) Symmetric Bollobás hits
    have hhit12 : hits6 (enc2 q₁.1) (enc2 q₂.2) = true := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hcross hq₁ hq₂ hne)
      have h1' := (hs1a (φ w)).mpr ⟨w, hw1, rfl⟩
      have h2' := (hs2b (φ w)).mpr ⟨w, hw2, rfl⟩
      dsimp [inPair6, hits6] at h1' h2' ⊢
      simp only [Bool.or_eq_true, beq_iff_eq] at h1' h2' ⊢
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
      · left; left; left; exact h1'.symm.trans h2'
      · left; left; right; exact h1'.symm.trans h2'
      · left; right; exact h1'.symm.trans h2'
      · right; exact h1'.symm.trans h2'
    have hhit21 : hits6 (enc2 q₁.2) (enc2 q₂.1) = true := by
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp (hcross hq₂ hq₁ hne.symm)
      have h1' := (hs1b (φ w)).mpr ⟨w, hw2, rfl⟩
      have h2' := (hs2a (φ w)).mpr ⟨w, hw1, rfl⟩
      dsimp [inPair6, hits6] at h1' h2' ⊢
      simp only [Bool.or_eq_true, beq_iff_eq] at h1' h2' ⊢
      rcases h1' with h1' | h1' <;> rcases h2' with h2' | h2'
      · left; left; left; exact h1'.symm.trans h2'
      · left; left; right; exact h1'.symm.trans h2'
      · left; right; exact h1'.symm.trans h2'
      · right; exact h1'.symm.trans h2'
    -- 4) `no2tors6 (encP q₁) (encP q₂) = true`
    have hno2t : no2tors6 (encP q₁) (encP q₂) = true := by
      by_contra hfalse
      have htrue : no2tors6 (encP q₁) (encP q₂) = false := Bool.eq_false_iff.mpr hfalse
      dsimp only [no2tors6] at htrue
      simp only [Bool.not_eq_false', Bool.and_eq_true, beq_iff_eq] at htrue
      obtain ⟨⟨hpos2, hneg2⟩, hoth⟩ := htrue
      -- Extract the unique `x_pos, x_neg : Fin 6` with `pairDiff6 = 2` and `-2`.
      have hex_pos : ∃ x : Fin 6, pairDiff6 (encP q₁) (encP q₂) x = 2 := by
        have hgt0 : 0 < ((List.finRange 6).map (pairDiff6 (encP q₁) (encP q₂))).countP (fun v => v == 2) := by
          omega
        obtain ⟨v, hv_mem, hv_eq⟩ := List.countP_pos_iff.mp hgt0
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv_mem
        exact ⟨x, beq_iff_eq.mp hv_eq⟩
      have hex_neg : ∃ x : Fin 6, pairDiff6 (encP q₁) (encP q₂) x = -2 := by
        have hgt0 : 0 < ((List.finRange 6).map (pairDiff6 (encP q₁) (encP q₂))).countP (fun v => v == -2) := by
          omega
        obtain ⟨v, hv_mem, hv_eq⟩ := List.countP_pos_iff.mp hgt0
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv_mem
        exact ⟨x, beq_iff_eq.mp hv_eq⟩
      obtain ⟨xp, hxp⟩ := hex_pos
      obtain ⟨xn, hxn⟩ := hex_neg
      have hxp_ne_xn : xp ≠ xn := fun h => by rw [h] at hxp; omega
      -- Every other `x : Fin 6` has `pairDiff6 = 0`!
      have hall_zero : ∀ x : Fin 6, x ≠ xp → x ≠ xn → pairDiff6 (encP q₁) (encP q₂) x = 0 := by
        intro x h1 h2
        by_contra hnz
        have hcases : pairDiff6 (encP q₁) (encP q₂) x = 2 ∨ pairDiff6 (encP q₁) (encP q₂) x = -2 := by
          by_contra hneither
          push Not at hneither
          have h0 := List.countP_eq_zero.mp hoth (pairDiff6 (encP q₁) (encP q₂) x)
            (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)
          simp [hnz, hneither.1, hneither.2] at h0
        -- If `pairDiff6 x = 2` (with `x ≠ xp`), then `pos2 ≥ 2`, contradiction!
        rcases hcases with hx2 | hxm2
        · have hsub_nodup : ([xp, x] : List (Fin 6)).Nodup := by simp [h1.symm]
          have hge2 : 2 ≤ (List.finRange 6).countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == 2) := by
            have : ∀ l : List (Fin 6), l.Nodup → xp ∈ l → x ∈ l →
                2 ≤ l.countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == 2) := by
              intro l hl hxp_l hx_l
              induction l with
              | nil => simp at hxp_l
              | cons a t ih =>
                rw [List.nodup_cons] at hl
                rcases List.mem_cons.mp hxp_l with rfl | hxp_t
                · have hx_t : x ∈ t := (List.mem_cons.mp hx_l).resolve_left h1
                  have h1t : 1 ≤ t.countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == 2) :=
                    List.countP_pos_iff.mpr ⟨x, hx_t, by simp [hx2]⟩
                  rw [List.countP_cons_of_pos (by simp [hxp])]; omega
                · rcases List.mem_cons.mp hx_l with rfl | hx_t
                  · have h1t : 1 ≤ t.countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == 2) :=
                      List.countP_pos_iff.mpr ⟨xp, hxp_t, by simp [hxp]⟩
                    rw [List.countP_cons_of_pos (by simp [hx2])]; omega
                  · rw [List.countP_cons]; have := ih hl.2 hxp_t hx_t; omega
            exact this _ (List.nodup_finRange 6) (List.mem_finRange _) (List.mem_finRange _)
          rw [List.countP_map] at hpos2
          have : (List.finRange 6).countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == 2) = 1 := hpos2
          omega
        · have hge2 : 2 ≤ (List.finRange 6).countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == -2) := by
            have : ∀ l : List (Fin 6), l.Nodup → xn ∈ l → x ∈ l →
                2 ≤ l.countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == -2) := by
              intro l hl hxn_l hx_l
              induction l with
              | nil => simp at hxn_l
              | cons a t ih =>
                rw [List.nodup_cons] at hl
                rcases List.mem_cons.mp hxn_l with rfl | hxn_t
                · have hx_t : x ∈ t := (List.mem_cons.mp hx_l).resolve_left h2
                  have h1t : 1 ≤ t.countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == -2) :=
                    List.countP_pos_iff.mpr ⟨x, hx_t, by simp [hxm2]⟩
                  rw [List.countP_cons_of_pos (by simp [hxn])]; omega
                · rcases List.mem_cons.mp hx_l with rfl | hx_t
                  · have h1t : 1 ≤ t.countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == -2) :=
                      List.countP_pos_iff.mpr ⟨xn, hxn_t, by simp [hxn]⟩
                    rw [List.countP_cons_of_pos (by simp [hxm2])]; omega
                  · rw [List.countP_cons]; have := ih hl.2 hxn_t hx_t; omega
            exact this _ (List.nodup_finRange 6) (List.mem_finRange _) (List.mem_finRange _)
          rw [List.countP_map] at hneg2
          have : (List.finRange 6).countP (fun y => pairDiff6 (encP q₁) (encP q₂) y == -2) = 1 := hneg2
          omega
      -- Pull back `xp` and `xn` to `up, un ∈ U` and derive `2 • (g up.succ - g un.succ) = 0`!
      have hxp_in : inPair6 xp (enc2 q₁.2) = true := by
        dsimp [pairDiff6, encP] at hxp; by_contra h; simp [h] at hxp; split_ifs at hxp <;> omega
      have hxn_in : inPair6 xn (enc2 q₁.1) = true := by
        dsimp [pairDiff6, encP] at hxn; by_contra h; simp [h] at hxn; split_ifs at hxn <;> omega
      obtain ⟨up, hup_mem, hup_φ⟩ := (hs1b xp).mp hxp_in
      obtain ⟨un, hun_mem, hun_φ⟩ := (hs1a xn).mp hxn_in
      have hup_ne_un : up ≠ un := fun h => hxp_ne_xn (by rw [← hup_φ, ← hun_φ, h])
      -- Evaluate `∑ y ∈ U, pairDiff6 (φ y) • diff g y = 0` in two ways!
      have hcoeff_eq : ∀ y ∈ U, pairDiff6 (encP q₁) (encP q₂) (φ y) =
          (if y ∈ q₁.2 then (1 : ℤ) else 0) + (if y ∈ q₂.1 then 1 else 0) -
            (if y ∈ q₂.2 then 1 else 0) - (if y ∈ q₁.1 then 1 else 0) := by
        intro y hy
        have hiff : ∀ {S : Finset (Fin m)} (hSU : S ⊆ U) (hSc : S.card = 2),
            inPair6 (φ y) (enc2 S) = true ↔ y ∈ S := by
          intro S hSU hSc
          rw [(henc2_spec hSU hSc).2]
          exact ⟨fun ⟨v, hv, hvφ⟩ => hφ_inj (hSU hv) hy hvφ ▸ hv, fun hyS => ⟨y, hyS, rfl⟩⟩
        dsimp [pairDiff6, encP]
        have b1 := hiff h1b (hcard2 hq₁).2
        have b2 := hiff h2a (hcard2 hq₂).1
        have b3 := hiff h2b (hcard2 hq₂).2
        have b4 := hiff h1a (hcard2 hq₁).1
        by_cases c1 : y ∈ q₁.2 <;> by_cases c2 : y ∈ q₂.1 <;>
        by_cases c3 : y ∈ q₂.2 <;> by_cases c4 : y ∈ q₁.1 <;>
          simp [b1, b2, b3, b4, c1, c2, c3, c4]
      have hsum_zero : ∑ y ∈ U, pairDiff6 (encP q₁) (encP q₂) (φ y) • diff g y = 0 := by
        have h1 : ∑ y ∈ U, pairDiff6 (encP q₁) (encP q₂) (φ y) • diff g y =
            ∑ y ∈ U, ((if y ∈ q₁.2 then (1 : ℤ) else 0) + (if y ∈ q₂.1 then 1 else 0) -
              (if y ∈ q₂.2 then 1 else 0) - (if y ∈ q₁.1 then 1 else 0)) • diff g y :=
          Finset.sum_congr rfl fun y hy => by rw [hcoeff_eq y hy]
        rw [h1]
        have hsub_sum : ∀ {S : Finset (Fin m)}, S ⊆ U →
            ∑ y ∈ U, (if y ∈ S then (1 : ℤ) else 0) • diff g y = ssum g S := by
          intro S hSU
          simp only [ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_mem,
            Finset.inter_eq_right.mpr hSU]; rfl
        simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          hsub_sum h1b, hsub_sum h2a, hsub_sum h2b, hsub_sum h1a]
        have he1 := heq_sum hq₁; have he2 := heq_sum hq₂
        calc ssum g q₁.2 + ssum g q₂.1 - ssum g q₂.2 - ssum g q₁.1
            = (2 • diff g i + ssum g q₁.1) + ssum g q₂.1 - (2 • diff g i + ssum g q₂.1) -
                ssum g q₁.1 := by rw [← he1, ← he2]
          _ = 0 := by abel
      have hsum_pair : ∑ y ∈ U, pairDiff6 (encP q₁) (encP q₂) (φ y) • diff g y =
          (2 : ℤ) • diff g up + (-2 : ℤ) • diff g un := by
        have hsub_pn : ({up, un} : Finset (Fin m)) ⊆ U := by
          intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact h1b hup_mem
          · rw [Finset.mem_singleton.mp hy']; exact h1a hun_mem
        rw [← Finset.sum_subset hsub_pn]
        · rw [Finset.sum_pair hup_ne_un, hup_φ, hun_φ, hxp, hxn]
        · intro y hyU hynot
          have hy_ne_p : φ y ≠ xp := fun h => hynot (by
            rw [hφ_inj hyU (h1b hup_mem) (h.trans hup_φ.symm)]; simp)
          have hy_ne_n : φ y ≠ xn := fun h => hynot (by
            rw [hφ_inj hyU (h1a hun_mem) (h.trans hun_φ.symm)]; simp)
          rw [hall_zero (φ y) hy_ne_p hy_ne_n, zero_zsmul]
      have h2eq : 2 • (g up.succ - g un.succ) = 0 := by
        have hdiff : g up.succ - g un.succ = diff g up - diff g un := by unfold diff; abel
        rw [hdiff, two_smul]
        have h0 : (2 : ℤ) • diff g up + (-2 : ℤ) • diff g un = 0 := hsum_pair.symm.trans hsum_zero
        have h1 : (2 : ℤ) • diff g up = diff g up + diff g up := by
          rw [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul]
        have h2 : (-2 : ℤ) • diff g un = -(diff g un + diff g un) := by
          rw [show (-2 : ℤ) = -(1 + 1) by rfl, neg_zsmul, add_zsmul, one_zsmul]
        rw [h1, h2] at h0
        calc (diff g up - diff g un) + (diff g up - diff g un)
            = (diff g up + diff g up) + -(diff g un + diff g un) := by abel
          _ = 0 := h0
      exact hno2 up.succ un.succ (fun h => hup_ne_un (Fin.succ_injective _ h)) h2eq
    -- Combine all 4 flags into `compat6 = true`:
    unfold compat6
    simp [hne_enc, hno2t, encP, hnot_rev, hhit12, hhit21]
  -- Apply `fin6_four_clique_has_viol` to `(encP p1, encP p2, encP p3)`!
  have hp0_sub : p0.1 ∪ p0.2 ⊆ U := Finset.subset_union_left
  have hp1_sub : p1.1 ∪ p1.2 ⊆ U := Finset.subset_union_right
  have hviol : hasValidViol6 p0_6 (encP p1) (encP p2) (encP p3) = true :=
    fin6_four_clique_has_viol (encP p1) (encP p2) (encP p3)
      (hmem_all h1 hp1_sub) (hmem_all h2 hp2_sub) (hmem_all h3 hp3_sub)
      (hencP0 ▸ hcompat h0 h1 hp0_sub hp1_sub h01)
      (hencP0 ▸ hcompat h0 h2 hp0_sub hp2_sub h02)
      (hencP0 ▸ hcompat h0 h3 hp0_sub hp3_sub h03)
      (hcompat h1 h2 hp1_sub hp2_sub h12)
      (hcompat h1 h3 hp1_sub hp3_sub h13)
      (hcompat h2 h3 hp2_sub hp3_sub h23)
  -- Unpack the winning sign pattern `(s0, s1, s2, s3)` and apply `no_valid_relation`!
  rw [hasValidViol6, List.any_eq_true] at hviol
  obtain ⟨⟨s0, s1, s2, s3⟩, hs_mem, hvs⟩ := hviol
  have hs_sum : s0 + s1 + s2 + s3 = 0 := by
    simp only [signPatterns, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs_mem
    rcases hs_mem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> omega
  dsimp only at hvs
  rw [isViol6, Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hvs
  obtain ⟨⟨x_nz, _, hx_nz⟩, hx_ge⟩ := hvs
  rw [bne_iff_ne] at hx_nz
  let d : Fin m → ℤ := fun y =>
    s0 * ((if y ∈ p0.2 then 1 else 0) - (if y ∈ p0.1 then 1 else 0)) +
    s1 * ((if y ∈ p1.2 then 1 else 0) - (if y ∈ p1.1 then 1 else 0)) +
    s2 * ((if y ∈ p2.2 then 1 else 0) - (if y ∈ p2.1 then 1 else 0)) +
    s3 * ((if y ∈ p3.2 then 1 else 0) - (if y ∈ p3.1 then 1 else 0))
  have hd_eq_sv : ∀ y ∈ U, d y = signVec6 p0_6 (encP p1) (encP p2) (encP p3) s0 s1 s2 s3 (φ y) := by
    intro y hy
    have hiff : ∀ {S : Finset (Fin m)} (hSU : S ⊆ U) (hSc : S.card = 2),
        inPair6 (φ y) (enc2 S) = true ↔ y ∈ S := by
      intro S hSU hSc
      rw [(henc2_spec hSU hSc).2]
      exact ⟨fun ⟨v, hv, hvφ⟩ => hφ_inj (hSU hv) hy hvφ ▸ hv, fun hyS => ⟨y, hyS, rfl⟩⟩
    rw [← hencP0]
    dsimp [d, signVec6, encP]
    have b0a := hiff (Finset.Subset.trans Finset.subset_union_left hp0_sub) (hcard2 h0).1
    have b0b := hiff (Finset.Subset.trans Finset.subset_union_right hp0_sub) (hcard2 h0).2
    have b1a := hiff (Finset.Subset.trans Finset.subset_union_left hp1_sub) (hcard2 h1).1
    have b1b := hiff (Finset.Subset.trans Finset.subset_union_right hp1_sub) (hcard2 h1).2
    have b2a := hiff (Finset.Subset.trans Finset.subset_union_left hp2_sub) (hcard2 h2).1
    have b2b := hiff (Finset.Subset.trans Finset.subset_union_right hp2_sub) (hcard2 h2).2
    have b3a := hiff (Finset.Subset.trans Finset.subset_union_left hp3_sub) (hcard2 h3).1
    have b3b := hiff (Finset.Subset.trans Finset.subset_union_right hp3_sub) (hcard2 h3).2
    simp only [b0a, b0b, b1a, b1b, b2a, b2b, b3a, b3b]
  have hd_ge : ∀ y : Fin m, (-1 : ℤ) ≤ d y := by
    intro y
    by_cases hy : y ∈ U
    · rw [hd_eq_sv y hy]
      exact of_decide_eq_true (hx_ge (φ y) (List.mem_finRange _))
    · have hnot : ∀ {q : Finset (Fin m) × Finset (Fin m)}, q.1 ∪ q.2 ⊆ U → y ∉ q.1 ∧ y ∉ q.2 := fun hqU =>
        ⟨fun h => hy (hqU (Finset.mem_union_left _ h)), fun h => hy (hqU (Finset.mem_union_right _ h))⟩
      have n0 := hnot hp0_sub; have n1 := hnot hp1_sub
      have n2 := hnot hp2_sub; have n3 := hnot hp3_sub
      dsimp [d]; simp [n0.1, n0.2, n1.1, n1.2, n2.1, n2.2, n3.1, n3.2]
  have hd_sum : ∑ y : Fin m, d y ≤ 1 := by
    have hsum : ∑ y : Fin m, d y =
        s0 * ((p0.2.card : ℤ) - (p0.1.card : ℤ)) +
        s1 * ((p1.2.card : ℤ) - (p1.1.card : ℤ)) +
        s2 * ((p2.2.card : ℤ) - (p2.1.card : ℤ)) +
        s3 * ((p3.2.card : ℤ) - (p3.1.card : ℤ)) := by
      simp [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum, (hcard2 h0).1, (hcard2 h0).2, (hcard2 h1).1, (hcard2 h1).2,
      (hcard2 h2).1, (hcard2 h2).2, (hcard2 h3).1, (hcard2 h3).2]
    omega
  have hd_rel : ∑ y : Fin m, d y • diff g y = 0 := by
    have hterm : ∀ {q : Finset (Fin m) × Finset (Fin m)} (s : ℤ),
        q ∈ CD1Pairs22 g i →
        ∑ y : Fin m, (s * ((if y ∈ q.2 then (1 : ℤ) else 0) - (if y ∈ q.1 then 1 else 0))) • diff g y =
        s • (2 • diff g i) := by
      intro q s hq
      have h1 : ∑ y : Fin m, (s * ((if y ∈ q.2 then (1 : ℤ) else 0) - (if y ∈ q.1 then 1 else 0))) • diff g y =
          s • (ssum g q.2 - ssum g q.1) := by
        simp only [mul_zsmul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib,
          ite_smul, one_zsmul, zero_zsmul, Finset.sum_ite_mem, Finset.univ_inter]; rfl
      rw [h1, ← heq_sum hq, add_sub_cancel_right]
    simp only [d, add_smul, Finset.sum_add_distrib, hterm s0 h0, hterm s1 h1, hterm s2 h2, hterm s3 h3]
    rw [← add_zsmul, ← add_zsmul, ← add_zsmul, hs_sum, zero_zsmul]
  -- Find `y_nz ∈ U` with `φ y_nz = x_nz` (since `signVec6 ... x_nz ≠ 0`, `x_nz` lies in some pair's image!).
  have hy_ex : ∃ y ∈ U, φ y = x_nz := by
    rw [← hencP0] at hx_nz
    by_contra hnone
    push Not at hnone
    have hfalse_in : ∀ {q}, q ∈ CD1Pairs22 g i → q.1 ∪ q.2 ⊆ U →
        inPair6 x_nz (enc2 q.1) = false ∧ inPair6 x_nz (enc2 q.2) = false := by
      intro q hq hqU
      have h1a := Finset.Subset.trans Finset.subset_union_left hqU
      have h1b := Finset.Subset.trans Finset.subset_union_right hqU
      constructor
      · by_contra h; rw [Bool.not_eq_false] at h
        obtain ⟨y, hy, hyφ⟩ := (henc2_spec h1a (hcard2 hq).1).2 x_nz |>.mp h
        exact hnone y (h1a hy) hyφ
      · by_contra h; rw [Bool.not_eq_false] at h
        obtain ⟨y, hy, hyφ⟩ := (henc2_spec h1b (hcard2 hq).2).2 x_nz |>.mp h
        exact hnone y (h1b hy) hyφ
    have f0 := hfalse_in h0 hp0_sub; have f1 := hfalse_in h1 hp1_sub
    have f2 := hfalse_in h2 hp2_sub; have f3 := hfalse_in h3 hp3_sub
    apply hx_nz
    dsimp [signVec6, encP]
    simp [f0.1, f0.2, f1.1, f1.2, f2.1, f2.2, f3.1, f3.2]
  obtain ⟨y_nz, hy_nzU, hy_nzφ⟩ := hy_ex
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel y_nz
  rw [hd_eq_sv y_nz hy_nzU, hy_nzφ] at hd0
  exact hx_nz hd0

/-! ### Section 5: Six-Case Assembly and Headline `(5/4) · 2^(n-1)` Theorems -/

/-- **No-2-Torsion-Difference `(5/4) · 2^(n-1)` Bound**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G` with
no order-2 differences (`∀ r ≠ s, 2 • (g r - g s) ≠ 0`), `5 * 2^(n - 1) ≤ 4 * |G|`. -/
theorem no_two_torsion_diff_five_fourths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin n, r ≠ s → 2 • (g r - g s) ≠ 0) :
    5 * 2 ^ (n - 1) ≤ 4 * Fintype.card G := by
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
  -- Now `n ≥ 5`: write `n = m + 1` with `m ≥ 4`, and fix `i = 0 : Fin m`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm4 : 4 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  let i : Fin m := ⟨0, by omega⟩
  have h2a : 2 • diff g i ≠ 0 := hno2 i.succ 0 (Fin.succ_ne_zero i)
  have hcard_ge := card_ge_two_pow g hg
  have hpow1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    have : m - 1 = (m - 2) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow3 : 2 ^ (m - 2) = 2 * 2 ^ (m - 3) := by
    have : m - 2 = (m - 3) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hpow4 : 2 ^ (m - 3) = 2 * 2 ^ (m - 4) := by
    have : m - 3 = (m - 4) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  -- **Case 1**: `4 • diff g i = 0` ⇒ `|G| ≥ (3/2) · 2^m ≥ (5/4) · 2^m`.
  by_cases h4a : 4 • diff g i = 0
  · have h32 := four_smul_eq_zero_three_halves_gap g hg i h2a h4a; omega
  -- **Case 2**: `∃ p ∈ CD1Pairs g i, p.1.card + p.2.card ≤ 2` (covers `(1, 0)` and `(1, 1)`!).
  by_cases hCD_small : ∃ p ∈ CD1Pairs g i, p.1.card + p.2.card ≤ 2
  · obtain ⟨p, hp, hple2⟩ := hCD_small
    have hAge2 := card_age2_ge_of_cd1_pair g hg i hp
    have hpow_le : 2 ^ (m - 3) ≤ 2 ^ (m - 1 - (p.1.card + p.2.card)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hdisj := disjoint_holes_le_excess g hg i
    omega
  -- Hence every `p ∈ CD1Pairs g i` has `3 ≤ p.1.card + p.2.card`, giving `8 * |CD1| ≤ 3 * 2^(m-1)`.
  push Not at hCD_small
  have hCD_ge3 : ∀ p ∈ CD1Pairs g i, 3 ≤ p.1.card + p.2.card := fun p hp => hCD_small p hp
  have hCD_38 := card_cd1_le_three_eighths g hg i h2a hCD_ge3
  -- **Case 3**: `∃ p ∈ A1pPairs g i, p.1.card = 0` (i.e. `3 • diff g i = diff g u`).
  by_cases hA1_0 : ∃ p ∈ A1pPairs g i, p.1.card = 0
  · obtain ⟨p, hp, hp0⟩ := hA1_0
    simp only [A1pPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    have hB1 : p.2.card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hB1
    have hu_mem : u ∈ Finset.univ.erase i := hp.1.2 (by rw [hu_eq]; simp)
    have hui : u ≠ i := (Finset.mem_erase.mp hu_mem).1
    have hA_emp : p.1 = ∅ := Finset.card_eq_zero.mp hp0
    have h3eq : 3 • diff g i = diff g u := by
      have h := hp.2.2.2
      rw [hA_emp, hu_eq] at h
      simpa [ssum] using h
    have hex := excess_ge_of_three_smul_eq_diff g hg i hui h3eq
    omega
  push Not at hA1_0
  -- **Case 4**: `∃ p ∈ CD1Pairs g i, p.1.card + p.2.card = 3` (a `(2, 1)` pair)
  -- or `∃ p ∈ A1pPairs g i, p.1.card = 1` (a `(1, 2)` pair) ⇒ `|Age2| ≥ 2^(m-4)` ⇒ Master B!
  by_cases hCase4 : (∃ p ∈ CD1Pairs g i, p.1.card + p.2.card = 3) ∨
      (∃ p ∈ A1pPairs g i, p.1.card = 1)
  · have hAge2_ge : 2 ^ (m - 4) ≤ (Age2Subsets g i).card := by
      rcases hCase4 with ⟨p, hp, hp3⟩ | ⟨p, hp, hp1⟩
      · have h := card_age2_ge_of_cd1_pair g hg i hp
        rwa [hp3, show m - 1 - 3 = m - 4 by omega] at h
      · have h := card_age2_ge_of_a1p_pair g hg i hp (by omega)
        have hB2 : p.2.card = 2 := by
          simp only [A1pPairs, Finset.mem_filter] at hp; omega
        rwa [hp1, hB2, show m - 1 - (1 + 2) = m - 4 by omega] at h
    have hB := master_ineq_B g hg i
    omega
  -- **Case 5 (Remaining)**:
  -- Every `p ∈ CD1Pairs g i` has `4 ≤ |A| + |B|` and `|CD1Pairs22| ≤ 3` ⇒ `32 * |CD1| ≤ 11 * 2^(m-1)`;
  -- Every `p ∈ A1pPairs g i` has `5 ≤ |A| + |B|` ⇒ `16 * |A1p| ≤ 5 * 2^(m-1)`.
  -- Master A closes `5 * 2^m ≤ 4 * |G|`!
  rw [not_or] at hCase4
  push Not at hCase4
  have hCD_ge4 : ∀ p ∈ CD1Pairs g i, 4 ≤ p.1.card + p.2.card := fun p hp => by
    have h3 := hCD_ge3 p hp
    have hne3 := hCase4.1 p hp
    omega
  have hA1_ge5 : ∀ p ∈ A1pPairs g i, 5 ≤ p.1.card + p.2.card := fun p hp => by
    have hne0 := hA1_0 p hp
    have hne1 := hCase4.2 p hp
    have hB : p.2.card = p.1.card + 1 := (Finset.mem_filter.mp hp).2.2.1
    omega
  have h22_le3 := card_cd1Pairs22_le_three g hg i hno2 h4a
  have hCD_1132 := card_cd1_le_eleven_thirtyseconds g hg i h2a hCD_ge4 h22_le3
  have hA1_516 := card_a1p_le_five_sixteenths g hg i hA1_ge5
  have hA := master_ineq_A g hg i
  omega

/-- **HEADLINE THEOREM (Universal Constant-Factor `(5/4) · 2^(n-1)` Bound for All Non-Elementary-2
Finite Abelian Groups)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
or `5 * 2^(n - 1) ≤ 4 * |G|` (i.e. `|G| ≥ (5 / 4) · 2^(n - 1)`). -/
theorem non_elem2_abelian_five_fourths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      5 * 2 ^ (n - 1) ≤ 4 * Fintype.card G := by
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
      calc 5 * 2 ^ m ≤ 4 * (2 * 2 ^ m) := by omega
        _ ≤ 4 * (Fintype.card (G ⧸ V) * 2 ^ m) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hq_ge2)
        _ = 4 * Fintype.card G := by rw [hLag]
    · have ht2 : 2 ≤ t := by omega
      have hq := no_two_torsion_diff_five_fourths_gap t ht2 h hh_val hh_no2
      have hpow : 2 ^ m = 2 ^ (t - 1) * 2 ^ (m + 1 - t) := by
        rw [← pow_add]; congr 1; omega
      calc 5 * 2 ^ m = (5 * 2 ^ (t - 1)) * 2 ^ (m + 1 - t) := by rw [hpow]; ring
        _ ≤ (4 * Fintype.card (G ⧸ V)) * 2 ^ (m + 1 - t) := Nat.mul_le_mul_right _ hq
        _ = 4 * (Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t)) := by ring
        _ = 4 * Fintype.card G := by rw [hLag]

/-- **HEADLINE THEOREM (Cyclic Group Constant-Factor `(5/4) · 2^(n-1)` Bound — Verbatim `IsValidMod`)**:
For every `n ≥ 3`, `N > 0`, and `A : Finset (ZMod N)` with `#A = n` and `IsValidMod A`,
`5 * 2^(n - 1) ≤ 4 * N` (equivalently `N ≥ (5 / 4) · 2^(n - 1)`). -/
theorem cyclic_min_modulus_five_fourths_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    5 * 2 ^ (n - 1) ≤ 4 * N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_five_fourths_gap n (by omega) g hg with ⟨hcardEq, hexp2⟩ | hbound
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

/-- Real-valued corollary of `cyclic_min_modulus_five_fourths_gap`:
`(5 / 4 : ℝ) * 2^(n - 1) ≤ N` for all `n ≥ 3`. -/
theorem cyclic_min_modulus_five_fourths_real (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (5 / 4 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (N : ℝ) := by
  have h := cyclic_min_modulus_five_fourths_gap n N hn hN A hcard hval
  have hR : (5 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (4 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- **Odd-Order Finite Abelian Group Constant-Factor `(5/4) · 2^(n-1)` Bound**:
For every odd-order finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple
`g : Fin n → G`, `5 * 2^(n - 1) ≤ 4 * |G|`. -/
theorem odd_order_abelian_five_fourths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    5 * 2 ^ (n - 1) ≤ 4 * Fintype.card G := by
  rcases non_elem2_abelian_five_fourths_gap n hn g hg with ⟨hcardEq, _⟩ | hbound
  · exfalso
    have hpow : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
    rw [← hcardEq] at hpow
    rcases hodd with ⟨k, hk⟩
    rcases hpow with ⟨t, ht⟩
    omega
  · exact hbound

end FiveFourthsBound

end MinModulusGap
