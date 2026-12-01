import MinModulusGap
import MinModulusGapBollobas

/-!
# Universal Constant-Factor Lower Bound `|G| ≥ (9/8) · 2^(n-1)` for the Unique Multiset-Sum Problem

This module breaks the `1 / √(n - 1)` barrier and proves the **first unconditional constant-factor
exponential-gap lower bound** advancing Conjecture 1 of José A. R. Fonollosa,
*Minimum modulus for the unique multiset-sum problem* (`arXiv:2607.08366`, 2026):

> For **every** finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
> either `|G| = 2^(n-1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n-1)`), or
> `9 * 2^(n - 1) ≤ 8 * |G|` (i.e. `|G| ≥ (9 / 8) · 2^(n - 1)`).

In particular, for every `n ≥ 3`, every `N > 0`, and every `A : Finset (ZMod N)` with `#A = n`
and `IsValidMod A` (verbatim from `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`),
`9 * 2^(n - 1) ≤ 8 * N` (equivalently `(9 / 8 : ℝ) * 2^(n - 1) ≤ N`).
-/

open Finset
open scoped BigOperators

namespace MinModulusGap

section ConstantFactorBound

variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-- **Multi-Step Level-Drop Theorem**: for any `i : Fin m`, any `L ≥ 1`, and any
`S, T : Finset (Fin m)`, if `ssum g S + (L + 1) • diff g i = ssum g T`, then
`(T.card : ℤ) ≤ (S.card : ℤ) + (L : ℤ) - 1`. -/
theorem multi_step_level_drop (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {L : ℕ} (hL : 1 ≤ L) {S T : Finset (Fin m)}
    (heq : ssum g S + (L + 1) • diff g i = ssum g T) :
    (T.card : ℤ) ≤ (S.card : ℤ) + (L : ℤ) - 1 := by
  classical
  by_contra hgt
  push Not at hgt
  let d : Fin m → ℤ := fun j =>
    (if j = i then ((L + 1 : ℕ) : ℤ) else 0) + (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)
  have hd_ge : ∀ j, (-1 : ℤ) ≤ d j := fun j => by
    dsimp [d]
    split_ifs <;> omega
  have hd_sum : ∑ j, d j ≤ 1 := by
    have : ∑ j, d j = ((L + 1 : ℕ) : ℤ) + (S.card : ℤ) - (T.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    omega
  have hd_rel : ∑ j, d j • diff g j = 0 := by
    have h1 : ∑ j, d j • diff g j =
        ((L + 1 : ℕ) : ℤ) • diff g i + ssum g S - ssum g T := by
      simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, ssum]
    rw [h1, natCast_zsmul, add_comm ((L + 1) • diff g i), heq, sub_self]
  have hdi := no_valid_relation g hg d hd_ge hd_sum hd_rel i
  dsimp [d] at hdi
  split_ifs at hdi <;> omega

open Classical in
/-- Hamming-weight pullback on `SigmaSet g`: `sigmaWt g (ssum g S) = S.card`. -/
private noncomputable def sigmaWt (g : Fin (m + 1) → G) (z : G) : ℤ :=
  if h : ∃ S : Finset (Fin m), ssum g S = z then ((Classical.choose h).card : ℤ) else 0

private lemma sigmaWt_ssum (g : Fin (m + 1) → G) (hg : ValidTuple g) (S : Finset (Fin m)) :
    sigmaWt g (ssum g S) = (S.card : ℤ) := by
  have hex : ∃ T : Finset (Fin m), ssum g T = ssum g S := ⟨S, rfl⟩
  have h1 : sigmaWt g (ssum g S) = ((Classical.choose hex).card : ℤ) := by
    unfold sigmaWt
    simp [hex]
  rw [h1, ssum_injective g hg (Classical.choose_spec hex)]

variable [Fintype G] [DecidableEq G]

open Classical in
/-- Global orbit potential `W₁ : G → ℤ` for step `+ diff g i`:
`W₁(Φ(S)) = |S|` on `SigmaSet g`, and on `G \ SigmaSet g` it equals `|S₀| + (k - 1)` where
`k ≥ 1` is minimal with `z - k • diff g i ∈ SigmaSet g` (or `0` on orbits disjoint from `Σ`). -/
private noncomputable def orbitPot (g : Fin (m + 1) → G) (i : Fin m) (z : G) : ℤ :=
  if z ∈ SigmaSet g then sigmaWt g z
  else if h : ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g then
    sigmaWt g (z - Nat.find h • diff g i) + ((Nat.find h : ℤ) - 1)
  else 0

omit [Fintype G] in
private lemma orbitPot_of_mem (g : Fin (m + 1) → G) (i : Fin m) {z : G} (hz : z ∈ SigmaSet g) :
    orbitPot g i z = sigmaWt g z := by
  classical
  unfold orbitPot
  simp [hz]

omit [Fintype G] in
private lemma orbitPot_of_notMem_pos (g : Fin (m + 1) → G) (i : Fin m) {z : G}
    (hz : z ∉ SigmaSet g) (h : ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g) :
    orbitPot g i z = sigmaWt g (z - Nat.find h • diff g i) + ((Nat.find h : ℤ) - 1) := by
  classical
  unfold orbitPot
  simp [hz, h]

omit [Fintype G] in
private lemma orbitPot_of_notMem_neg (g : Fin (m + 1) → G) (i : Fin m) {z : G}
    (hz : z ∉ SigmaSet g) (h : ¬ ∃ k : ℕ, 1 ≤ k ∧ z - k • diff g i ∈ SigmaSet g) :
    orbitPot g i z = 0 := by
  classical
  unfold orbitPot
  simp [hz, h]

/-- Strict level-drop subsets of `HalfSubsets i`: neither exiting nor staying on the same layer. -/
private def StrictDropSubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i) \ (ExitSubsets g i ∪ SameLayerSubsets g i)

omit [Fintype G] in
private lemma exit_disjoint_sameLayer (g : Fin (m + 1) → G) (i : Fin m) :
    Disjoint (ExitSubsets g i) (SameLayerSubsets g i) := by
  rw [Finset.disjoint_left]
  intro S hExit hSame
  have hnot : 2 • diff g i + ssum g S ∉ HalfCube g i := (Finset.mem_filter.mp hExit).2
  have hlay : 2 • diff g i + ssum g S ∈ HalfLayer g i S.card := (Finset.mem_filter.mp hSame).2
  rw [HalfLayer, Finset.mem_image] at hlay
  obtain ⟨T, hT, hTeq⟩ := hlay
  have hThalf : T ∈ HalfSubsets i := (Finset.mem_filter.mp hT).1
  exact hnot (Finset.mem_image.mpr ⟨T, hThalf, hTeq⟩)

omit [Fintype G] in
private lemma card_halfSubsets_eq (i : Fin m) : (HalfSubsets i).card = 2 ^ (m - 1) := by
  have hU : HalfSubsets i = (Finset.univ.erase i).powerset := by
    ext S
    simp only [HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
    constructor
    · intro hiS j hjS
      exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hjS), Finset.mem_univ j⟩
    · intro hsub hiS
      exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
  rw [hU, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

omit [Fintype G] in
private lemma halfSubsets_partition_card (g : Fin (m + 1) → G) (i : Fin m) :
    (ExitSubsets g i).card + (SameLayerSubsets g i).card + (StrictDropSubsets g i).card =
      2 ^ (m - 1) := by
  have hsub : ExitSubsets g i ∪ SameLayerSubsets g i ⊆ HalfSubsets i :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have h1 := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_union_of_disjoint (exit_disjoint_sameLayer g i), card_halfSubsets_eq i] at h1
  unfold StrictDropSubsets
  omega

/-- Key orbit-potential step inequalities and cancellation:
if `2 • diff g i ≠ 0`, then `(StrictDropSubsets g i).card ≤ Fintype.card G - 2 ^ m`. -/
lemma card_strictDropSubsets_le_excess (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) (h2a : 2 • diff g i ≠ 0) :
    (StrictDropSubsets g i).card ≤ Fintype.card G - 2 ^ m := by
  classical
  let a : G := diff g i
  let E : Finset G := Finset.univ \ SigmaSet g
  have hE_card : E.card = Fintype.card G - 2 ^ m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_sigmaSet g hg]
  have hcard_ge2 : 2 ≤ Fintype.card G := by
    have hge := card_ge_two_pow g hg
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
    have : 2 ≤ 2 ^ m := by
      have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm1
      simpa using this
    omega
  -- 1. Global telescoping sum is zero because `z ↦ z + a` is a bijection on `G`.
  have htel : ∑ z : G, (orbitPot g i (z + a) - orbitPot g i z) = 0 := by
    rw [Finset.sum_sub_distrib]
    have hshift : ∑ z : G, orbitPot g i (z + a) = ∑ z : G, orbitPot g i z :=
      Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)
    rw [hshift, sub_self]
  -- 2. Split `Finset.univ` into `SigmaSet g` and `E`, and `SigmaSet g` into `H0` and `H1`.
  let H0 : Finset G := (HalfSubsets i).image (ssum g)
  let H1 : Finset G := (HalfSubsets i).image (fun U => ssum g (insert i U))
  have hH0_disj_H1 : Disjoint H0 H1 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨S, hS, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨U, _, hEq⟩
    have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
    have hSU := ssum_injective g hg hEq
    exact hiS (hSU ▸ Finset.mem_insert_self i U)
  have hSigma_eq : SigmaSet g = H0 ∪ H1 := by
    ext z
    simp only [SigmaSet, H0, H1, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨S, rfl⟩
      by_cases hiS : i ∈ S
      · right
        refine ⟨S.erase i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩, ?_⟩
        rw [Finset.insert_erase hiS]
      · left
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiS⟩, rfl⟩
    · rintro (⟨S, _, rfl⟩ | ⟨U, _, rfl⟩)
      · exact ⟨S, rfl⟩
      · exact ⟨insert i U, rfl⟩
  have hUniv_eq : (Finset.univ : Finset G) = SigmaSet g ∪ E := by
    ext z; simp [E]
  have hSigma_disj_E : Disjoint (SigmaSet g) E := Finset.disjoint_sdiff
  -- 3. Sum over `H0`: every `z = ssum g S` (`i ∉ S`) has `orbitPot (z + a) - orbitPot z = 1`.
  have hsum_H0 : ∑ z ∈ H0, (orbitPot g i (z + a) - orbitPot g i z) = (2 ^ (m - 1) : ℤ) := by
    rw [Finset.sum_image (fun S _ T _ h => ssum_injective g hg h)]
    have hterm : ∀ S ∈ HalfSubsets i,
        orbitPot g i (ssum g S + a) - orbitPot g i (ssum g S) = 1 := by
      intro S hS
      have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
      have h1 : ssum g S + a = ssum g (insert i S) := by
        unfold ssum; rw [Finset.sum_insert hiS, add_comm]
      have hmem1 : ssum g S ∈ SigmaSet g := Finset.mem_image.mpr ⟨S, Finset.mem_univ _, rfl⟩
      have hmem2 : ssum g S + a ∈ SigmaSet g := by
        rw [h1]; exact Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, rfl⟩
      rw [orbitPot_of_mem g i hmem2, orbitPot_of_mem g i hmem1, h1,
        sigmaWt_ssum g hg, sigmaWt_ssum g hg, Finset.card_insert_of_notMem hiS,
        Nat.cast_add, Nat.cast_one]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, card_halfSubsets_eq i]
    norm_cast
  -- 4. Sum over `H1`: split `HalfSubsets i` into Exit (`0`), SameLayer (`≤ -1`), StrictDrop (`≤ -2`).
  have hH1_inj : Set.InjOn (fun U : Finset (Fin m) => ssum g (insert i U)) (HalfSubsets i) := by
    intro U hU V hV heq
    have hiU : i ∉ (U : Finset (Fin m)) := (Finset.mem_filter.mp hU).2
    have hiV : i ∉ (V : Finset (Fin m)) := (Finset.mem_filter.mp hV).2
    have hUV := ssum_injective g hg heq
    have h1 := congrArg (fun X => X.erase i) hUV
    simpa [Finset.erase_insert hiU, Finset.erase_insert hiV] using h1
  have hsum_H1 : ∑ z ∈ H1, (orbitPot g i (z + a) - orbitPot g i z) ≤
      -((SameLayerSubsets g i).card : ℤ) - 2 * ((StrictDropSubsets g i).card : ℤ) := by
    rw [Finset.sum_image hH1_inj]
    have hsub : ExitSubsets g i ∪ SameLayerSubsets g i ⊆ HalfSubsets i :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hpart : HalfSubsets i = (ExitSubsets g i ∪ SameLayerSubsets g i) ∪ StrictDropSubsets g i := by
      unfold StrictDropSubsets
      exact (Finset.union_sdiff_of_subset hsub).symm
    have hd1 : Disjoint (ExitSubsets g i ∪ SameLayerSubsets g i) (StrictDropSubsets g i) :=
      Finset.disjoint_sdiff
    have hd2 : Disjoint (ExitSubsets g i) (SameLayerSubsets g i) := exit_disjoint_sameLayer g i
    rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
    have hstep_eq : ∀ U ∈ HalfSubsets i, ssum g (insert i U) + a = 2 • a + ssum g U := by
      intro U hU
      have hiU : i ∉ U := (Finset.mem_filter.mp hU).2
      unfold ssum; rw [Finset.sum_insert hiU, two_smul]; abel
    -- (a) On `ExitSubsets g i`: `orbitPot (z+a) - orbitPot z = 0`.
    have hExit_sum : ∑ U ∈ ExitSubsets g i,
        (orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U))) = 0 := by
      refine Finset.sum_eq_zero fun U hU => ?_
      have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
      have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
      have hnotH : 2 • a + ssum g U ∉ HalfCube g i := (Finset.mem_filter.mp hU).2
      have hnotS : ssum g (insert i U) + a ∉ SigmaSet g := by
        rw [hstep_eq U hUhalf]
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨T, _, hTeq⟩
        by_cases hiT : i ∈ T
        · have h1 : ssum g T = a + ssum g (T.erase i) := by
            unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
          exact two_smul_ne_one_smul g hg i hiU (Finset.notMem_erase i T) (hTeq.symm.trans h1)
        · exact hnotH (Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, hTeq⟩)
      have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
        Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
      have hex1 : ∃ k : ℕ, 1 ≤ k ∧ (ssum g (insert i U) + a) - k • diff g i ∈ SigmaSet g :=
        ⟨1, le_rfl, by simpa [a] using hmemZ⟩
      have hfind1 : Nat.find hex1 = 1 :=
        le_antisymm (Nat.find_min' hex1 ⟨le_rfl, by simpa [a] using hmemZ⟩) (Nat.find_spec hex1).1
      rw [orbitPot_of_notMem_pos g i hnotS hex1, orbitPot_of_mem g i hmemZ, hfind1]
      simp [a]
    -- (b) On `SameLayerSubsets g i`: `≤ -1` per term.
    have hSame_sum : ∑ U ∈ SameLayerSubsets g i,
        (orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U))) ≤
        -((SameLayerSubsets g i).card : ℤ) := by
      have hle : ∀ U ∈ SameLayerSubsets g i,
          orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U)) ≤ -1 := by
        intro U hU
        have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
        have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
        have hlay : 2 • a + ssum g U ∈ HalfLayer g i U.card := (Finset.mem_filter.mp hU).2
        rw [HalfLayer, Finset.mem_image] at hlay
        obtain ⟨T, hT, hTeq⟩ := hlay
        have hTcard : T.card = U.card := (Finset.mem_filter.mp hT).2
        have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
          Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
        have hza : ssum g (insert i U) + a = ssum g T := (hstep_eq U hUhalf).trans hTeq.symm
        have hmemZa : ssum g (insert i U) + a ∈ SigmaSet g := by
          rw [hza]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
        rw [orbitPot_of_mem g i hmemZa, orbitPot_of_mem g i hmemZ, hza,
          sigmaWt_ssum g hg, sigmaWt_ssum g hg, Finset.card_insert_of_notMem hiU, hTcard,
          Nat.cast_add, Nat.cast_one]
        omega
      calc ∑ U ∈ SameLayerSubsets g i,
              (orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U)))
          ≤ ∑ _U ∈ SameLayerSubsets g i, (-1 : ℤ) := Finset.sum_le_sum hle
        _ = -((SameLayerSubsets g i).card : ℤ) := by simp
    -- (c) On `StrictDropSubsets g i`: `≤ -2` per term.
    have hStrict_sum : ∑ U ∈ StrictDropSubsets g i,
        (orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U))) ≤
        -2 * ((StrictDropSubsets g i).card : ℤ) := by
      have hle : ∀ U ∈ StrictDropSubsets g i,
          orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U)) ≤ -2 := by
        intro U hU
        rw [StrictDropSubsets, Finset.mem_sdiff, Finset.mem_union] at hU
        obtain ⟨hUhalf, hnot⟩ := hU
        push Not at hnot
        obtain ⟨hnotExit, hnotSame⟩ := hnot
        have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
        have hinH : 2 • a + ssum g U ∈ HalfCube g i := by
          by_contra h
          exact hnotExit (Finset.mem_filter.mpr ⟨hUhalf, h⟩)
        rcases Finset.mem_image.mp hinH with ⟨T, hThalf, hTeq⟩
        have hiT : i ∉ T := (Finset.mem_filter.mp hThalf).2
        have hTle : T.card ≤ U.card := level_drop g hg i hiU hiT hTeq.symm
        have hTne : T.card ≠ U.card := by
          intro heqc
          apply hnotSame
          refine Finset.mem_filter.mpr ⟨hUhalf, ?_⟩
          rw [HalfLayer, Finset.mem_image]
          exact ⟨T, Finset.mem_filter.mpr ⟨hThalf, heqc⟩, hTeq⟩
        have hTlt : T.card < U.card := lt_of_le_of_ne hTle hTne
        have hmemZ : ssum g (insert i U) ∈ SigmaSet g :=
          Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
        have hza : ssum g (insert i U) + a = ssum g T := (hstep_eq U hUhalf).trans hTeq.symm
        have hmemZa : ssum g (insert i U) + a ∈ SigmaSet g := by
          rw [hza]; exact Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩
        rw [orbitPot_of_mem g i hmemZa, orbitPot_of_mem g i hmemZ, hza,
          sigmaWt_ssum g hg, sigmaWt_ssum g hg, Finset.card_insert_of_notMem hiU,
          Nat.cast_add, Nat.cast_one]
        omega
      calc ∑ U ∈ StrictDropSubsets g i,
              (orbitPot g i (ssum g (insert i U) + a) - orbitPot g i (ssum g (insert i U)))
          ≤ ∑ _U ∈ StrictDropSubsets g i, (-2 : ℤ) := Finset.sum_le_sum hle
        _ = -2 * ((StrictDropSubsets g i).card : ℤ) := by simp [mul_comm]
    linarith
  -- 5. Sum over `E`: split into `E_stay = {z ∈ E | z + a ∈ E}` (`≤ +1` each) and `E_ret = {z ∈ E | z + a ∈ Σ}` (`≤ 0` each).
  let E_stay : Finset G := E.filter (fun z => z + a ∈ E)
  let E_ret : Finset G := E.filter (fun z => z + a ∉ E)
  have hE_part : E = E_stay ∪ E_ret := by
    ext z; simp only [E_stay, E_ret, Finset.mem_union, Finset.mem_filter]; tauto
  have hE_disj : Disjoint E_stay E_ret := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  -- Count `E_stay.card + (ExitSubsets g i).card = E.card`:
  have hEstay_card : E_stay.card + (ExitSubsets g i).card = E.card := by
    let ExImg : Finset G := (ExitSubsets g i).image (fun U => 2 • a + ssum g U)
    have hExImg_card : ExImg.card = (ExitSubsets g i).card := by
      refine Finset.card_image_of_injective _ fun U V hUV => ?_
      exact ssum_injective g hg (add_left_cancel hUV)
    have hExImg_sub : ExImg ⊆ E := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨U, hU, rfl⟩
      have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
      have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
      have hnotH : 2 • a + ssum g U ∉ HalfCube g i := (Finset.mem_filter.mp hU).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      rcases Finset.mem_image.mp hmem with ⟨T, _, hTeq⟩
      by_cases hiT : i ∈ T
      · have h1 : ssum g T = a + ssum g (T.erase i) := by
          unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
        exact two_smul_ne_one_smul g hg i hiU (Finset.notMem_erase i T) (hTeq.symm.trans h1)
      · exact hnotH (Finset.mem_image.mpr ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, hTeq⟩)
    have hEstay_img : E_stay.image (fun z => z + a) = E \ ExImg := by
      ext y
      simp only [E_stay, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨z, ⟨hzE, hzaE⟩, rfl⟩
        refine ⟨hzaE, fun hEx => ?_⟩
        rcases Finset.mem_image.mp hEx with ⟨U, hU, hUeq⟩
        have hUhalf : U ∈ HalfSubsets i := (Finset.mem_filter.mp hU).1
        have hiU : i ∉ U := (Finset.mem_filter.mp hUhalf).2
        have hz_eq : z = ssum g (insert i U) := by
          have h1 : z + a = ssum g (insert i U) + a := by
            rw [← hUeq]; unfold ssum; rw [Finset.sum_insert hiU, two_smul]; abel
          exact add_right_cancel h1
        have hzSig : z ∈ SigmaSet g := by
          rw [hz_eq]; exact Finset.mem_image.mpr ⟨insert i U, Finset.mem_univ _, rfl⟩
        exact (Finset.mem_sdiff.mp hzE).2 hzSig
      · rintro ⟨hyE, hyNotEx⟩
        refine ⟨y - a, ⟨?_, by simpa using hyE⟩, sub_add_cancel y a⟩
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmemSig => ?_⟩
        rcases Finset.mem_image.mp hmemSig with ⟨S, _, hSeq⟩
        by_cases hiS : i ∈ S
        · let U := S.erase i
          have hiU : i ∉ U := Finset.notMem_erase i S
          have hUhalf : U ∈ HalfSubsets i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiU⟩
          have hy_eq : 2 • a + ssum g U = y := by
            have h1 : ssum g S = a + ssum g U := by
              unfold ssum; rw [← Finset.add_sum_erase _ _ hiS]
            have h2 : a + ssum g U = y - a := h1.symm.trans hSeq
            calc 2 • a + ssum g U = (a + ssum g U) + a := by rw [two_smul]; abel
              _ = (y - a) + a := by rw [h2]
              _ = y := sub_add_cancel y a
          have hUexit : U ∈ ExitSubsets g i := by
            refine Finset.mem_filter.mpr ⟨hUhalf, fun hH => ?_⟩
            rw [hy_eq] at hH
            rcases Finset.mem_image.mp hH with ⟨T, _, hTeq⟩
            exact (Finset.mem_sdiff.mp hyE).2 (Finset.mem_image.mpr ⟨T, Finset.mem_univ _, hTeq⟩)
          exact hyNotEx (Finset.mem_image.mpr ⟨U, hUexit, hy_eq⟩)
        · have hySig : y ∈ SigmaSet g := by
            have h1 : ssum g (insert i S) = y := by
              unfold ssum; rw [Finset.sum_insert hiS]
              calc a + ∑ x ∈ S, diff g x = ssum g S + a := by unfold ssum; abel
                _ = (y - a) + a := by rw [hSeq]
                _ = y := sub_add_cancel y a
            exact Finset.mem_image.mpr ⟨insert i S, Finset.mem_univ _, h1⟩
          exact (Finset.mem_sdiff.mp hyE).2 hySig
    have hcard_img : (E_stay.image (fun z => z + a)).card = E_stay.card :=
      Finset.card_image_of_injective _ (add_left_injective a)
    have hsdiff := Finset.card_sdiff_add_card_eq_card hExImg_sub
    rw [← hEstay_img, hcard_img, hExImg_card] at hsdiff
    exact hsdiff
  -- Bound sum over `E_stay` (`≤ E_stay.card`) and `E_ret` (`≤ 0`):
  have hsum_Estay : ∑ z ∈ E_stay, (orbitPot g i (z + a) - orbitPot g i z) ≤ (E_stay.card : ℤ) := by
    have hle : ∀ z ∈ E_stay, orbitPot g i (z + a) - orbitPot g i z ≤ 1 := by
      intro z hz
      have hzE : z ∈ E := (Finset.mem_filter.mp hz).1
      have hzaE : z + a ∈ E := (Finset.mem_filter.mp hz).2
      have hzNotS : z ∉ SigmaSet g := (Finset.mem_sdiff.mp hzE).2
      have hzaNotS : z + a ∉ SigmaSet g := (Finset.mem_sdiff.mp hzaE).2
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
        rw [orbitPot_of_notMem_pos g i hzaNotS hAncNext, orbitPot_of_notMem_pos g i hzNotS hAnc,
          hfind_next]
        have hsub : (z + a) - (Nat.find hAnc + 1) • diff g i = z - Nat.find hAnc • diff g i := by
          rw [add_nsmul, one_nsmul]; dsimp [a]; abel
        rw [hsub, Nat.cast_add, Nat.cast_one]
        omega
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
        rw [orbitPot_of_notMem_neg g i hzaNotS hNotNext, orbitPot_of_notMem_neg g i hzNotS hAnc]
        omega
    calc ∑ z ∈ E_stay, (orbitPot g i (z + a) - orbitPot g i z)
        ≤ ∑ _z ∈ E_stay, (1 : ℤ) := Finset.sum_le_sum hle
      _ = (E_stay.card : ℤ) := by simp
  have hsum_Eret : ∑ z ∈ E_ret, (orbitPot g i (z + a) - orbitPot g i z) ≤ 0 := by
    refine Finset.sum_nonpos fun z hz => ?_
    have hzE : z ∈ E := (Finset.mem_filter.mp hz).1
    have hzaNotE : z + a ∉ E := (Finset.mem_filter.mp hz).2
    have hzNotS : z ∉ SigmaSet g := (Finset.mem_sdiff.mp hzE).2
    have hzaS : z + a ∈ SigmaSet g := by
      by_contra h; exact hzaNotE (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    -- Show `HasAnchor z` holds via `Fintype.card G - 1 ≥ 1` (since `Fintype.card G • a = 0`):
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
            = z - (Fintype.card G - 1) • a + ((Fintype.card G - 1) • a + a) := by
              rw [h0, add_zero]
          _ = z + a := by abel
      rwa [hsub]
    obtain ⟨hL1, hAncMem⟩ := Nat.find_spec hAnc
    rcases Finset.mem_image.mp hAncMem with ⟨S, _, hSeq⟩
    rcases Finset.mem_image.mp hzaS with ⟨T, _, hTeq⟩
    have hstep : ssum g S + (Nat.find hAnc + 1) • diff g i = ssum g T := by
      rw [hSeq, hTeq, add_nsmul, one_nsmul]; dsimp [a]; abel
    have hdrop := multi_step_level_drop g hg i hL1 hstep
    rw [orbitPot_of_mem g i hzaS, orbitPot_of_notMem_pos g i hzNotS hAnc,
      ← hSeq, ← hTeq, sigmaWt_ssum g hg, sigmaWt_ssum g hg]
    omega
  -- 6. Combine `htel`, `hsum_H0`, `hsum_H1`, `hsum_Estay`, `hsum_Eret`:
  have hsum_all :
      (∑ z ∈ H0, (orbitPot g i (z + a) - orbitPot g i z)) +
      (∑ z ∈ H1, (orbitPot g i (z + a) - orbitPot g i z)) +
      (∑ z ∈ E_stay, (orbitPot g i (z + a) - orbitPot g i z)) +
      (∑ z ∈ E_ret, (orbitPot g i (z + a) - orbitPot g i z)) = 0 := by
    rw [← Finset.sum_union hH0_disj_H1, ← hSigma_eq, add_assoc,
      ← Finset.sum_union hE_disj, ← hE_part, ← Finset.sum_union hSigma_disj_E, ← hUniv_eq]
    exact htel
  have hpart := halfSubsets_partition_card g i
  have hD_le_E : ((StrictDropSubsets g i).card : ℤ) ≤ (E.card : ℤ) := by
    have h1 : (E_stay.card : ℤ) + ((ExitSubsets g i).card : ℤ) = (E.card : ℤ) := by
      exact_mod_cast hEstay_card
    have h2 : ((ExitSubsets g i).card : ℤ) + ((SameLayerSubsets g i).card : ℤ) +
        ((StrictDropSubsets g i).card : ℤ) = (2 ^ (m - 1) : ℤ) := by
      exact_mod_cast hpart
    linarith
  have hD_le_Enat : (StrictDropSubsets g i).card ≤ E.card := by exact_mod_cast hD_le_E
  rw [← hE_card]
  exact hD_le_Enat

/-- **HEADLINE THEOREM (Universal Constant-Factor `9/8 · 2^(n-1)` Bound for All Non-Elementary-2
Finite Abelian Groups)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
or `9 * 2^(n - 1) ≤ 8 * |G|` (i.e. `|G| ≥ (9 / 8) · 2^(n - 1)`). -/
theorem non_elem2_abelian_nine_eighths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      9 * 2 ^ (n - 1) ≤ 8 * Fintype.card G := by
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
    have hge : 2 ^ m ≤ Fintype.card G := card_ge_two_pow g hg
    by_cases hm1 : m = 1
    · subst hm1
      omega
    · have hm2 : 2 ≤ m := by omega
      by_cases hall2 : ∀ i : Fin m, 2 • diff g i = 0
      · -- `SigmaSet g` is an `AddSubgroup` of `G` of order `2^m` strictly smaller than `|G|`,
        -- hence `2 * 2^m ≤ |G|` by Lagrange's theorem!
        let K : AddSubgroup G :=
          { carrier := (SigmaSet g : Set G)
            zero_mem' := by
              rw [Finset.mem_coe]
              exact Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp [ssum]⟩
            add_mem' := by
              intro x y hx hy
              rw [Finset.mem_coe, SigmaSet, Finset.mem_image] at hx hy ⊢
              rcases hx with ⟨S, _, rfl⟩
              rcases hy with ⟨T, _, rfl⟩
              refine ⟨symmDiff S T, Finset.mem_univ _, ?_⟩
              have hsd : ssum g (symmDiff S T) + ∑ j ∈ S ∩ T, (2 • diff g j) =
                  ssum g S + ssum g T := by
                unfold ssum
                have h1 : ∑ j ∈ S \ T, diff g j + ∑ j ∈ S ∩ T, diff g j = ∑ j ∈ S, diff g j := by
                  have := Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T)) (f := diff g)
                  rwa [Finset.sdiff_inter_self_left] at this
                have h2 : ∑ j ∈ T \ S, diff g j + ∑ j ∈ S ∩ T, diff g j = ∑ j ∈ T, diff g j := by
                  have := Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T)) (f := diff g)
                  rwa [Finset.sdiff_inter_self_right] at this
                have hdisj : Disjoint (S \ T) (T \ S) := by
                  rw [Finset.disjoint_left]
                  intro j hj1 hj2
                  exact (Finset.mem_sdiff.mp hj1).2 (Finset.mem_sdiff.mp hj2).1
                have hsymm : symmDiff S T = (S \ T) ∪ (T \ S) := rfl
                rw [hsymm, Finset.sum_union hdisj, ← h1, ← h2]
                have h2s : ∑ j ∈ S ∩ T, (2 • diff g j) =
                    ∑ j ∈ S ∩ T, diff g j + ∑ j ∈ S ∩ T, diff g j := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun j _ => two_smul ℕ (diff g j)
                rw [h2s]; abel
              have hzero : ∑ j ∈ S ∩ T, (2 • diff g j) = 0 :=
                Finset.sum_eq_zero fun j _ => hall2 j
              rw [hzero, add_zero] at hsd
              exact hsd
            neg_mem' := by
              intro x hx
              rw [Finset.mem_coe, SigmaSet, Finset.mem_image] at hx ⊢
              rcases hx with ⟨S, _, rfl⟩
              refine ⟨S, Finset.mem_univ _, ?_⟩
              have hneg : ssum g S + ssum g S = 0 := by
                unfold ssum
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_eq_zero fun j _ => ?_
                rw [← two_smul ℕ]; exact hall2 j
              exact eq_neg_of_add_eq_zero_left hneg }
        have hK_card : Nat.card K = 2 ^ m := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          have hfilt : Finset.univ.filter (fun x : G => x ∈ K) = SigmaSet g := by
            ext x; simp [K]
          rw [hfilt, card_sigmaSet g hg]
        have hLag : Nat.card (G ⧸ K) * 2 ^ m = Fintype.card G := by
          have h1 : Nat.card (G ⧸ K) * Nat.card K = Nat.card G := by
            simpa [AddSubgroup.index_eq_card] using K.index_mul_card
          have hG : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
          rw [hK_card, hG] at h1
          exact h1
        have hq_pos : 0 < Nat.card (G ⧸ K) := Nat.card_pos
        have hq_ne1 : Nat.card (G ⧸ K) ≠ 1 := by
          intro h1; rw [h1, one_mul] at hLag; exact hEq hLag.symm
        have hq_ge2 : 2 ≤ Nat.card (G ⧸ K) := by omega
        have h2pow : 2 * 2 ^ m ≤ Fintype.card G := by
          rw [← hLag]; exact Nat.mul_le_mul_right _ hq_ge2
        omega
      · push Not at hall2
        rcases hall2 with ⟨i, h2a⟩
        have hA : (ExitSubsets g i).card ≤ Fintype.card G - 2 ^ m :=
          card_exitSubsets_le_excess g hg i
        have hC : (SameLayerSubsets g i).card ≤ 2 ^ (m - 2) :=
          card_sameLayer_le_quarter_pow hm2 g hg i h2a
        have hD : (StrictDropSubsets g i).card ≤ Fintype.card G - 2 ^ m :=
          card_strictDropSubsets_le_excess g hg i h2a
        have hpart := halfSubsets_partition_card g i
        have hpow1 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
          have : m - 1 = (m - 2) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hpow2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
          have : m = (m - 2) + 2 := by omega
          conv_lhs => rw [this, pow_add]
          rw [mul_comm]; norm_num
        omega

/-- **HEADLINE THEOREM (Cyclic Constant-Factor Lower Bound `N ≥ (9/8) · 2^(n-1)`)**:
Matching the verbatim `IsValidMod` definition from
`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`:
for every `n ≥ 3`, every `N > 0`, and every `A : Finset (ZMod N)` with `#A = n` and `IsValidMod A`,
`9 * 2 ^ (n - 1) ≤ 8 * N`. -/
theorem cyclic_min_modulus_nine_eighths_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    9 * 2 ^ (n - 1) ≤ 8 * N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_nine_eighths_gap n (by omega) g hg with ⟨hcardEq, hexp2⟩ | hbound
  · exfalso
    rw [ZMod.card] at hcardEq
    have hN_ge4 : 4 ≤ N := by
      have : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h2one := hexp2 (1 : ZMod N)
    have h2val : ((2 : ℕ) : ZMod N) = 0 := by simpa [nsmul_eq_mul] using h2one
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2val
    have hle2 : N ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · simpa [ZMod.card] using hbound

/-- Real-valued constant-factor cyclic lower bound: `(9 / 8 : ℝ) * 2^(n - 1) ≤ N`. -/
theorem cyclic_min_modulus_const_factor_real (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (9 / 8 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (N : ℝ) := by
  have h := cyclic_min_modulus_nine_eighths_gap n N hn hN A hcard hval
  have hR : (9 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (8 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- **Odd-Order Finite Abelian Group Constant-Factor Lower Bound**:
for every odd-order finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g`,
`9 * 2 ^ (n - 1) ≤ 8 * |G|`. -/
theorem odd_order_abelian_nine_eighths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    9 * 2 ^ (n - 1) ≤ 8 * Fintype.card G := by
  rcases non_elem2_abelian_nine_eighths_gap n hn g hg with ⟨hEq, _⟩ | hbound
  · exfalso
    rw [hEq] at hodd
    have heven : Even (2 ^ (n - 1)) := by
      obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
      rw [hk, pow_succ']
      exact even_two_mul _
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  · exact hbound

end ConstantFactorBound

end MinModulusGap
