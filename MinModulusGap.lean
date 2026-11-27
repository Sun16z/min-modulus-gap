import Mathlib

/-!
# Exponential-Gap Lower Bounds and 2-Torsion Quotient Reduction for the Unique Multiset-Sum Problem

This file formally proves and kernel-verifies new lower bounds and structural theorems
advancing Conjecture 1 of José A. R. Fonollosa,
*Minimum modulus for the unique multiset-sum problem* (arXiv:2607.08366, 2026),
beyond Michael Inal's general abelian bound `|G| ≥ 2^(n-1)` (2026).

## Main Results (all proved without `sorry` or custom axioms)

1. **Master Level-Drop Theorem (`level_drop`)** & **Weight Telescoping (`layer_exit_sum_le`)**
2. **$d$-to-1 Erdős–Moser Variance Theorem (`erdos_moser_d_to_one`)**
3. **Unified Finite Abelian Group Fourier–Moser Theorem (`abelian_fourier_gap_raw`)**
4. **Cyclic Group Quadratic Exponential-Gap Theorem (`cyclic_min_modulus_quadratic_gap`)**:
   Matching the verbatim `IsValidMod` definition from
   `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`:
   for every `n ≥ 3`, `N > 0`, and `A : Finset (ZMod N)` with `#A = n` and `IsValidMod A`,
   `2^(n-1) < N ∧ 2^(n-1) ≤ 18 * (n - 1)^2 * (N - 2^(n-1))`.
5. **Odd-Order Finite Abelian Group Exponential-Gap Theorem (`odd_order_abelian_gap`)**:
   for every finite abelian group `G` of odd order carrying a valid `n`-tuple (`n ≥ 3`),
   `2^(n-1) < |G| ∧ 2^(n-1) ≤ 18 * (n - 1)^2 * (|G| - 2^(n-1))`.
6. **Sharpened Chernoff–MGF Lower Bounds (`cyclic_min_modulus_mgf_gap`, `odd_order_abelian_mgf_gap`)**:
   for every `n ≥ 3`,
   `2^(n-1) + 2^(n-1) / (72 * (n - 1) * √((n - 1) * log n)) ≤ |G|`.
7. **Sharp No-Order-2-Difference Linear Gap (`no_two_torsion_diff_two_ge_three`,
   `no_two_torsion_diff_three_ge_seven`, `no_two_torsion_diff_linear_gap`)**:
   for any finite abelian group `G` carrying a valid `n`-tuple with `2 • (g i - g j) ≠ 0` (`i ≠ j`),
   `|G| ≥ 3` (`n = 2`), `|G| ≥ 7` (`n = 3`), and `|G| ≥ 2^(n-1) + 2*(n-1)` (`n ≥ 4`, sharp at `n = 4`).
8. **Iterated 2-Torsion Quotient Reduction (`iterated_two_torsion_reduction`)** &
   **Universal Non-Elementary-2 Abelian Gap (`non_elem2_abelian_gap`)**:
   for every finite abelian group `G` and valid `n`-tuple (`n ≥ 3`), either `|G| = 2^(n-1)` with
   `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n-1)`), or `min (3 * 2^(n-2)) (2^(n-1) + 2*(n-1)) ≤ |G|`;
   yielding exact independent proofs of Conjecture 1 for `n = 3` (`6 ≤ N`) and `n = 4` (`12 ≤ N`).
-/

open Finset
open scoped BigOperators ComplexConjugate

namespace MinModulusGap

/-! ### Section 1: Exact definitions matching FormalConjectures and jarfo/min-modulus -/

/-- Verbatim definition from `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`. -/
def IsValidMod {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = #A → ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a →
    ∀ a ∈ A, m a = 1

/-- Verbatim tuple definition from `jarfo/min-modulus/MinModulus/AbelianMin.lean`. -/
def ValidTuple {n : ℕ} {G : Type*} [AddCommGroup G] (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ, (∑ i, k i = n) → (∑ i, k i • g i = ∑ i, g i) → ∀ i, k i = 1

/-- Converting `IsValidMod A` (`#A = n`) into a `ValidTuple g : Fin n → ZMod N`. -/
lemma isValidMod_to_validTuple {N n : ℕ} {A : Finset (ZMod N)}
    (hcard : #A = n) (hval : IsValidMod A) :
    ∃ g : Fin n → ZMod N, Function.Injective g ∧ ValidTuple g := by
  classical
  let e : Fin n ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i => (e i).val, ?_, ?_⟩
  · intro i j hij
    exact e.injective (Subtype.ext hij)
  · intro k hk hsum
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

/-! ### Section 2: Differences, Dissociation, and Master Level-Drop Theorem -/

section CoreCombinatorics

variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-- Translated differences `a_j = g_{j+1} - g_0`. -/
def diff (g : Fin (m + 1) → G) (j : Fin m) : G := g j.succ - g 0

/-- Subset-sum map `Φ(S) = ∑_{j ∈ S} diff g j`. -/
def ssum (g : Fin (m + 1) → G) (S : Finset (Fin m)) : G := ∑ j ∈ S, diff g j

lemma ssum_eq (g : Fin (m + 1) → G) (S : Finset (Fin m)) :
    ssum g S = (∑ j ∈ S, g j.succ) - S.card • g 0 := by
  unfold ssum diff
  rw [Finset.sum_sub_distrib, Finset.sum_const]

/-- Universal rival-multiplicity criterion: no nonzero `d : Fin m → ℤ` with `∀ j, -1 ≤ d j`
and `∑ j, d j ≤ 1` satisfies `∑ j, d j • diff g j = 0`. -/
lemma no_valid_relation (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (d : Fin m → ℤ) (hd_ge : ∀ j, (-1 : ℤ) ≤ d j) (hd_sum : ∑ j, d j ≤ 1)
    (hd_rel : ∑ j, d j • diff g j = 0) : ∀ j, d j = 0 := by
  have hk_nonneg : ∀ j, (0 : ℤ) ≤ d j + 1 := fun j => by linarith [hd_ge j]
  have hk0_nonneg : (0 : ℤ) ≤ 1 - ∑ j, d j := by linarith
  let k0 : ℕ := (1 - ∑ j, d j).toNat
  let kk : Fin m → ℕ := fun j => (d j + 1).toNat
  have hk0_cast : (k0 : ℤ) = 1 - ∑ j, d j := Int.toNat_of_nonneg hk0_nonneg
  have hkk_cast : ∀ j, (kk j : ℤ) = d j + 1 := fun j => Int.toNat_of_nonneg (hk_nonneg j)
  have hcount : ∑ i : Fin (m + 1), (Fin.cons k0 kk : Fin (m + 1) → ℕ) i = m + 1 := by
    have hZ : ((∑ i : Fin (m + 1), (Fin.cons k0 kk : Fin (m + 1) → ℕ) i : ℕ) : ℤ) = (m + 1 : ℤ) := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add, Nat.cast_sum, hk0_cast, hkk_cast]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, mul_one]
      ring
    exact_mod_cast hZ
  have hsum : ∑ i : Fin (m + 1), (Fin.cons k0 kk : Fin (m + 1) → ℕ) i • g i = ∑ i, g i := by
    have hdiff_zero :
        ∑ i : Fin (m + 1), (((Fin.cons k0 kk : Fin (m + 1) → ℕ) i : ℤ) - 1) • g i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hk0_cast, hkk_cast, add_sub_cancel_right]
      have h0 : (1 - ∑ j : Fin m, d j - 1) • g 0 = -(∑ j : Fin m, d j) • g 0 := by
        congr 1; ring
      rw [h0, neg_smul, Finset.sum_smul]
      calc -(∑ j : Fin m, d j • g 0) + ∑ j : Fin m, d j • g j.succ
          = ∑ j : Fin m, (d j • g j.succ - d j • g 0) := by
            rw [Finset.sum_sub_distrib, sub_eq_neg_add]
        _ = ∑ j : Fin m, d j • diff g j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [diff, smul_sub]
        _ = 0 := hd_rel
    have hcast : ∀ i : Fin (m + 1),
        (Fin.cons k0 kk : Fin (m + 1) → ℕ) i • g i =
          (((Fin.cons k0 kk : Fin (m + 1) → ℕ) i : ℤ) - 1) • g i + g i := by
      intro i
      rw [← natCast_zsmul, sub_smul, one_smul, sub_add_cancel]
    calc ∑ i, (Fin.cons k0 kk : Fin (m + 1) → ℕ) i • g i
        = ∑ i, ((((Fin.cons k0 kk : Fin (m + 1) → ℕ) i : ℤ) - 1) • g i + g i) :=
          Finset.sum_congr rfl fun i _ => hcast i
      _ = (∑ i, (((Fin.cons k0 kk : Fin (m + 1) → ℕ) i : ℤ) - 1) • g i) + ∑ i, g i :=
          Finset.sum_add_distrib
      _ = ∑ i, g i := by rw [hdiff_zero, zero_add]
  have hall := hg (Fin.cons k0 kk) hcount hsum
  intro j
  have hj := hall j.succ
  rw [Fin.cons_succ] at hj
  have h1 : (kk j : ℤ) = 1 := by exact_mod_cast hj
  linarith [hkk_cast j]

/-- **Dissociation**: all `2^m` subset sums of the differences are distinct. -/
lemma ssum_injective (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    Function.Injective (ssum g) := by
  classical
  intro S T hST
  suffices ∀ (A B : Finset (Fin m)), A.card ≤ B.card → ssum g A = ssum g B → A = B by
    rcases le_total S.card T.card with h | h
    · exact this S T h hST
    · exact (this T S h hST.symm).symm
  intro A B hAB hcol
  let d : Fin m → ℤ := fun j => (if j ∈ A then 1 else 0) - (if j ∈ B then 1 else 0)
  have hd_ge : ∀ j, (-1 : ℤ) ≤ d j := fun j => by
    dsimp [d]; split_ifs <;> omega
  have hd_sum : ∑ j, d j ≤ 1 := by
    have : ∑ j, d j = (A.card : ℤ) - (B.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib]
    omega
  have hd_rel : ∑ j, d j • diff g j = 0 := by
    have h1 : ∑ j, d j • diff g j = ssum g A - ssum g B := by
      simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_mem, Finset.univ_inter, ssum]
    rw [h1, hcol, sub_self]
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel
  ext j
  have hj := hd0 j
  dsimp [d] at hj
  by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;> simp [ha, hb] at hj ⊢

/-- Base lower bound `2^m ≤ |G|` (Inal 2026). -/
lemma card_ge_two_pow [Fintype G] (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    2 ^ m ≤ Fintype.card G := by
  have h := Fintype.card_le_of_injective (ssum g) (ssum_injective g hg)
  simpa [Fintype.card_finset, Fintype.card_fin] using h

/-- Equality `|G| = 2^m` forces every difference to have order dividing 2. -/
lemma diff_two_smul_eq_zero_of_card_eq [Fintype G] (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hcard : Fintype.card G = 2 ^ m) (i : Fin m) : 2 • diff g i = 0 := by
  classical
  have hbij : Function.Bijective (ssum g) :=
    (Fintype.bijective_iff_injective_and_card (ssum g)).mpr
      ⟨ssum_injective g hg, by rw [Fintype.card_finset, Fintype.card_fin, hcard]⟩
  obtain ⟨T, hT⟩ := hbij.surjective (2 • diff g i)
  by_cases hTe : T = ∅
  · subst hTe; simpa [ssum] using hT.symm
  · exfalso
    by_cases hi : i ∈ T
    · have h1 : ssum g {i} = ssum g (T.erase i) := by
        have hT' : ssum g T = diff g i + ssum g (T.erase i) := by
          unfold ssum
          rw [← Finset.add_sum_erase _ _ hi]
        rw [hT', two_smul] at hT
        have h3 := add_left_cancel hT
        simpa [ssum] using h3.symm
      have heq := ssum_injective g hg h1
      have : i ∈ T.erase i := by rw [← heq]; simp
      exact (Finset.mem_erase.mp this).1 rfl
    · have hTpos : 1 ≤ T.card := Finset.one_le_card.mpr (Finset.ne_empty_iff_nonempty.mp hTe)
      let d : Fin m → ℤ := fun j => (if j = i then 2 else 0) - (if j ∈ T then 1 else 0)
      have hd_ge : ∀ j, (-1 : ℤ) ≤ d j := fun j => by dsimp [d]; split_ifs <;> omega
      have hd_sum : ∑ j, d j ≤ 1 := by
        have : ∑ j, d j = 2 - (T.card : ℤ) := by
          simp [d, Finset.sum_sub_distrib]
        omega
      have hd_rel : ∑ j, d j • diff g j = 0 := by
        have : ∑ j, d j • diff g j = (2 : ℤ) • diff g i - ssum g T := by
          simp [d, sub_smul, Finset.sum_sub_distrib, ite_smul, ssum]
        have h2z : (2 : ℤ) • diff g i = (2 : ℕ) • diff g i := by simp [two_smul]
        rw [this, h2z, ← hT, sub_self]
      have hdi := no_valid_relation g hg d hd_ge hd_sum hd_rel i
      simp [d, hi] at hdi

/-- **Master Level-Drop Theorem**: for any `i : Fin m` and `S, T ⊆ Fin m` with `i ∉ S, T`,
if `2 • diff g i + ssum g S = ssum g T`, then `T.card ≤ S.card`. -/
theorem level_drop (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {S T : Finset (Fin m)} (hiS : i ∉ S) (hiT : i ∉ T)
    (heq : 2 • diff g i + ssum g S = ssum g T) : T.card ≤ S.card := by
  classical
  by_contra hgt
  push Not at hgt
  let d : Fin m → ℤ := fun j =>
    (if j = i then 2 else 0) + (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)
  have hd_ge : ∀ j, (-1 : ℤ) ≤ d j := fun j => by
    dsimp [d]; split_ifs <;> omega
  have hd_sum : ∑ j, d j ≤ 1 := by
    have : ∑ j, d j = 2 + (S.card : ℤ) - (T.card : ℤ) := by
      simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    omega
  have hd_rel : ∑ j, d j • diff g j = 0 := by
    have : ∑ j, d j • diff g j = (2 : ℤ) • diff g i + ssum g S - ssum g T := by
      simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, ssum]
    have h2z : (2 : ℤ) • diff g i = (2 : ℕ) • diff g i := by simp [two_smul]
    rw [this, h2z, heq, sub_self]
  have hdi := no_valid_relation g hg d hd_ge hd_sum hd_rel i
  simp [d, hiS, hiT] at hdi

/-- Doubling shift avoids the `a_i`-shifted half-cube:
if `i ∉ S` and `i ∉ T`, then `2 • diff g i + ssum g S ≠ diff g i + ssum g T`. -/
lemma two_smul_ne_one_smul (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {S T : Finset (Fin m)} (hiS : i ∉ S) (hiT : i ∉ T) :
    2 • diff g i + ssum g S ≠ diff g i + ssum g T := by
  intro h
  have h1 : diff g i + ssum g S = ssum g T := by
    have : diff g i + (diff g i + ssum g S) = diff g i + ssum g T := by
      rw [← add_assoc, ← two_smul ℕ]; exact h
    exact add_left_cancel this
  have h2 : ssum g (insert i S) = ssum g T := by
    unfold ssum
    rw [Finset.sum_insert hiS]
    exact h1
  have heq := ssum_injective g hg h2
  have : i ∈ T := by rw [← heq]; exact Finset.mem_insert_self i S
  exact hiT this

/-! ### Section 3: Layer Decomposition and Weight Telescoping -/

variable [Fintype G] [DecidableEq G]

/-- The subset-sum cube `Σ = im(ssum g)`. -/
def SigmaSet (g : Fin (m + 1) → G) : Finset G :=
  Finset.univ.image (ssum g)

/-- The `k`-th layer of `Σ`. -/
def Layer (g : Fin (m + 1) → G) (k : ℕ) : Finset G :=
  (Finset.univ.filter (fun S : Finset (Fin m) => S.card = k)).image (ssum g)

/-- The half-cube `S_{-i}` (subsets avoiding `i`). -/
def HalfSubsets (i : Fin m) : Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun S : Finset (Fin m) => i ∉ S)

def HalfCube (g : Fin (m + 1) → G) (i : Fin m) : Finset G :=
  (HalfSubsets i).image (ssum g)

/-- The `k`-th layer of the half-cube `S_{-i}`. -/
def HalfLayer (g : Fin (m + 1) → G) (i : Fin m) (k : ℕ) : Finset G :=
  ((HalfSubsets i).filter (fun S => S.card = k)).image (ssum g)

/-- The exit set `A_i = {S ⊆ [m]\{i} : 2 a_i + Φ(S) ∉ S_{-i}}`. -/
def ExitSubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∉ HalfCube g i)

/-- The entry set `B_i = {T ⊆ [m]\{i} : Φ(T) - 2 a_i ∉ S_{-i}}`. -/
def EntrySubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter (fun T => ssum g T - 2 • diff g i ∉ HalfCube g i)

private lemma card_filter_add_card_filter_not' {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have := Finset.sum_filter_add_sum_filter_not s p (fun _ => (1 : ℕ))
  simpa using this

omit [Fintype G] in
lemma card_sigmaSet (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    (SigmaSet g).card = 2 ^ m := by
  rw [SigmaSet, Finset.card_image_of_injective _ (ssum_injective g hg),
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

lemma card_exitSubsets_le_excess (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (ExitSubsets g i).card ≤ Fintype.card G - 2 ^ m := by
  have hcard : ((ExitSubsets g i).image (fun S => 2 • diff g i + ssum g S)).card =
      (ExitSubsets g i).card := by
    refine Finset.card_image_of_injective _ (fun S₁ S₂ h => ?_)
    exact ssum_injective g hg (add_left_cancel h)
  have hsub : (ExitSubsets g i).image (fun S => 2 • diff g i + ssum g S) ⊆
      Finset.univ \ SigmaSet g := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [ExitSubsets, Finset.mem_filter] at hS
    obtain ⟨hS_half, hS_not⟩ := hS
    have hiS : i ∉ S := (Finset.mem_filter.mp hS_half).2
    intro hmem
    rw [SigmaSet, Finset.mem_image] at hmem
    obtain ⟨T, _, hT⟩ := hmem
    by_cases hiT : i ∈ T
    · have hT' : ssum g T = diff g i + ssum g (T.erase i) := by
        unfold ssum; rw [← Finset.add_sum_erase _ _ hiT]
      rw [hT'] at hT
      exact two_smul_ne_one_smul g hg i hiS (Finset.notMem_erase i T) hT.symm
    · apply hS_not
      rw [HalfCube, Finset.mem_image]
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiT⟩, hT⟩
  have hle := Finset.card_le_card hsub
  rw [hcard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
    card_sigmaSet g hg] at hle
  exact hle

omit [Fintype G] in
/-- Bijection between staying half-subsets `X_i` and image half-subsets `Y_i` shows
`|ExitSubsets| = |EntrySubsets|` and telescopes the weight sum. -/
lemma exit_entry_card_and_weight (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (EntrySubsets g i).card = (ExitSubsets g i).card ∧
    ∑ S ∈ (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i),
      (S.card : ℤ) -
    ∑ T ∈ (HalfSubsets i).filter (fun T => ssum g T - 2 • diff g i ∈ HalfCube g i),
      (T.card : ℤ) =
    ∑ T ∈ EntrySubsets g i, (T.card : ℤ) - ∑ S ∈ ExitSubsets g i, (S.card : ℤ) := by
  let X := (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)
  let Y := (HalfSubsets i).filter (fun T => ssum g T - 2 • diff g i ∈ HalfCube g i)
  have hXY_card : X.card = Y.card := by
    refine Finset.card_bij
      (fun S hS => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hS).2))
      ?_ ?_ ?_
    · intro S hS
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS).2)
      refine Finset.mem_filter.mpr ⟨hspec.1, ?_⟩
      change ssum g _ - 2 • diff g i ∈ (HalfSubsets i).image (ssum g)
      rw [Finset.mem_image]
      refine ⟨S, (Finset.mem_filter.mp hS).1, ?_⟩
      rw [hspec.2, add_sub_cancel_left]
    · intro S₁ hS₁ S₂ hS₂ heq
      have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₁).2)).2
      have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS₂).2)).2
      rw [heq] at hs1
      exact ssum_injective g hg (add_left_cancel (hs1.symm.trans hs2))
    · intro T hT
      obtain ⟨S, hS_half, hS_eq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).2
      have hS_in_X : S ∈ X := by
        refine Finset.mem_filter.mpr ⟨hS_half, ?_⟩
        change 2 • diff g i + ssum g S ∈ (HalfSubsets i).image (ssum g)
        rw [Finset.mem_image]
        refine ⟨T, (Finset.mem_filter.mp hT).1, ?_⟩
        rw [hS_eq, add_sub_cancel]
      refine ⟨S, hS_in_X, ?_⟩
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hS_in_X).2)
      have hss : ssum g (Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hS_in_X).2)) =
          ssum g T := by
        rw [hspec.2, hS_eq, add_sub_cancel]
      exact ssum_injective g hg hss
  have hpartX : X.card + (ExitSubsets g i).card = (HalfSubsets i).card :=
    card_filter_add_card_filter_not' _ _
  have hpartY : Y.card + (EntrySubsets g i).card = (HalfSubsets i).card :=
    card_filter_add_card_filter_not' _ _
  have hsumX : ∑ S ∈ X, (S.card : ℤ) + ∑ S ∈ ExitSubsets g i, (S.card : ℤ) =
      ∑ S ∈ HalfSubsets i, (S.card : ℤ) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hsumY : ∑ T ∈ Y, (T.card : ℤ) + ∑ T ∈ EntrySubsets g i, (T.card : ℤ) =
      ∑ T ∈ HalfSubsets i, (T.card : ℤ) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  exact ⟨by omega, by linarith⟩

omit [Fintype G] in
/-- **Weight Telescoping Bound**: the sum of layer boundary sizes across all layers `k < m`
is at most `|ExitSubsets| + ∑_{T ∈ Entry} |T| - ∑_{S ∈ Exit} |S|`. -/
theorem layer_exit_sum_le_weight_drop (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    (∑ k ∈ Finset.range m,
      (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℤ) ≤
    (ExitSubsets g i).card +
      (∑ T ∈ EntrySubsets g i, (T.card : ℤ) - ∑ S ∈ ExitSubsets g i, (S.card : ℤ)) := by
  let X := (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)
  let Y := (HalfSubsets i).filter (fun T => ssum g T - 2 • diff g i ∈ HalfCube g i)
  have hlayer_eq : ∀ k ∈ Finset.range m,
      (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card =
      (((HalfSubsets i).filter (fun S => S.card = k)).filter
        (fun S => 2 • diff g i + ssum g S ∉ HalfLayer g i k)).card := by
    intro k _
    refine (Finset.card_bij (fun S _ => 2 • diff g i + ssum g S) ?_ ?_ ?_).symm
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_filter] at hS
      rw [Finset.mem_sdiff, Finset.mem_image]
      refine ⟨⟨ssum g S, ?_, rfl⟩, hS.2⟩
      rw [HalfLayer, Finset.mem_image]
      exact ⟨S, Finset.mem_filter.mpr hS.1, rfl⟩
    · intro S₁ _ S₂ _ h
      exact ssum_injective g hg (add_left_cancel h)
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_image] at hx
      obtain ⟨⟨y, hy, rfl⟩, hnot⟩ := hx
      rw [HalfLayer, Finset.mem_image] at hy
      obtain ⟨S, hS, rfl⟩ := hy
      exact ⟨S, Finset.mem_filter.mpr ⟨hS, hnot⟩, rfl⟩
  have hsum_bad :
      ∑ k ∈ Finset.range m,
        (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card =
      ((HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∉ HalfLayer g i S.card)).card := by
    rw [Finset.sum_congr rfl hlayer_eq]
    have hcard_lt : ∀ S ∈ HalfSubsets i, S.card ∈ Finset.range m := by
      intro S hS
      rw [Finset.mem_range]
      have hiS : i ∉ S := (Finset.mem_filter.mp hS).2
      have hsub : S ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun hji => hiS (hji ▸ hj), Finset.mem_univ j⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hm : 0 < m := Fin.pos i
      omega
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨k, _, ⟨hS, rfl⟩, hnot⟩
        exact ⟨hS, hnot⟩
      · rintro ⟨hS, hnot⟩
        exact ⟨S.card, hcard_lt S hS, ⟨hS, rfl⟩, hnot⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [← Nat.cast_sum, hsum_bad]
  let bad := (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∉ HalfLayer g i S.card)
  have hsplit : (bad.card : ℤ) =
      (bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)).card +
      (bad.filter (fun S => 2 • diff g i + ssum g S ∉ HalfCube g i)).card := by
    exact_mod_cast (card_filter_add_card_filter_not' bad _).symm
  have hpart2 : (bad.filter (fun S => 2 • diff g i + ssum g S ∉ HalfCube g i)).card ≤
      (ExitSubsets g i).card := by
    refine Finset.card_le_card (fun S hS => ?_)
    rw [Finset.mem_filter, Finset.mem_filter] at hS
    exact Finset.mem_filter.mpr ⟨hS.1.1, hS.2⟩
  let f : Finset (Fin m) → Finset (Fin m) := fun S =>
    if hS : 2 • diff g i + ssum g S ∈ HalfCube g i then
      Classical.choose (Finset.mem_image.mp hS)
    else S
  have hf_spec : ∀ S ∈ X, f S ∈ HalfSubsets i ∧ ssum g (f S) = 2 • diff g i + ssum g S := by
    intro S hS
    have hmem : 2 • diff g i + ssum g S ∈ HalfCube g i := (Finset.mem_filter.mp hS).2
    simp only [f, hmem, ↓reduceDIte]
    exact Classical.choose_spec (Finset.mem_image.mp hmem)
  have hf_le : ∀ S ∈ X, ((f S).card : ℤ) ≤ (S.card : ℤ) := by
    intro S hS
    have hiS : i ∉ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have hfs := hf_spec S hS
    have hifS : i ∉ f S := (Finset.mem_filter.mp hfs.1).2
    exact_mod_cast level_drop g hg i hiS hifS hfs.2.symm
  have hf_lt : ∀ S ∈ bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i),
      (1 : ℤ) ≤ (S.card : ℤ) - ((f S).card : ℤ) := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_filter] at hS
    have hSX : S ∈ X := Finset.mem_filter.mpr ⟨hS.1.1, hS.2⟩
    have hle := hf_le S hSX
    have hne : (f S).card ≠ S.card := by
      intro heq
      apply hS.1.2
      rw [HalfLayer, Finset.mem_image]
      exact ⟨f S, Finset.mem_filter.mpr ⟨(hf_spec S hSX).1, heq⟩, (hf_spec S hSX).2⟩
    omega
  have hpart1 : ((bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)).card : ℤ) ≤
      ∑ S ∈ X, ((S.card : ℤ) - ((f S).card : ℤ)) := by
    have hsubX : bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i) ⊆ X := by
      intro S hS
      rw [Finset.mem_filter, Finset.mem_filter] at hS
      exact Finset.mem_filter.mpr ⟨hS.1.1, hS.2⟩
    calc ((bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)).card : ℤ)
        = ∑ _S ∈ bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i), (1 : ℤ) := by simp
      _ ≤ ∑ S ∈ bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i),
            ((S.card : ℤ) - ((f S).card : ℤ)) :=
          Finset.sum_le_sum hf_lt
      _ ≤ ∑ S ∈ X, ((S.card : ℤ) - ((f S).card : ℤ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubX (fun S hS _ => by linarith [hf_le S hS])
  have hsum_f : ∑ S ∈ X, ((f S).card : ℤ) = ∑ T ∈ Y, (T.card : ℤ) := by
    refine Finset.sum_bij (fun S _ => f S) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro S hS
      have hfs := hf_spec S hS
      refine Finset.mem_filter.mpr ⟨hfs.1, ?_⟩
      change ssum g (f S) - 2 • diff g i ∈ (HalfSubsets i).image (ssum g)
      rw [Finset.mem_image]
      exact ⟨S, (Finset.mem_filter.mp hS).1, by rw [hfs.2, add_sub_cancel_left]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (hf_spec S₁ hS₁).2
      have h2 := (hf_spec S₂ hS₂).2
      rw [heq] at h1
      exact ssum_injective g hg (add_left_cancel (h1.symm.trans h2))
    · intro T hT
      obtain ⟨S, hSh, hSeq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hT).2
      have hSX : S ∈ X := Finset.mem_filter.mpr ⟨hSh, Finset.mem_image.mpr
        ⟨T, (Finset.mem_filter.mp hT).1, by rw [hSeq, add_sub_cancel]⟩⟩
      refine ⟨S, hSX, ?_⟩
      have hfs := (hf_spec S hSX).2
      rw [hSeq, add_sub_cancel] at hfs
      exact ssum_injective g hg hfs
  rw [Finset.sum_sub_distrib, hsum_f] at hpart1
  have htel := (exit_entry_card_and_weight g hg i).2
  linarith [hsplit, show ((bad.filter (fun S => 2 • diff g i + ssum g S ∉ HalfCube g i)).card : ℤ) ≤
    (ExitSubsets g i).card from by exact_mod_cast hpart2]

omit [Fintype G] in
/-- Elementary `m * e_i` corollary of Weight Telescoping. -/
theorem layer_exit_sum_le (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) :
    ∑ k ∈ Finset.range m,
      (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card ≤
    m * (ExitSubsets g i).card := by
  have h1 := layer_exit_sum_le_weight_drop g hg i
  have hcard_eq := (exit_entry_card_and_weight g hg i).1
  have hT_le : ∑ T ∈ EntrySubsets g i, (T.card : ℤ) ≤ (m - 1 : ℤ) * (EntrySubsets g i).card := by
    have hbound : ∀ T ∈ EntrySubsets g i, (T.card : ℤ) ≤ (m : ℤ) - 1 := by
      intro T hT
      have hiT : i ∉ T := (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hsub : T ⊆ Finset.univ.erase i := fun j hj =>
        Finset.mem_erase.mpr ⟨fun hji => hiT (hji ▸ hj), Finset.mem_univ j⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
      have hm : 1 ≤ m := Fin.pos i
      omega
    calc ∑ T ∈ EntrySubsets g i, (T.card : ℤ)
        ≤ ∑ _T ∈ EntrySubsets g i, ((m : ℤ) - 1) := Finset.sum_le_sum hbound
      _ = ((m : ℤ) - 1) * (EntrySubsets g i).card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_nonneg : (0 : ℤ) ≤ ∑ S ∈ ExitSubsets g i, (S.card : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hZ : (∑ k ∈ Finset.range m,
      (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℤ) ≤
      (m : ℤ) * (ExitSubsets g i).card := by
    rw [hcard_eq] at hT_le
    linarith
  exact_mod_cast hZ

end CoreCombinatorics

/-! ### Section 4: $d$-to-1 Erdős–Moser Variance Inequality and Central Binomial Bound -/

/-- Central binomial bound `(2*m + 1) * (choose (2*m) m)^2 ≤ 16^m`. -/
lemma central_binom_sq_le (m : ℕ) : (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hrec : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h1 : Nat.choose (2 * (k + 1)) (k + 1) =
          Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm_add (a := k + 1) (b := k)
        simpa [show k + 1 + k = 2 * k + 1 by omega] using this
      rw [h1, hsym, ← two_mul]
      have h3 : (2 * k + 1) * Nat.choose (2 * k) k =
          Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (2 * k) k
      rw [hsym] at h3
      linarith
    have hsq : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) ≤
        (k + 1) ^ 2 * 16 ^ (k + 1) := by
      have hlhs : (k + 1) ^ 2 * ((2 * (k + 1) + 1) * (Nat.choose (2 * (k + 1)) (k + 1)) ^ 2) =
          (2 * k + 3) * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 := by ring
      rw [hlhs, hrec]
      have hstep : (2 * k + 3) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 =
          4 * (2 * k + 1) * (2 * k + 3) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2) := by ring
      rw [hstep]
      have hpoly : 4 * (2 * k + 1) * (2 * k + 3) ≤ 16 * (k + 1) ^ 2 := by nlinarith
      calc 4 * (2 * k + 1) * (2 * k + 3) * ((2 * k + 1) * (Nat.choose (2 * k) k) ^ 2)
          ≤ 16 * (k + 1) ^ 2 * 16 ^ k := Nat.mul_le_mul hpoly ih
        _ = (k + 1) ^ 2 * 16 ^ (k + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hsq (by positivity)

/-- For `m ≥ 8`, `4 * choose (2*m) m ≤ 4^m`. -/
lemma four_mul_central_binom_le {m : ℕ} (hm : 8 ≤ m) :
    4 * Nat.choose (2 * m) m ≤ 4 ^ m := by
  have h1 := central_binom_sq_le m
  have h2 : (4 * Nat.choose (2 * m) m) ^ 2 ≤ (4 ^ m) ^ 2 := by
    calc (4 * Nat.choose (2 * m) m) ^ 2
        = 16 * (Nat.choose (2 * m) m) ^ 2 := by ring
      _ ≤ (2 * m + 1) * (Nat.choose (2 * m) m) ^ 2 :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ 16 ^ m := h1
      _ = (4 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  by_contra hgt
  push Not at hgt
  have := Nat.pow_lt_pow_left hgt (by decide : 2 ≠ 0)
  omega

/-- Open-interval integer counting: at most `r` integers `v` satisfy `|2 * v - y| < r`. -/
lemma card_int_in_open_ball_le (S : Finset ℤ) (y : ℝ) (r : ℕ)
    (hS : ∀ v ∈ S, |(2 * (v : ℝ) - y)| < (r : ℝ)) : S.card ≤ r := by
  by_cases hne : S.Nonempty
  · let vmin := S.min' hne
    let vmax := S.max' hne
    have hmin_mem : vmin ∈ S := S.min'_mem hne
    have hmax_mem : vmax ∈ S := S.max'_mem hne
    have hsub : S ⊆ Finset.Icc vmin vmax := fun v hv =>
      Finset.mem_Icc.mpr ⟨S.min'_le v hv, S.le_max' v hv⟩
    have hcard_le : S.card ≤ (Finset.Icc vmin vmax).card := Finset.card_le_card hsub
    have hmin_lt := abs_lt.mp (hS vmin hmin_mem)
    have hmax_lt := abs_lt.mp (hS vmax hmax_mem)
    have hdiff_R : (vmax : ℝ) - (vmin : ℝ) < (r : ℝ) := by linarith
    have hdiff_Z : vmax - vmin < (r : ℤ) := by exact_mod_cast hdiff_R
    have hIcc : (Finset.Icc vmin vmax).card = (vmax + 1 - vmin).toNat := Int.card_Icc vmin vmax
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Exact variance identity on `{0, 1}^m`:
`∑_{S ⊆ Fin m} (2 * (∑ i ∈ S, c i) - ∑ i, c i)^2 = 2^m * ∑ i, (c i)^2`. -/
lemma hypercube_variance_identity {m : ℕ} (c : Fin m → ℝ) :
    ∑ S : Finset (Fin m), (2 * (∑ i ∈ S, c i) - ∑ i, c i) ^ 2 =
      (2 : ℝ) ^ m * ∑ i : Fin m, (c i) ^ 2 := by
  classical
  have hrewrite : ∀ S : Finset (Fin m),
      2 * (∑ i ∈ S, c i) - ∑ i, c i = ∑ i : Fin m, (if i ∈ S then (1 : ℝ) else -1) * c i := by
    intro S
    have h1 : ∑ i : Fin m, (if i ∈ S then (1 : ℝ) else -1) * c i =
        ∑ i : Fin m, ((if i ∈ S then (2 : ℝ) * c i else 0) - c i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
  simp_rw [hrewrite, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin m))))]
  have hcross : ∀ i j : Fin m,
      ∑ S : Finset (Fin m),
        ((if i ∈ S then (1 : ℝ) else -1) * c i) * ((if j ∈ S then (1 : ℝ) else -1) * c j) =
      if i = j then (2 : ℝ) ^ m * (c i * c i) else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have hterm : ∀ S : Finset (Fin m),
          ((if i ∈ S then (1 : ℝ) else -1) * c i) * ((if i ∈ S then (1 : ℝ) else -1) * c i) =
            c i * c i := fun S => by split_ifs <;> ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    · let swap : Finset (Fin m) → Finset (Fin m) := fun S =>
        if i ∈ S then S.erase i else insert i S
      have hswap_inv : ∀ S, swap (swap S) = S := by
        intro S
        dsimp [swap]
        by_cases hi : i ∈ S
        · simp [hi, Finset.insert_erase hi]
        · simp [hi, Finset.erase_insert hi]
      have hswap_neg : ∀ S,
          ((if i ∈ swap S then (1 : ℝ) else -1) * c i) *
            ((if j ∈ swap S then (1 : ℝ) else -1) * c j) =
          -(((if i ∈ S then (1 : ℝ) else -1) * c i) *
            ((if j ∈ S then (1 : ℝ) else -1) * c j)) := by
        intro S
        dsimp [swap]
        by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
          simp [hi, hj, Ne.symm hij]
      have hsum_eq :
          ∑ S : Finset (Fin m),
            ((if i ∈ S then (1 : ℝ) else -1) * c i) * ((if j ∈ S then (1 : ℝ) else -1) * c j) =
          ∑ S : Finset (Fin m),
            ((if i ∈ swap S then (1 : ℝ) else -1) * c i) *
              ((if j ∈ swap S then (1 : ℝ) else -1) * c j) := by
        refine (Finset.sum_bij (fun S _ => swap S) (fun _ _ => Finset.mem_univ _)
          (fun S₁ _ S₂ _ h => by rw [← hswap_inv S₁, ← hswap_inv S₂, h])
          (fun S _ => ⟨swap S, Finset.mem_univ _, hswap_inv S⟩)
          (fun _ _ => rfl)).symm
      have hsum_neg :
          ∑ S : Finset (Fin m),
            ((if i ∈ swap S then (1 : ℝ) else -1) * c i) *
              ((if j ∈ swap S then (1 : ℝ) else -1) * c j) =
          -(∑ S : Finset (Fin m),
            ((if i ∈ S then (1 : ℝ) else -1) * c i) *
              ((if j ∈ S then (1 : ℝ) else -1) * c j)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun S _ => hswap_neg S
      linarith
  calc ∑ i : Fin m, ∑ j : Fin m, ∑ S : Finset (Fin m),
        ((if i ∈ S then (1 : ℝ) else -1) * c i) * ((if j ∈ S then (1 : ℝ) else -1) * c j)
      = ∑ i : Fin m, ∑ j : Fin m, if i = j then (2 : ℝ) ^ m * (c i * c i) else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hcross i j
    _ = ∑ i : Fin m, (2 : ℝ) ^ m * (c i * c i) := by
          refine Finset.sum_congr rfl fun i _ => by simp

/-- Layer-cake lower bound for `z^2`: for `z ≥ 0` and any `R : ℕ`,
`∑ r ∈ range R, (2*r + 1) * 1_{z ≥ r + 1} ≤ z^2`. -/
lemma sq_ge_layer_cake (z : ℝ) (hz : 0 ≤ z) (R : ℕ) :
    ∑ r ∈ Finset.range R, (if ((r + 1 : ℕ) : ℝ) ≤ z then (2 * (r : ℝ) + 1) else 0) ≤ z ^ 2 := by
  induction R with
  | zero => simp; positivity
  | succ R ih =>
    rw [Finset.sum_range_succ]
    by_cases hR : ((R + 1 : ℕ) : ℝ) ≤ z
    · simp only [hR, ↓reduceIte]
      have hall : ∀ r ∈ Finset.range R,
          (if ((r + 1 : ℕ) : ℝ) ≤ z then (2 * (r : ℝ) + 1) else 0) = 2 * (r : ℝ) + 1 := by
        intro r hr
        rw [Finset.mem_range] at hr
        have hle : ((r + 1 : ℕ) : ℝ) ≤ z := by
          have : ((r + 1 : ℕ) : ℝ) ≤ ((R + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show r + 1 ≤ R + 1 by omega)
          linarith
        simp only [hle, ↓reduceIte]
      rw [Finset.sum_congr rfl hall]
      have hsq : ∑ r ∈ Finset.range R, (2 * (r : ℝ) + 1) + (2 * (R : ℝ) + 1) =
          ((R + 1 : ℕ) : ℝ) ^ 2 := by
        clear hR hall ih
        induction R with
        | zero => simp
        | succ k ihk =>
          rw [Finset.sum_range_succ, ihk]
          push_cast
          ring
      rw [hsq]
      nlinarith
    · simp only [hR, ↓reduceIte, add_zero]
      exact ih

/-- Closed-form weighted arithmetic sum `∑_{r=0}^{R-1} (2r+1) * (M - (r+1)*d)`. -/
lemma layer_cake_weighted_sum (R : ℕ) (M d : ℝ) :
    6 * ∑ r ∈ Finset.range R, (2 * (r : ℝ) + 1) * (M - ((r + 1 : ℕ) : ℝ) * d) =
      6 * M * (R : ℝ) ^ 2 - d * (R : ℝ) * ((R : ℝ) + 1) * (4 * (R : ℝ) - 1) := by
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Polynomial positivity for the `1/8` constant:
for `R ≥ 1` (`R : ℕ`) and `θ ∈ [0, 1]` with `R + θ ≥ 4/3`,
`6*(R+θ)*R^2 - R*(R+1)*(4*R-1) ≥ (3/4)*(R+θ)^3`. -/
lemma poly_eighth_bound (R : ℕ) (hR : 1 ≤ R) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hge : (4 : ℝ) / 3 ≤ (R : ℝ) + θ) :
    3 * ((R : ℝ) + θ) ^ 3 ≤
      4 * (6 * ((R : ℝ) + θ) * (R : ℝ) ^ 2 - (R : ℝ) * ((R : ℝ) + 1) * (4 * (R : ℝ) - 1)) := by
  rcases eq_or_lt_of_le hR with rfl | hR2
  · push_cast at hge ⊢
    have hfact :
        4 * (6 * (1 + θ) * 1 ^ 2 - 1 * (1 + 1) * (4 * 1 - 1)) - 3 * (1 + θ) ^ 3 =
          3 * (1 - θ) * (θ ^ 2 + 4 * θ - 1) := by ring
    have h1 : 0 ≤ 1 - θ := by linarith
    have h2 : 0 ≤ θ ^ 2 + 4 * θ - 1 := by nlinarith
    nlinarith
  · have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
    set u : ℝ := (R : ℝ) - 2
    have hu : 0 ≤ u := by linarith
    have hRu : (R : ℝ) = u + 2 := by ring
    rw [hRu]
    have hexp :
        4 * (6 * (u + 2 + θ) * (u + 2) ^ 2 - (u + 2) * (u + 2 + 1) * (4 * (u + 2) - 1)) -
          3 * (u + 2 + θ) ^ 3 =
        5 * u ^ 3 + (18 + 15 * θ) * u ^ 2 + (16 + 60 * θ - 9 * θ ^ 2) * u +
          3 * θ * (20 - 6 * θ - θ ^ 2) := by ring
    have ht1 : 0 ≤ 5 * u ^ 3 := by positivity
    have ht2 : 0 ≤ (18 + 15 * θ) * u ^ 2 := mul_nonneg (by linarith) (sq_nonneg u)
    have ht3 : 0 ≤ (16 + 60 * θ - 9 * θ ^ 2) * u := mul_nonneg (by nlinarith) hu
    have ht4 : 0 ≤ 3 * θ * (20 - 6 * θ - θ ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- **$d$-to-1 Erdős–Moser Variance Theorem**:
if `c : Fin m → ℤ` has every integer value hit at most `d` times by subset sums
and `4 * d ≤ 3 * 2^m`, then `8 * d^2 * ∑ i, (c i)^2 ≥ 4^m`. -/
theorem erdos_moser_d_to_one {m d : ℕ} (hd : 0 < d) (hd_le : 4 * d ≤ 3 * 2 ^ m)
    (c : Fin m → ℤ)
    (hmult : ∀ v : ℤ, ((Finset.univ : Finset (Finset (Fin m))).filter
      (fun S => ∑ i ∈ S, c i = v)).card ≤ d) :
    ((4 : ℝ) ^ m) ≤ 8 * (d : ℝ) ^ 2 * ∑ i : Fin m, ((c i : ℝ)) ^ 2 := by
  classical
  let M : ℕ := 2 ^ m
  let R : ℕ := M / d
  let r0 : ℕ := M % d
  have hMR : M = R * d + r0 := by
    have := Nat.div_add_mod M d
    rw [mul_comm] at this
    exact this.symm
  have hr0_lt : r0 < d := Nat.mod_lt M hd
  have hR_pos : 1 ≤ R := by
    have : d ≤ M := by omega
    exact Nat.div_pos this hd
  let y : ℝ := ∑ i : Fin m, (c i : ℝ)
  have hvar : (M : ℝ) * ∑ i : Fin m, ((c i : ℝ)) ^ 2 =
      ∑ S : Finset (Fin m), (2 * (∑ i ∈ S, (c i : ℝ)) - y) ^ 2 := by
    simpa [M, y, Nat.cast_pow, Nat.cast_ofNat] using
      (hypercube_variance_identity (fun i => (c i : ℝ))).symm
  have hlc : ∑ r ∈ Finset.range R,
      (2 * (r : ℝ) + 1) *
        (((Finset.univ : Finset (Finset (Fin m))).filter
          (fun S => ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|)).card : ℝ) ≤
      ∑ S : Finset (Fin m), (2 * (∑ i ∈ S, (c i : ℝ)) - y) ^ 2 := by
    have h1 : ∀ S : Finset (Fin m),
        ∑ r ∈ Finset.range R,
          (if ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y| then (2 * (r : ℝ) + 1) else 0) ≤
        (2 * (∑ i ∈ S, (c i : ℝ)) - y) ^ 2 := by
      intro S
      have := sq_ge_layer_cake |2 * (∑ i ∈ S, (c i : ℝ)) - y| (abs_nonneg _) R
      simpa [sq_abs] using this
    calc ∑ r ∈ Finset.range R,
          (2 * (r : ℝ) + 1) *
            (((Finset.univ : Finset (Finset (Fin m))).filter
              (fun S => ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|)).card : ℝ)
        = ∑ r ∈ Finset.range R, ∑ S : Finset (Fin m),
            (if ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y| then (2 * (r : ℝ) + 1) else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ S : Finset (Fin m), ∑ r ∈ Finset.range R,
            (if ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y| then (2 * (r : ℝ) + 1) else 0) :=
          Finset.sum_comm
      _ ≤ ∑ S : Finset (Fin m), (2 * (∑ i ∈ S, (c i : ℝ)) - y) ^ 2 :=
          Finset.sum_le_sum fun S _ => h1 S
  have htail : ∀ r ∈ Finset.range R,
      (M : ℝ) - ((r + 1 : ℕ) : ℝ) * (d : ℝ) ≤
      (((Finset.univ : Finset (Finset (Fin m))).filter
        (fun S => ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|)).card : ℝ) := by
    intro r _
    let smallS := (Finset.univ : Finset (Finset (Fin m))).filter
      (fun S => |2 * (∑ i ∈ S, (c i : ℝ)) - y| < ((r + 1 : ℕ) : ℝ))
    let smallV := smallS.image (fun S => ∑ i ∈ S, c i)
    have hV_le : smallV.card ≤ r + 1 := by
      refine card_int_in_open_ball_le smallV y (r + 1) fun v hv => ?_
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hv
      have hS' := (Finset.mem_filter.mp hS).2
      simpa [Int.cast_sum] using hS'
    have hsmall_le : smallS.card ≤ (r + 1) * d := by
      have hfib : smallS.card = ∑ v ∈ smallV,
          (smallS.filter (fun S => ∑ i ∈ S, c i = v)).card := by
        simpa [smallV] using Finset.card_eq_sum_card_image (fun S : Finset (Fin m) => ∑ i ∈ S, c i) smallS
      rw [hfib]
      calc ∑ v ∈ smallV, (smallS.filter (fun S => ∑ i ∈ S, c i = v)).card
          ≤ ∑ v ∈ smallV, ((Finset.univ : Finset (Finset (Fin m))).filter
              (fun S => ∑ i ∈ S, c i = v)).card :=
            Finset.sum_le_sum fun v _ => Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        _ ≤ ∑ _v ∈ smallV, d := Finset.sum_le_sum fun v _ => hmult v
        _ = smallV.card * d := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (r + 1) * d := Nat.mul_le_mul_right d hV_le
    have hcomp :
        ((Finset.univ : Finset (Finset (Fin m))).filter
          (fun S => ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|)).card +
        smallS.card = M := by
      have h1 := card_filter_add_card_filter_not'
        (s := (Finset.univ : Finset (Finset (Fin m))))
        (p := fun S => ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|)
      have h2 : (Finset.univ.filter (fun S : Finset (Fin m) =>
          ¬ (((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|))) = smallS := by
        ext S; simp [smallS, not_le]
      rw [h2] at h1
      simpa [M, Fintype.card_finset, Fintype.card_fin] using h1
    have hcompR : (((Finset.univ : Finset (Finset (Fin m))).filter
          (fun S => ((r + 1 : ℕ) : ℝ) ≤ |2 * (∑ i ∈ S, (c i : ℝ)) - y|)).card : ℝ) +
        (smallS.card : ℝ) = (M : ℝ) := by exact_mod_cast hcomp
    have hsmallR : (smallS.card : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast hsmall_le
    linarith
  have hsum_ge : ∑ r ∈ Finset.range R, (2 * (r : ℝ) + 1) * ((M : ℝ) - ((r + 1 : ℕ) : ℝ) * (d : ℝ)) ≤
      (M : ℝ) * ∑ i : Fin m, ((c i : ℝ)) ^ 2 := by
    rw [hvar]
    exact le_trans (Finset.sum_le_sum fun r hr =>
      mul_le_mul_of_nonneg_left (htail r hr) (by positivity)) hlc
  have hclosed := layer_cake_weighted_sum R (M : ℝ) (d : ℝ)
  set θ : ℝ := (r0 : ℝ) / (d : ℝ)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one hd_posR]
    exact_mod_cast le_of_lt hr0_lt
  have hMd : (M : ℝ) = ((R : ℝ) + θ) * (d : ℝ) := by
    have hMR' : (M : ℝ) = (R : ℝ) * (d : ℝ) + (r0 : ℝ) := by exact_mod_cast hMR
    rw [hMR']; dsimp [θ]; field_simp [ne_of_gt hd_posR]
  have hge43 : (4 : ℝ) / 3 ≤ (R : ℝ) + θ := by
    have h43 : (4 : ℝ) * (d : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hd_le
    rw [hMd] at h43
    nlinarith
  have hpoly := poly_eighth_bound R hR_pos θ hθ0 hθ1 hge43
  have hM3 : (M : ℝ) ^ 3 / (8 * (d : ℝ) ^ 2) ≤ (M : ℝ) * ∑ i : Fin m, ((c i : ℝ)) ^ 2 := by
    have hA : (M : ℝ) ^ 3 = ((R : ℝ) + θ) ^ 3 * (d : ℝ) ^ 3 := by rw [hMd]; ring
    have hB : 6 * (M : ℝ) * (R : ℝ) ^ 2 - (d : ℝ) * (R : ℝ) * ((R : ℝ) + 1) * (4 * (R : ℝ) - 1) =
        (d : ℝ) * (6 * ((R : ℝ) + θ) * (R : ℝ) ^ 2 - (R : ℝ) * ((R : ℝ) + 1) * (4 * (R : ℝ) - 1)) := by
      rw [hMd]; ring
    have hC : 3 * ((R : ℝ) + θ) ^ 3 * (d : ℝ) ≤
        24 * ((M : ℝ) * ∑ i : Fin m, ((c i : ℝ)) ^ 2) := by
      have h1 : 3 * ((R : ℝ) + θ) ^ 3 * (d : ℝ) ≤
          4 * ((d : ℝ) * (6 * ((R : ℝ) + θ) * (R : ℝ) ^ 2 -
            (R : ℝ) * ((R : ℝ) + 1) * (4 * (R : ℝ) - 1))) := by
        nlinarith [hpoly, hd_posR]
      rw [← hB, ← hclosed] at h1
      linarith
    rw [hA, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ) ^ 2)]
    have hD : ((R : ℝ) + θ) ^ 3 * (d : ℝ) ^ 3 = (d : ℝ) ^ 2 * (((R : ℝ) + θ) ^ 3 * (d : ℝ)) := by ring
    nlinarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMsq : (M : ℝ) ^ 2 = (4 : ℝ) ^ m := by
    dsimp [M]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hfin : (M : ℝ) ^ 3 ≤ (M : ℝ) * (8 * (d : ℝ) ^ 2 * ∑ i : Fin m, ((c i : ℝ)) ^ 2) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (d : ℝ) ^ 2)] at hM3
    linarith
  have hfin2 : (M : ℝ) ^ 2 ≤ 8 * (d : ℝ) ^ 2 * ∑ i : Fin m, ((c i : ℝ)) ^ 2 := by
    nlinarith
  rwa [hMsq] at hfin2

/-! ### Section 5: Fourier Identity, Parallelogram Bound, and Unified Abelian Gap Theorem -/

section FourierAbelian

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Exact Fourier identity for the shift-difference size `|(s + L) \ L|` in any finite abelian group `G`. -/
lemma fourier_shift_diff_card (L : Finset G) (s : G) :
    (Fintype.card G : ℝ) * (((L.image (fun x => s + x)) \ L).card : ℝ) =
      ∑ ψ : AddChar G ℂ, (1 - (ψ s).re) * ‖∑ x ∈ L, ψ x‖ ^ 2 := by
  -- First compute `∑ ψ, ψ s * (∑ x ∈ L, ψ x) * conj (∑ y ∈ L, ψ y)` in `ℂ`.
  have hcomp : ∀ t : G,
      ∑ ψ : AddChar G ℂ, ψ t * ((∑ x ∈ L, ψ x) * starRingEnd ℂ (∑ y ∈ L, ψ y)) =
        (Fintype.card G : ℂ) * (((L.image (fun x => t + x)) ∩ L).card : ℂ) := by
    intro t
    have hexp : ∀ ψ : AddChar G ℂ,
        ψ t * ((∑ x ∈ L, ψ x) * starRingEnd ℂ (∑ y ∈ L, ψ y)) =
          ∑ x ∈ L, ∑ y ∈ L, ψ (t + x - y) := by
      intro ψ
      rw [map_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hconj : starRingEnd ℂ (ψ y) = ψ (-y) := by
        rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv]
      rw [hconj, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar G ℂ)))]
    simp_rw [AddChar.sum_apply_eq_ite]
    have hcount :
        ∑ x ∈ L, ∑ y ∈ L, (if t + x - y = 0 then (Fintype.card G : ℂ) else 0) =
          (Fintype.card G : ℂ) * (((L.image (fun x => t + x)) ∩ L).card : ℂ) := by
      have hinner : ∀ x ∈ L,
          ∑ y ∈ L, (if t + x - y = 0 then (Fintype.card G : ℂ) else 0) =
            if t + x ∈ L then (Fintype.card G : ℂ) else 0 := by
        intro x _
        have hcond : ∀ y : G, (t + x - y = 0) ↔ (y = t + x) := fun y => by
          rw [sub_eq_zero, eq_comm]
        simp_rw [hcond]
        simp
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      have hbij : (L.filter (fun x => t + x ∈ L)).card = ((L.image (fun x => t + x)) ∩ L).card := by
        refine Finset.card_bij (fun x _ => t + x) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_filter] at hx
          exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx.1, hx.2⟩
        · intro x₁ _ x₂ _ h; exact add_left_cancel h
        · intro y hy
          rw [Finset.mem_inter, Finset.mem_image] at hy
          obtain ⟨⟨x, hxL, rfl⟩, htxL⟩ := hy
          exact ⟨x, Finset.mem_filter.mpr ⟨hxL, htxL⟩, rfl⟩
      exact_mod_cast hbij
    exact hcount
  -- Take real parts for `t = 0` and `t = s`, using `(z * conj z) = ↑(‖z‖^2)`.
  have hre : ∀ t : G,
      ∑ ψ : AddChar G ℂ, (ψ t).re * ‖∑ x ∈ L, ψ x‖ ^ 2 =
        (Fintype.card G : ℝ) * (((L.image (fun x => t + x)) ∩ L).card : ℝ) := by
    intro t
    have h1 := congrArg Complex.re (hcomp t)
    rw [Complex.re_sum] at h1
    have hlhs : ∑ ψ : AddChar G ℂ,
        (ψ t * ((∑ x ∈ L, ψ x) * starRingEnd ℂ (∑ y ∈ L, ψ y))).re =
        ∑ ψ : AddChar G ℂ, (ψ t).re * ‖∑ x ∈ L, ψ x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ψ _ => ?_
      rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.re_mul_ofReal]
    rw [hlhs] at h1
    simpa [Complex.mul_re] using h1
  have h0 := hre 0
  have hs := hre s
  have h0_card : ((L.image (fun x => (0 : G) + x)) ∩ L).card = L.card := by
    simp
  have h0_re : ∀ ψ : AddChar G ℂ, (ψ (0 : G)).re = 1 := fun ψ => by
    rw [AddChar.map_zero_eq_one]; simp
  simp_rw [h0_re, one_mul, h0_card] at h0
  have hsdiff : (((L.image (fun x => s + x)) \ L).card : ℝ) =
      (L.card : ℝ) - (((L.image (fun x => s + x)) ∩ L).card : ℝ) := by
    have h1 := Finset.card_sdiff_add_card_inter (L.image (fun x => s + x)) L
    have h2 : (L.image (fun x => s + x)).card = L.card :=
      Finset.card_image_of_injective L (fun _ _ h => add_left_cancel h)
    rw [h2] at h1
    have h1R : (((L.image (fun x => s + x)) \ L).card : ℝ) +
        (((L.image (fun x => s + x)) ∩ L).card : ℝ) = (L.card : ℝ) := by exact_mod_cast h1
    linarith
  rw [hsdiff, mul_sub, ← h0, ← hs, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ψ _ => by ring

/-- Parallelogram inequality relating full-cube layer Fourier norms to half-cube layer Fourier norms. -/
lemma parallelogram_layer_sum {m : ℕ} (i : Fin m) (w : Fin m → ℂ) (hw : ∀ j, ‖w j‖ = 1) :
    ∑ k ∈ Finset.range (m + 1),
      ‖∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
        ∏ j ∈ S, w j‖ ^ 2 ≤
    4 * ∑ k ∈ Finset.range m,
      ‖∑ S ∈ (HalfSubsets i).filter (fun S => S.card = k), ∏ j ∈ S, w j‖ ^ 2 := by
  classical
  let F : ℕ → ℂ := fun k =>
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k), ∏ j ∈ S, w j
  let H : ℕ → ℂ := fun k =>
    ∑ S ∈ (HalfSubsets i).filter (fun S => S.card = k), ∏ j ∈ S, w j
  have hF0 : F 0 = H 0 := by
    dsimp [F, H, HalfSubsets]
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero]
    constructor
    · rintro rfl; exact ⟨by simp, rfl⟩
    · rintro ⟨_, rfl⟩; rfl
  have hHm : H m = 0 := by
    dsimp [H, HalfSubsets]
    refine Finset.sum_eq_zero fun S hS => ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hS
    have hiS : i ∉ S := hS.1.2
    have hsub : S ⊆ Finset.univ.erase i := fun j hj =>
      Finset.mem_erase.mpr ⟨fun hji => hiS (hji ▸ hj), Finset.mem_univ j⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    have hm : 0 < m := Fin.pos i
    omega
  have hFsucc : ∀ k : ℕ, F (k + 1) = H (k + 1) + w i * H k := by
    intro k
    dsimp [F, H, HalfSubsets]
    have hsplit := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k + 1))
      (fun S => i ∉ S) (fun S => ∏ j ∈ S, w j)).symm
    rw [hsplit]
    congr 1
    · congr 1; ext S; simp [and_comm]
    · rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_filter] at hS
        have hiS : i ∈ S := not_not.mp hS.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase i S⟩, ?_⟩
        rw [Finset.card_erase_of_mem hiS, hS.1.2]; omega
      · intro S₁ hS₁ S₂ hS₂ heq
        have hi1 : i ∈ S₁ := not_not.mp (Finset.mem_filter.mp hS₁).2
        have hi2 : i ∈ S₂ := not_not.mp (Finset.mem_filter.mp hS₂).2
        rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_filter] at hT
        refine ⟨insert i T, ?_, Finset.erase_insert hT.1.2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        rw [Finset.card_insert_of_notMem hT.1.2, hT.2]
      · intro S hS
        have hiS : i ∈ S := not_not.mp (Finset.mem_filter.mp hS).2
        rw [← Finset.mul_prod_erase _ _ hiS]
  have hsq_add : ∀ u v : ℂ, ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    intro u v
    have h1 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    have h2 : 0 ≤ ‖u + v‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖u‖ - ‖v‖)]
  have hstep : ∀ k : ℕ, ‖F (k + 1)‖ ^ 2 ≤ 2 * ‖H (k + 1)‖ ^ 2 + 2 * ‖H k‖ ^ 2 := by
    intro k
    rw [hFsucc k]
    have h1 := hsq_add (H (k + 1)) (w i * H k)
    rw [norm_mul, hw i, one_mul] at h1
    exact h1
  change ∑ k ∈ Finset.range (m + 1), ‖F k‖ ^ 2 ≤ 4 * ∑ k ∈ Finset.range m, ‖H k‖ ^ 2
  rw [Finset.sum_range_succ']
  have htail_le : ∑ k ∈ Finset.range m, ‖F (k + 1)‖ ^ 2 ≤
      ∑ k ∈ Finset.range m, (2 * ‖H (k + 1)‖ ^ 2 + 2 * ‖H k‖ ^ 2) :=
    Finset.sum_le_sum fun k _ => hstep k
  have hshift : ∑ k ∈ Finset.range m, ‖H (k + 1)‖ ^ 2 + ‖H 0‖ ^ 2 =
      ∑ k ∈ Finset.range m, ‖H k‖ ^ 2 := by
    have h1 := Finset.sum_range_succ' (fun k => ‖H k‖ ^ 2) m
    have h2 := Finset.sum_range_succ (fun k => ‖H k‖ ^ 2) m
    rw [hHm, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h2
    linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htail_le
  rw [hF0]
  have hH0_nonneg : 0 ≤ ‖H 0‖ ^ 2 := sq_nonneg _
  linarith

/-- Root-of-unity centered angle & cosine bound:
for `q ≥ 2` and `z : ℂ` with `z^q = 1`, there exists `c : ℤ` with
`z = exp (2 * π * I * c / q)` and `8 * c^2 / q^2 ≤ 1 - z.re`. -/
lemma unit_root_centered_cos_bound {q : ℕ} (hq : 2 ≤ q) {z : ℂ} (hz : z ^ q = 1) :
    ∃ c : ℤ, z = Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (q : ℂ)) ∧
      8 * (c : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ 1 - z.re := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hnorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ q = 1 := by rw [← norm_pow, hz, norm_one]
    have h2 : 0 ≤ ‖z‖ := norm_nonneg z
    have h3 : ‖z‖ ^ q = (1 : ℝ) ^ q := by simpa using h1
    exact (pow_left_inj₀ h2 zero_le_one (by omega : q ≠ 0)).mp h3
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
  set θ : ℝ := Complex.arg z
  have hθ_gt : -Real.pi < θ := Complex.neg_pi_lt_arg z
  have hθ_le : θ ≤ Real.pi := Complex.arg_le_pi z
  have hz_exp : z = Complex.exp ((θ : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, Complex.ofReal_one, one_mul] at this
    exact this.symm
  have hexp_one : Complex.exp (((q : ℝ) * θ : ℂ) * Complex.I) = 1 := by
    have harg : (((q : ℝ) * θ : ℂ) * Complex.I) = (q : ℂ) * ((θ : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_natCast_mul, ← hz_exp, hz]
  rw [Complex.exp_eq_one_iff] at hexp_one
  obtain ⟨c, hc⟩ := hexp_one
  have hc_real : (q : ℝ) * θ = 2 * Real.pi * (c : ℝ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hc' : ((q : ℝ) * θ : ℂ) = (2 * Real.pi * (c : ℝ) : ℂ) := by
      have : ((q : ℝ) * θ : ℂ) * Complex.I = (2 * Real.pi * (c : ℝ) : ℂ) * Complex.I := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hc
      exact mul_right_cancel₀ hI this
    exact_mod_cast hc'
  have hθ_eq : θ = 2 * Real.pi * (c : ℝ) / (q : ℝ) := by
    field_simp [ne_of_gt hq_pos]
    linarith
  refine ⟨c, ?_, ?_⟩
  · rw [hz_exp, hθ_eq]
    congr 1
    push_cast
    ring
  · have hz_re : z.re = Real.cos θ := by
      rw [hz_exp, Complex.exp_ofReal_mul_I_re]
    rw [hz_re]
    have hcos : 1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have h2 : 2 * (θ / 2) = θ := by ring
      rw [h2] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    rw [hcos]
    have habs_le : |θ / 2| ≤ Real.pi / 2 := by
      rw [abs_le]; constructor <;> linarith
    have hsin_lb : 2 / Real.pi * |θ / 2| ≤ |Real.sin (θ / 2)| := by
      rcases le_total 0 (θ / 2) with hpos | hneg
      · rw [abs_of_nonneg hpos]
        have h1 := Real.mul_le_sin hpos (by linarith)
        exact le_trans h1 (le_abs_self _)
      · rw [abs_of_nonpos hneg]
        have h1 := Real.mul_le_sin (by linarith : 0 ≤ -(θ / 2)) (by linarith)
        rw [Real.sin_neg] at h1
        exact le_trans h1 (neg_le_abs _)
    have hsq : (2 / Real.pi * |θ / 2|) ^ 2 ≤ (Real.sin (θ / 2)) ^ 2 := by
      have h1 : (2 / Real.pi * |θ / 2|) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      simpa [sq_abs] using h1
    have halg : 2 * (2 / Real.pi * |θ / 2|) ^ 2 = 8 * (c : ℝ) ^ 2 / (q : ℝ) ^ 2 := by
      rw [mul_pow, sq_abs, hθ_eq]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
      field_simp [hpi, hqne]
      ring
    linarith

omit [Fintype G] [DecidableEq G] in
private lemma addChar_map_sum {α : Type*} [DecidableEq α] (ψ : AddChar G ℂ)
    (s : Finset α) (f : α → G) : ψ (∑ x ∈ s, f x) = ∏ x ∈ s, ψ (f x) := by
  induction s using Finset.induction with
  | empty => simp [AddChar.map_zero_eq_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

omit [DecidableEq G] in
/-- Uniform character-sum lower bound for every character `ψ` with `ψ^2 ≠ 1`
when `2 * |G| < 3 * 2^m`: `∑ i, (1 - (ψ (2 • diff g i)).re) ≥ 4^m / |G|^2`. -/
lemma char_cos_sum_lower_bound {m : ℕ} (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hG_lt : 2 * Fintype.card G < 3 * 2 ^ m)
    (ψ : AddChar G ℂ) (hψ2 : ∃ x : G, ψ (2 • x) ≠ 1) :
    ((4 : ℝ) ^ m) / (Fintype.card G : ℝ) ^ 2 ≤
      ∑ i : Fin m, (1 - (ψ (2 • diff g i)).re) := by
  classical
  -- Define the kernel `K = {x : G | ψ (2 • x) = 1}` as an `AddSubgroup G`.
  let K : AddSubgroup G :=
    { carrier := {x : G | ψ (2 • x) = 1}
      add_mem' := fun {x y} hx hy => by
        change ψ (2 • (x + y)) = 1
        have hx' : ψ (2 • x) = 1 := hx
        have hy' : ψ (2 • y) = 1 := hy
        rw [smul_add, AddChar.map_add_eq_mul, hx', hy', mul_one]
      zero_mem' := by change ψ (2 • (0 : G)) = 1; simp
      neg_mem' := fun {x} hx => by
        change ψ (2 • (-x)) = 1
        have hx' : ψ (2 • x) = 1 := hx
        rw [smul_neg, AddChar.map_neg_eq_inv, hx', inv_one] }
  let d : ℕ := Fintype.card K
  let q : ℕ := Fintype.card (G ⧸ K)
  have hlag : q * d = Fintype.card G := by
    have h1 := AddSubgroup.card_mul_index K
    have h2 : K.index = q := by
      rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
    rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm] at h1
    exact h1
  have hd_pos : 0 < d := Fintype.card_pos_iff.mpr ⟨⟨0, K.zero_mem⟩⟩
  have hq_ge2 : 2 ≤ q := by
    obtain ⟨x, hx⟩ := hψ2
    have hx_ne : (x : G ⧸ K) ≠ 0 := by
      intro h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      exact hx h0
    have h1 : 1 < Fintype.card (G ⧸ K) := Fintype.one_lt_card_iff.mpr ⟨(x : G ⧸ K), 0, hx_ne⟩
    exact h1
  have hd_le : 4 * d ≤ 3 * 2 ^ m := by
    have h2d : 2 * d ≤ Fintype.card G := by
      rw [← hlag]; exact Nat.mul_le_mul_right d hq_ge2
    omega
  -- For every `x : G`, `(ψ (2 • x)) ^ q = 1`.
  have hpow_one : ∀ x : G, (ψ (2 • x)) ^ q = 1 := by
    intro x
    have hqK : q • x ∈ K := by
      rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      have hdvd : addOrderOf (x : G ⧸ K) ∣ q := addOrderOf_dvd_card
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    have hmem : ψ (2 • (q • x)) = 1 := hqK
    rw [smul_comm] at hmem
    rwa [AddChar.map_nsmul_eq_pow] at hmem
  -- Extract centered integer lifts `c : Fin m → ℤ`.
  have hex : ∀ i : Fin m, ∃ c : ℤ,
      ψ (2 • diff g i) = Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (q : ℂ)) ∧
      8 * (c : ℝ) ^ 2 / (q : ℝ) ^ 2 ≤ 1 - (ψ (2 • diff g i)).re :=
    fun i => unit_root_centered_cos_bound hq_ge2 (hpow_one (diff g i))
  choose c hc_exp hc_cos using hex
  -- Show every integer `v` is hit by at most `d` subsets `S`.
  have hmult : ∀ v : ℤ, ((Finset.univ : Finset (Finset (Fin m))).filter
      (fun S => ∑ i ∈ S, c i = v)).card ≤ d := by
    intro v
    let Fv := (Finset.univ : Finset (Finset (Fin m))).filter (fun S => ∑ i ∈ S, c i = v)
    by_cases hne : Fv.Nonempty
    · obtain ⟨S₀, hS₀⟩ := hne
      have hφ_sum : ∀ S : Finset (Fin m),
          ψ (2 • ssum g S) = Complex.exp (2 * Real.pi * Complex.I * ((∑ i ∈ S, c i : ℤ) : ℂ) / (q : ℂ)) := by
        intro S
        rw [ssum, Finset.smul_sum, addChar_map_sum]
        have h1 : ∏ i ∈ S, ψ (2 • diff g i) =
            ∏ i ∈ S, Complex.exp (2 * Real.pi * Complex.I * (c i : ℂ) / (q : ℂ)) :=
          Finset.prod_congr rfl fun i _ => hc_exp i
        rw [h1, ← Complex.exp_sum]
        congr 1
        rw [Int.cast_sum, Finset.mul_sum, Finset.sum_div]
      -- Map `S ∈ Fv` injectively into `K` via `S ↦ ssum g S - ssum g S₀`.
      have hmemK : ∀ S ∈ Fv, ssum g S - ssum g S₀ ∈ K := by
        intro S hS
        change ψ (2 • (ssum g S - ssum g S₀)) = 1
        rw [smul_sub, AddChar.map_sub_eq_div, hφ_sum S, hφ_sum S₀,
          (Finset.mem_filter.mp hS).2, (Finset.mem_filter.mp hS₀).2,
          div_self (Complex.exp_ne_zero _)]
      let mapK : {S // S ∈ Fv} → K := fun ⟨S, hS⟩ => ⟨ssum g S - ssum g S₀, hmemK S hS⟩
      have hinj : Function.Injective mapK := by
        rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
        have h1 : ssum g S₁ - ssum g S₀ = ssum g S₂ - ssum g S₀ := congrArg Subtype.val heq
        exact Subtype.ext (ssum_injective g hg (sub_left_inj.mp h1))
      have hle := Fintype.card_le_of_injective mapK hinj
      simpa [d] using hle
    · change Fv.card ≤ d
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  have hem := erdos_moser_d_to_one hd_pos hd_le c hmult
  have hsum_cos : 8 / (q : ℝ) ^ 2 * ∑ i : Fin m, ((c i : ℝ)) ^ 2 ≤
      ∑ i : Fin m, (1 - (ψ (2 • diff g i)).re) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hc_cos i
    linarith [show 8 / (q : ℝ) ^ 2 * (c i : ℝ) ^ 2 = 8 * (c i : ℝ) ^ 2 / (q : ℝ) ^ 2 by ring]
  have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hlagR : (q : ℝ) * (d : ℝ) = (Fintype.card G : ℝ) := by exact_mod_cast hlag
  have hstep : ((4 : ℝ) ^ m) / (Fintype.card G : ℝ) ^ 2 ≤
      8 / (q : ℝ) ^ 2 * ∑ i : Fin m, ((c i : ℝ)) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Fintype.card G : ℝ) ^ 2)]
    rw [← hlagR]
    have halg : 8 / (q : ℝ) ^ 2 * (∑ i : Fin m, (c i : ℝ) ^ 2) * ((q : ℝ) * (d : ℝ)) ^ 2 =
        8 * (d : ℝ) ^ 2 * ∑ i : Fin m, (c i : ℝ) ^ 2 := by
      field_simp [ne_of_gt hq_posR]
    linarith
  exact le_trans hstep hsum_cos

/-- Core Fourier–Moser lower bound on the total layer boundary across all directions `i : Fin m`. -/
theorem abelian_fourier_exit_sum_ge {m : ℕ} (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hG_lt : 2 * Fintype.card G < 3 * 2 ^ m) :
    (2 : ℝ) ^ m -
      ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) *
        (Nat.choose (2 * m) m : ℝ) / (Fintype.card G : ℝ) ≤
    9 * ∑ i : Fin m, ∑ k ∈ Finset.range m,
      ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
  classical
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨g 0⟩
  have hlayer_char : ∀ (i : Fin m) (k : ℕ) (ψ : AddChar G ℂ),
      ∑ x ∈ HalfLayer g i k, ψ x =
        ∑ S ∈ (HalfSubsets i).filter (fun S => S.card = k), ∏ j ∈ S, ψ (diff g j) := by
    intro i k ψ
    rw [HalfLayer, Finset.sum_image (fun S₁ _ S₂ _ h => ssum_injective g hg h)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ssum, addChar_map_sum]
  have hfull_char : ∀ (k : ℕ) (ψ : AddChar G ℂ),
      ∑ x ∈ Layer g k, ψ x =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun S => S.card = k),
          ∏ j ∈ S, ψ (diff g j) := by
    intro k ψ
    rw [Layer, Finset.sum_image (fun S₁ _ S₂ _ h => ssum_injective g hg h)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [ssum, addChar_map_sum]
  let Φ₂ : AddChar G ℂ → ℝ := fun ψ =>
    ∑ k ∈ Finset.range (m + 1), ‖∑ x ∈ Layer g k, ψ x‖ ^ 2
  have hstep3 : ∀ i : Fin m,
      ∑ ψ : AddChar G ℂ, (1 - (ψ (2 • diff g i)).re) * Φ₂ ψ ≤
      4 * (Fintype.card G : ℝ) *
        ∑ k ∈ Finset.range m,
          ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
    intro i
    have hfour : (Fintype.card G : ℝ) *
        ∑ k ∈ Finset.range m,
          ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) =
        ∑ ψ : AddChar G ℂ, (1 - (ψ (2 • diff g i)).re) *
          ∑ k ∈ Finset.range m, ‖∑ x ∈ HalfLayer g i k, ψ x‖ ^ 2 := by
      rw [Finset.mul_sum]
      simp_rw [fourier_shift_diff_card]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ψ _ => (Finset.mul_sum ..).symm
    rw [mul_assoc, hfour, Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ _ => ?_
    have h1m : 0 ≤ 1 - (ψ (2 • diff g i)).re := by
      have hre_le : (ψ (2 • diff g i)).re ≤ ‖ψ (2 • diff g i)‖ := Complex.re_le_norm _
      rw [ψ.norm_apply] at hre_le
      linarith
    have hpar : Φ₂ ψ ≤ 4 * ∑ k ∈ Finset.range m, ‖∑ x ∈ HalfLayer g i k, ψ x‖ ^ 2 := by
      dsimp [Φ₂]
      simp_rw [hfull_char, hlayer_char]
      exact parallelogram_layer_sum i (fun j => ψ (diff g j)) (fun j => ψ.norm_apply _)
    nlinarith
  let BadChars := Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)
  let GoodChars := Finset.univ.filter (fun ψ : AddChar G ℂ => ¬ ∀ x : G, ψ (2 • x) = 1)
  have hsum_step3 :
      ∑ ψ ∈ GoodChars, (∑ i : Fin m, (1 - (ψ (2 • diff g i)).re)) * Φ₂ ψ ≤
      4 * (Fintype.card G : ℝ) * ∑ i : Fin m, ∑ k ∈ Finset.range m,
        ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
    have h1 : ∑ ψ : AddChar G ℂ, (∑ i : Fin m, (1 - (ψ (2 • diff g i)).re)) * Φ₂ ψ ≤
        4 * (Fintype.card G : ℝ) * ∑ i : Fin m, ∑ k ∈ Finset.range m,
          ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
      calc ∑ ψ : AddChar G ℂ, (∑ i : Fin m, (1 - (ψ (2 • diff g i)).re)) * Φ₂ ψ
          = ∑ ψ : AddChar G ℂ, ∑ i : Fin m, (1 - (ψ (2 • diff g i)).re) * Φ₂ ψ := by
            refine Finset.sum_congr rfl fun ψ _ => Finset.sum_mul ..
        _ = ∑ i : Fin m, ∑ ψ : AddChar G ℂ, (1 - (ψ (2 • diff g i)).re) * Φ₂ ψ :=
            Finset.sum_comm
        _ ≤ ∑ i : Fin m, 4 * (Fintype.card G : ℝ) *
              ∑ k ∈ Finset.range m,
                ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) :=
            Finset.sum_le_sum fun i _ => hstep3 i
        _ = 4 * (Fintype.card G : ℝ) * ∑ i : Fin m, ∑ k ∈ Finset.range m,
              ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
            rw [← Finset.mul_sum]
    have hnonneg : ∀ ψ : AddChar G ℂ,
        0 ≤ (∑ i : Fin m, (1 - (ψ (2 • diff g i)).re)) * Φ₂ ψ := by
      intro ψ
      refine mul_nonneg (Finset.sum_nonneg fun i _ => ?_)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hre_le : (ψ (2 • diff g i)).re ≤ ‖ψ (2 • diff g i)‖ := Complex.re_le_norm _
      rw [ψ.norm_apply] at hre_le; linarith
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun ψ _ _ => hnonneg ψ) h1
  have h49 : (4 : ℝ) / 9 ≤ ((4 : ℝ) ^ m) / (Fintype.card G : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) (by positivity)]
    have hlt : (2 : ℝ) * (Fintype.card G : ℝ) ≤ 3 * (2 : ℝ) ^ m := by
      have : 2 * Fintype.card G ≤ 3 * 2 ^ m := le_of_lt hG_lt
      exact_mod_cast this
    have h4m : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith
  have hgood_lb : (4 : ℝ) / 9 * ∑ ψ ∈ GoodChars, Φ₂ ψ ≤
      ∑ ψ ∈ GoodChars, (∑ i : Fin m, (1 - (ψ (2 • diff g i)).re)) * Φ₂ ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ => ?_
    have hψ2 : ∃ x : G, ψ (2 • x) ≠ 1 := by
      have hnot := (Finset.mem_filter.mp hψ).2
      push Not at hnot
      exact hnot
    have hcb := char_cos_sum_lower_bound g hg hG_lt ψ hψ2
    exact mul_le_mul_of_nonneg_right (le_trans h49 hcb)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hparseval : ∑ ψ : AddChar G ℂ, Φ₂ ψ = (Fintype.card G : ℝ) * (2 : ℝ) ^ m := by
    dsimp [Φ₂]
    rw [Finset.sum_comm]
    have hlayer_pars : ∀ k ∈ Finset.range (m + 1),
        ∑ ψ : AddChar G ℂ, ‖∑ x ∈ Layer g k, ψ x‖ ^ 2 =
          (Fintype.card G : ℝ) * ((Layer g k).card : ℝ) := by
      intro k _
      have hcomp0 : ∑ ψ : AddChar G ℂ, (∑ x ∈ Layer g k, ψ x) * starRingEnd ℂ (∑ y ∈ Layer g k, ψ y) =
          (Fintype.card G : ℂ) * ((Layer g k).card : ℂ) := by
        have hexp : ∀ ψ : AddChar G ℂ,
            (∑ x ∈ Layer g k, ψ x) * starRingEnd ℂ (∑ y ∈ Layer g k, ψ y) =
              ∑ x ∈ Layer g k, ∑ y ∈ Layer g k, ψ (x - y) := by
          intro ψ
          rw [map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← AddChar.inv_apply_eq_conj, ← AddChar.map_neg_eq_inv, sub_eq_add_neg, AddChar.map_add_eq_mul]
        simp_rw [hexp]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (AddChar G ℂ)))]
        simp_rw [AddChar.sum_apply_eq_ite]
        have hinner : ∀ x ∈ Layer g k,
            ∑ y ∈ Layer g k, (if x - y = 0 then (Fintype.card G : ℂ) else 0) = (Fintype.card G : ℂ) := by
          intro x hx
          have hcond : ∀ y : G, (x - y = 0) ↔ (y = x) := fun y => by rw [sub_eq_zero, eq_comm]
          simp_rw [hcond]
          simp [hx]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hre0 := congrArg Complex.re hcomp0
      rw [Complex.re_sum] at hre0
      have hlhs : ∑ ψ : AddChar G ℂ,
          ((∑ x ∈ Layer g k, ψ x) * starRingEnd ℂ (∑ y ∈ Layer g k, ψ y)).re =
          ∑ ψ : AddChar G ℂ, ‖∑ x ∈ Layer g k, ψ x‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ψ _ => by
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hlhs] at hre0
      simpa [Complex.mul_re] using hre0
    rw [Finset.sum_congr rfl hlayer_pars, ← Finset.mul_sum]
    congr 1
    have hcard_sum : ∑ k ∈ Finset.range (m + 1), (Layer g k).card = 2 ^ m := by
      have hlayer_card : ∀ k ∈ Finset.range (m + 1), (Layer g k).card = Nat.choose m k := by
        intro k _
        rw [Layer, Finset.card_image_of_injective _ (ssum_injective g hg)]
        have := Finset.card_powersetCard k (Finset.univ : Finset (Fin m))
        rw [Finset.card_univ, Fintype.card_fin] at this
        rw [← this]
        congr 1
        ext S
        simp [Finset.mem_powersetCard]
      rw [Finset.sum_congr rfl hlayer_card, Nat.sum_range_choose]
    exact_mod_cast hcard_sum
  have hphi_le : ∀ ψ : AddChar G ℂ, Φ₂ ψ ≤ (Nat.choose (2 * m) m : ℝ) := by
    intro ψ
    dsimp [Φ₂]
    have h1 : ∀ k ∈ Finset.range (m + 1),
        ‖∑ x ∈ Layer g k, ψ x‖ ^ 2 ≤ ((Nat.choose m k : ℝ)) ^ 2 := by
      intro k _
      have hnorm : ‖∑ x ∈ Layer g k, ψ x‖ ≤ (Layer g k).card := by
        calc ‖∑ x ∈ Layer g k, ψ x‖
            ≤ ∑ x ∈ Layer g k, ‖ψ x‖ := norm_sum_le _ _
          _ = ∑ _x ∈ Layer g k, (1 : ℝ) := Finset.sum_congr rfl fun x _ => ψ.norm_apply x
          _ = (Layer g k).card := by simp
      have hcard : (Layer g k).card = Nat.choose m k := by
        rw [Layer, Finset.card_image_of_injective _ (ssum_injective g hg)]
        have := Finset.card_powersetCard k (Finset.univ : Finset (Fin m))
        rw [Finset.card_univ, Fintype.card_fin] at this
        rw [← this]
        congr 1; ext S; simp [Finset.mem_powersetCard]
      rw [hcard] at hnorm
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc ∑ k ∈ Finset.range (m + 1), ‖∑ x ∈ Layer g k, ψ x‖ ^ 2
        ≤ ∑ k ∈ Finset.range (m + 1), ((Nat.choose m k : ℝ)) ^ 2 := Finset.sum_le_sum h1
      _ = (Nat.choose (2 * m) m : ℝ) := by
        have hnat : ∑ k ∈ Finset.range (m + 1), (Nat.choose m k) ^ 2 = Nat.choose (2 * m) m := by
          have hv := Nat.add_choose_eq m m m
          rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose m i * Nat.choose m j)] at hv
          rw [hv]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [sq, Nat.choose_symm (show k ≤ m by omega)]
        exact_mod_cast hnat
  have hsplit_chars : ∑ ψ ∈ BadChars, Φ₂ ψ + ∑ ψ ∈ GoodChars, Φ₂ ψ =
      (Fintype.card G : ℝ) * (2 : ℝ) ^ m := by
    rw [← hparseval]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hbad_le : ∑ ψ ∈ BadChars, Φ₂ ψ ≤ (BadChars.card : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
    calc ∑ ψ ∈ BadChars, Φ₂ ψ
        ≤ ∑ _ψ ∈ BadChars, (Nat.choose (2 * m) m : ℝ) := Finset.sum_le_sum fun ψ _ => hphi_le ψ
      _ = (BadChars.card : ℝ) * (Nat.choose (2 * m) m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcomb : (4 : ℝ) / 9 * ((Fintype.card G : ℝ) * (2 : ℝ) ^ m -
      (BadChars.card : ℝ) * (Nat.choose (2 * m) m : ℝ)) ≤
      4 * (Fintype.card G : ℝ) * ∑ i : Fin m, ∑ k ∈ Finset.range m,
        ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
    linarith [hgood_lb, hsum_step3, hsplit_chars, hbad_le]
  have hmul : (Fintype.card G : ℝ) *
      ((2 : ℝ) ^ m - (BadChars.card : ℝ) * (Nat.choose (2 * m) m : ℝ) / (Fintype.card G : ℝ)) =
      (Fintype.card G : ℝ) * (2 : ℝ) ^ m - (BadChars.card : ℝ) * (Nat.choose (2 * m) m : ℝ) := by
    field_simp [ne_of_gt hG_pos]
  nlinarith

/-- **Unified Finite Abelian Group Fourier–Moser Theorem**:
For any finite abelian group `G` carrying a valid `(m+1)`-tuple with `2 * |G| < 3 * 2^m`,
letting `T₂` be the number of characters `ψ : AddChar G ℂ` with `∀ x, ψ (2 • x) = 1`:
`9 * m^2 * (|G| - 2^m) ≥ 2^m - (T₂ / |G|) * choose (2*m) m`. -/
theorem abelian_fourier_gap_raw {m : ℕ} (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hG_lt : 2 * Fintype.card G < 3 * 2 ^ m) :
    (2 : ℝ) ^ m -
      ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) *
        (Nat.choose (2 * m) m : ℝ) / (Fintype.card G : ℝ) ≤
    9 * (m : ℝ) ^ 2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by
  have hbase := abelian_fourier_exit_sum_ge g hg hG_lt
  have hstep1 :
      ∑ i : Fin m, ∑ k ∈ Finset.range m,
        ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) ≤
      (m : ℝ) ^ 2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by
    have hi_le : ∀ i : Fin m,
        ∑ k ∈ Finset.range m,
          ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) ≤
        (m : ℝ) * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by
      intro i
      have h1 := layer_exit_sum_le g hg i
      have h2 := card_exitSubsets_le_excess g hg i
      have h3 : ∑ k ∈ Finset.range m,
          (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card ≤
          m * (Fintype.card G - 2 ^ m) := le_trans h1 (Nat.mul_le_mul_left m h2)
      exact_mod_cast h3
    calc ∑ i : Fin m, ∑ k ∈ Finset.range m,
            ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ)
        ≤ ∑ _i : Fin m, (m : ℝ) * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ => hi_le i
      _ = (m : ℝ) ^ 2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- Clean integer-only consequence for any finite abelian group with at most 2 two-torsion characters. -/
theorem abelian_quadratic_gap_of_badChars_le_two {m : ℕ} (hm : 2 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hbad2 : (Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card ≤ 2)
    (hstrict : 2 ^ m < Fintype.card G) :
    2 ^ m ≤ 18 * m ^ 2 * (Fintype.card G - 2 ^ m) := by
  by_cases hG_big : 3 * 2 ^ m ≤ 2 * Fintype.card G
  · -- Already `|G| - 2^m ≥ 2^(m-1)`, which is way bigger than `2^m / (18 m^2)`!
    have h1 : 2 ^ m ≤ 2 * (Fintype.card G - 2 ^ m) := by omega
    have h2 : 2 ≤ 18 * m ^ 2 := by nlinarith
    calc 2 ^ m ≤ 2 * (Fintype.card G - 2 ^ m) := h1
      _ ≤ (18 * m ^ 2) * (Fintype.card G - 2 ^ m) := Nat.mul_le_mul_right _ h2
  · push Not at hG_big
    by_cases hm8 : 8 ≤ m
    · have hraw := abelian_fourier_gap_raw g hg hG_big
      have hbinom := four_mul_central_binom_le hm8
      have hbadR : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) ≤ 2 := by
        exact_mod_cast hbad2
      have hGge : (2 : ℝ) ^ m ≤ (Fintype.card G : ℝ) := by exact_mod_cast le_of_lt hstrict
      have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
      have hbinomR : (4 : ℝ) * (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hbinom
      have hterm : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) *
          (Nat.choose (2 * m) m : ℝ) / (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ m / 2 := by
        rw [div_le_div_iff₀ hGpos (by norm_num : (0 : ℝ) < 2)]
        have h4m : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        have hch_nn : (0 : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := Nat.cast_nonneg _
        have h1 : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) *
            (Nat.choose (2 * m) m : ℝ) * 2 ≤ 4 * (Nat.choose (2 * m) m : ℝ) := by nlinarith
        have h2 : (4 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (Fintype.card G : ℝ) := by
          rw [← h4m]; exact mul_le_mul_of_nonneg_left hGge (by positivity)
        linarith
      have hR : (2 : ℝ) ^ m ≤ 18 * (m : ℝ) ^ 2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by linarith
      exact_mod_cast hR
    · -- For `2 ≤ m ≤ 7`, `2^m ≤ 18 * m^2`, and `1 ≤ |G| - 2^m`!
      have h1 : 1 ≤ Fintype.card G - 2 ^ m := by omega
      have h2 : 2 ^ m ≤ 18 * m ^ 2 := by
        interval_cases m <;> norm_num
      calc 2 ^ m ≤ 18 * m ^ 2 := h2
        _ = 18 * m ^ 2 * 1 := by ring
        _ ≤ 18 * m ^ 2 * (Fintype.card G - 2 ^ m) := Nat.mul_le_mul_left _ h1

end FourierAbelian

/-! ### Section 6: Headline Theorems for Cyclic Groups `ZMod N` and Odd-Order Abelian Groups -/

/-- In `ZMod N` (`N > 0`), at most 2 characters satisfy `∀ x, ψ (2 • x) = 1`. -/
lemma card_two_torsion_chars_zmod_le_two (N : ℕ) [NeZero N] :
    (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ∀ x : ZMod N, ψ (2 • x) = 1)).card ≤ 2 := by
  classical
  let e := AddChar.zmodAddEquiv (n := N)
  -- Map `ψ ↦ e.symm ψ` into `{k : ZMod N | 2 • k = 0}`, which has cardinality `≤ 2`!
  have hsub : (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ∀ x : ZMod N, ψ (2 • x) = 1)).image e.symm ⊆
      Finset.univ.filter (fun k : ZMod N => 2 * k = 0) := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨ψ, hψ, rfl⟩ := hk
    rw [Finset.mem_filter] at hψ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2ψ : (2 • e.symm ψ) = 0 := by
      apply e.injective
      rw [map_nsmul, map_zero, e.apply_symm_apply]
      ext x
      have h2x := hψ.2 x
      have hadd : (2 • ψ) x = ψ (2 • x) := by
        simp [two_smul, AddChar.add_apply, AddChar.map_add_eq_mul]
      rw [hadd, h2x]
      rfl
    simpa [two_smul, two_mul] using h2ψ
  have hcard1 : (Finset.univ.filter (fun ψ : AddChar (ZMod N) ℂ => ∀ x : ZMod N, ψ (2 • x) = 1)).card ≤
      (Finset.univ.filter (fun k : ZMod N => 2 * k = 0)).card := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injective _ e.symm.injective] at this
  have hcard2 : (Finset.univ.filter (fun k : ZMod N => 2 * k = 0)).card ≤ 2 := by
    have hsub2 : Finset.univ.filter (fun k : ZMod N => 2 * k = 0) ⊆
        ({(0 : ZMod N), ((N / 2 : ℕ) : ZMod N)} : Finset (ZMod N)) := by
      intro k hk
      have h2k : 2 * k = 0 := (Finset.mem_filter.mp hk).2
      have hNpos : 0 < N := NeZero.pos N
      have hk_lt : k.val < N := ZMod.val_lt k
      have hdvd : N ∣ 2 * k.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        simpa [ZMod.natCast_zmod_val] using h2k
      obtain ⟨t, ht⟩ := hdvd
      have ht_lt : t < 2 := by nlinarith
      interval_cases t
      · have hk0 : k.val = 0 := by omega
        have : k = 0 := by rw [← ZMod.natCast_zmod_val k, hk0]; simp
        simp [this]
      · have hkN : k.val = N / 2 := by omega
        have : k = ((N / 2 : ℕ) : ZMod N) := by rw [← ZMod.natCast_zmod_val k, hkN]
        simp [this]
    exact le_trans (Finset.card_le_card hsub2) (Finset.card_le_two)
  exact le_trans hcard1 hcard2

/-- In `ZMod N` (`N > 0`), no valid `n`-tuple (`n ≥ 3`) can exist at `N = 2^(n-1)`. -/
lemma zmod_strict_gt_two_pow {N m : ℕ} [NeZero N] (hm : 2 ≤ m)
    (g : Fin (m + 1) → ZMod N) (hg : ValidTuple g) :
    2 ^ m < N := by
  have hge : 2 ^ m ≤ N := by
    simpa [ZMod.card] using card_ge_two_pow g hg
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    have hcard : Fintype.card (ZMod N) = 2 ^ m := by rw [ZMod.card]; exact heq.symm
    have h0 : 2 • diff g ⟨0, by omega⟩ = 0 := diff_two_smul_eq_zero_of_card_eq g hg hcard ⟨0, by omega⟩
    have h1 : 2 • diff g ⟨1, by omega⟩ = 0 := diff_two_smul_eq_zero_of_card_eq g hg hcard ⟨1, by omega⟩
    -- Both are distinct nonzero elements of `{k : ZMod N | 2 * k = 0}`, which has card ≤ 2 (only 1 nonzero)!
    have hne0 : diff g ⟨0, by omega⟩ ≠ 0 := by
      intro h
      have := ssum_injective g hg (show ssum g {⟨0, by omega⟩} = ssum g ∅ by simpa [ssum] using h)
      exact (Finset.singleton_nonempty _).ne_empty this
    have hne1 : diff g ⟨1, by omega⟩ ≠ 0 := by
      intro h
      have := ssum_injective g hg (show ssum g {⟨1, by omega⟩} = ssum g ∅ by simpa [ssum] using h)
      exact (Finset.singleton_nonempty _).ne_empty this
    have hne01 : diff g ⟨0, by omega⟩ ≠ diff g ⟨1, by omega⟩ := by
      intro h
      have := ssum_injective g hg (show ssum g {⟨0, by omega⟩} = ssum g {⟨1, by omega⟩} by
        simpa [ssum] using h)
      have hfin : (⟨0, by omega⟩ : Fin m) = ⟨1, by omega⟩ := Finset.singleton_injective this
      simp at hfin
    have hthree : ({0, diff g ⟨0, by omega⟩, diff g ⟨1, by omega⟩} : Finset (ZMod N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne01]
      · simp [Ne.symm hne0, Ne.symm hne1]
    have hsub : ({0, diff g ⟨0, by omega⟩, diff g ⟨1, by omega⟩} : Finset (ZMod N)) ⊆
        Finset.univ.filter (fun k : ZMod N => 2 * k = 0) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hx with rfl | rfl | rfl
      · simp
      · simpa [two_smul, two_mul] using h0
      · simpa [two_smul, two_mul] using h1
    have hle2 : (Finset.univ.filter (fun k : ZMod N => 2 * k = 0)).card ≤ 2 := by
      have hsub2 : Finset.univ.filter (fun k : ZMod N => 2 * k = 0) ⊆
          ({(0 : ZMod N), ((N / 2 : ℕ) : ZMod N)} : Finset (ZMod N)) := by
        intro k hk
        have h2k : 2 * k = 0 := (Finset.mem_filter.mp hk).2
        have hNpos : 0 < N := NeZero.pos N
        have hk_lt : k.val < N := ZMod.val_lt k
        have hdvd : N ∣ 2 * k.val := by
          rw [← ZMod.natCast_eq_zero_iff]
          simpa [ZMod.natCast_zmod_val] using h2k
        obtain ⟨t, ht⟩ := hdvd
        have ht_lt : t < 2 := by nlinarith
        interval_cases t
        · have hk0 : k.val = 0 := by omega
          have : k = 0 := by rw [← ZMod.natCast_zmod_val k, hk0]; simp
          simp [this]
        · have hkN : k.val = N / 2 := by omega
          have : k = ((N / 2 : ℕ) : ZMod N) := by rw [← ZMod.natCast_zmod_val k, hkN]
          simp [this]
      exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
    have := Finset.card_le_card hsub
    omega
  · exact hlt

/-- **HEADLINE THEOREM 1 (Cyclic Group Exponential-Gap Lower Bound)**:
For every `n ≥ 3`, every modulus `N > 0`, and every valid `n`-element subset `A ⊆ ZMod N`
(using the exact `IsValidMod` definition of `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`),
`2^(n - 1) < N` and `2^(n - 1) ≤ 18 * (n - 1)^2 * (N - 2^(n - 1))`. -/
theorem cyclic_min_modulus_quadratic_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    2 ^ (n - 1) < N ∧ 2 ^ (n - 1) ≤ 18 * (n - 1) ^ 2 * (N - 2 ^ (n - 1)) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  have hstrict : 2 ^ m < N := zmod_strict_gt_two_pow hm g hg
  have hstrict' : 2 ^ m < Fintype.card (ZMod N) := by simpa [ZMod.card] using hstrict
  have hgap := abelian_quadratic_gap_of_badChars_le_two hm g hg
    (card_two_torsion_chars_zmod_le_two N) hstrict'
  simpa [ZMod.card] using And.intro hstrict hgap

/-- **HEADLINE THEOREM 2 (Odd-Order Finite Abelian Group Exponential-Gap Lower Bound)**:
For every finite abelian group `G` of odd order carrying a valid `n`-tuple (`n ≥ 3`),
`2^(n - 1) < |G|` and `2^(n - 1) ≤ 18 * (n - 1)^2 * (|G| - 2^(n - 1))`. -/
theorem odd_order_abelian_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 3 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    2 ^ (n - 1) < Fintype.card G ∧
      2 ^ (n - 1) ≤ 18 * (n - 1) ^ 2 * (Fintype.card G - 2 ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hge : 2 ^ m ≤ Fintype.card G := card_ge_two_pow g hg
  have hstrict : 2 ^ m < Fintype.card G := by
    rcases eq_or_lt_of_le hge with heq | hlt
    · exfalso
      rw [← heq] at hodd
      have heven : Even (2 ^ m) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ']
        exact even_two_mul _
      exact (Nat.not_even_iff_odd.mpr hodd) heven
    · exact hlt
  have hbad1 : (Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card ≤ 2 := by
    obtain ⟨k, hk⟩ := hodd
    have hsub : Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1) ⊆ {(0 : AddChar G ℂ)} := by
      intro ψ hψ
      rw [Finset.mem_singleton]
      have h2 := (Finset.mem_filter.mp hψ).2
      ext x
      have hcard0 : (2 * k + 1) • x = 0 := by
        rw [← hk]
        obtain ⟨t, ht⟩ := addOrderOf_dvd_card (x := x)
        rw [ht, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      have h1 : ψ ((2 * k + 1) • x) = 1 := by rw [hcard0, AddChar.map_zero_eq_one]
      have h2k : ψ ((2 * k) • x) = 1 := by
        rw [mul_nsmul, AddChar.map_nsmul_eq_pow, h2 x, one_pow]
      have hadd : ψ ((2 * k + 1) • x) = ψ ((2 * k) • x) * ψ x := by
        rw [add_nsmul, one_nsmul, AddChar.map_add_eq_mul]
      rw [hadd, h2k, one_mul] at h1
      exact h1
    exact le_trans (Finset.card_le_card hsub) (by simp)
  simpa using And.intro hstrict (abelian_quadratic_gap_of_badChars_le_two hm g hg hbad1 hstrict)

/-! ### Section 7: Chernoff–MGF Sharpening to `Ω(2^(n-1) / (n^(3/2) * √(log n)))` -/

section MGFSharpening

/-- Elementary Hoeffding lemma: `cosh u ≤ exp (u^2 / 2)` for all `u : ℝ`. -/
lemma cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → Real.cosh x ≤ Real.exp (x ^ 2 / 2) by
    rcases le_total 0 u with hu | hu
    · exact hnonneg u hu
    · have := hnonneg (-u) (by linarith)
      simpa [Real.cosh_neg] using this
  intro x hx
  -- Step 1: `sinh y ≤ y * cosh y` for `y ≥ 0`, via `k(y) = y * cosh y - sinh y`, `k'(y) = y * sinh y ≥ 0`.
  have hsinh_le : ∀ y : ℝ, 0 ≤ y → Real.sinh y ≤ y * Real.cosh y := by
    intro y hy
    let k : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
    have hk_deriv : ∀ t : ℝ, HasDerivAt k (t * Real.sinh t) t := by
      intro t
      have h1 : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
        (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
      have h2 := h1.sub (Real.hasDerivAt_sinh t)
      convert h2 using 1; ring
    have hk_mono : MonotoneOn k (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hk_deriv t).continuousAt.continuousWithinAt)
        (fun t _ => (hk_deriv t).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      rw [interior_Ici] at ht
      rw [(hk_deriv t).deriv]
      exact mul_nonneg (le_of_lt ht) (Real.sinh_nonneg_iff.mpr (le_of_lt ht))
    have hk0 : k 0 ≤ k y := hk_mono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp [k] at hk0
    simp only [zero_mul, Real.sinh_zero, sub_self] at hk0
    linarith
  -- Step 2: `h(t) = exp (-t^2 / 2) * cosh t` is antitone on `[0, ∞)` since `h'(t) = exp(-t^2/2) * (sinh t - t * cosh t) ≤ 0`.
  let h : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (Real.exp (-(t ^ 2 / 2)) * (Real.sinh t - t * Real.cosh t)) t := by
    intro t
    have hq : HasDerivAt (fun s => -(s ^ 2 / 2)) (-t) t := by
      have h1 := ((hasDerivAt_pow 2 t).div_const 2).neg
      convert h1 using 1; ring
    have he : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      hq.exp
    have hm := he.mul (Real.hasDerivAt_cosh t)
    convert hm using 1; ring
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hh_deriv t).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _))
      (sub_nonpos.mpr (hsinh_le t (le_of_lt ht)))
  have hh0 : h x ≤ h 0 := hh_anti (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp [h] at hh0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hh0
  have hmul : Real.exp (x ^ 2 / 2) * (Real.exp (-(x ^ 2 / 2)) * Real.cosh x) ≤
      Real.exp (x ^ 2 / 2) * 1 :=
    mul_le_mul_of_nonneg_left hh0 (le_of_lt (Real.exp_pos _))
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Moment generating function of Hamming weight on the half-cube `HalfSubsets i`:
`∑_{S ∈ HalfSubsets i} exp (t * (|S| - (m-1)/2)) ≤ 2^(m-1) * exp ((m-1) * t^2 / 8)`. -/
lemma half_cube_mgf_le {m : ℕ} (i : Fin m) (t : ℝ) :
    ∑ S ∈ HalfSubsets i, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) ≤
      (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
  classical
  -- Bijection `HalfSubsets i ≃ powerset (univ.erase i)`
  have hU_card : (Finset.univ.erase i).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum_eq : ∑ S ∈ HalfSubsets i, Real.exp (t * (S.card : ℝ)) =
      (1 + Real.exp t) ^ (m - 1) := by
    have h1 : HalfSubsets i = (Finset.univ.erase i).powerset := by
      ext S
      simp only [HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      constructor
      · intro hiS j hj
        exact Finset.mem_erase.mpr ⟨fun hji => hiS (hji ▸ hj), Finset.mem_univ j⟩
      · intro hsub hiS
        exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
    rw [h1]
    have hpow : ∀ U : Finset (Fin m),
        ∑ S ∈ U.powerset, Real.exp (t * (S.card : ℝ)) = (1 + Real.exp t) ^ U.card := by
      intro U
      induction U using Finset.induction with
      | empty => simp
      | insert a U ha ih =>
        rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha,
          pow_succ, mul_add, mul_one, ih]
        · congr 1
          rw [Finset.sum_image (fun S₁ hS₁ S₂ hS₂ h => by
            have h1 : a ∉ S₁ := fun hmem => ha (Finset.mem_powerset.mp hS₁ hmem)
            have h2 : a ∉ S₂ := fun hmem => ha (Finset.mem_powerset.mp hS₂ hmem)
            rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h])]
          have hterm : ∀ S ∈ U.powerset,
              Real.exp (t * (((insert a S).card : ℕ) : ℝ)) =
                Real.exp (t * (S.card : ℝ)) * Real.exp t := by
            intro S hS
            have haS : a ∉ S := fun hmem => ha (Finset.mem_powerset.mp hS hmem)
            rw [Finset.card_insert_of_notMem haS, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
              Real.exp_add]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ih]
        · rw [Finset.disjoint_left]
          intro S hS1 hS2
          rw [Finset.mem_image] at hS2
          obtain ⟨T, _, rfl⟩ := hS2
          exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    rw [hpow, hU_card]
  have hfactor :
      ∑ S ∈ HalfSubsets i, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
      (2 * Real.cosh (t / 2)) ^ (m - 1) := by
    have hrew : ∀ S ∈ HalfSubsets i,
        Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
        Real.exp (-(t * (((m - 1 : ℕ) : ℝ) / 2))) * Real.exp (t * (S.card : ℝ)) := by
      intro S _
      rw [← Real.exp_add]; congr 1; ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, hsum_eq]
    have hneg : Real.exp (-(t * (((m - 1 : ℕ) : ℝ) / 2))) = (Real.exp (-(t / 2))) ^ (m - 1) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hneg, ← mul_pow]
    congr 1
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(t / 2)) * Real.exp t = Real.exp (t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show Real.exp (-(t / 2)) * (1 + Real.exp t) = Real.exp (-(t / 2)) + Real.exp (-(t / 2)) * Real.exp t by ring]
  rw [hfactor, mul_pow]
  have hcosh : (Real.cosh (t / 2)) ^ (m - 1) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
    have h1 := cosh_le_exp_half_sq (t / 2)
    have h2 : (Real.cosh (t / 2)) ^ (m - 1) ≤ (Real.exp ((t / 2) ^ 2 / 2)) ^ (m - 1) :=
      pow_le_pow_left₀ (le_of_lt (Real.cosh_pos _)) h1 (m - 1)
    rw [← Real.exp_natCast_mul] at h2
    convert h2 using 2; ring
  exact mul_le_mul_of_nonneg_left hcosh (by positivity)

/-- Jensen–MGF tail bound for any nonempty subset `B ⊆ HalfSubsets i`:
`∑_{S ∈ B} (|S| - (m-1)/2) ≤ (|B|/t) * log (2^(m-1) / |B|) + (m-1) * t * |B| / 8` for any `t > 0`,
and symmetrically for `-∑_{S ∈ A} (|S| - (m-1)/2)`. -/
lemma subset_weight_deviation_le {m : ℕ} (i : Fin m) (B : Finset (Finset (Fin m)))
    (hB_sub : B ⊆ HalfSubsets i) (hB_ne : B.Nonempty) (t : ℝ) (ht : 0 < t) :
    (∑ S ∈ B, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) ≤
      (B.card : ℝ) / t * Real.log ((2 : ℝ) ^ (m - 1) / (B.card : ℝ)) +
        ((m - 1 : ℕ) : ℝ) * t * (B.card : ℝ) / 8 := by
  have hBpos : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_ne.card_pos
  have hjensen := convexOn_exp.map_sum_le
    (t := B) (w := fun _ => (1 : ℝ) / (B.card : ℝ))
    (p := fun S => t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2))
    (fun _ _ => by positivity)
    (by simp [ne_of_gt hBpos])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hsum_le : ∑ S ∈ B, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) ≤
      (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun _ _ _ => le_of_lt (Real.exp_pos _))
      (half_cube_mgf_le i t)
  have hexp_le :
      Real.exp ((t / (B.card : ℝ)) * ∑ S ∈ B, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) ≤
      ((2 : ℝ) ^ (m - 1) / (B.card : ℝ)) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
    have h1 : ∑ S ∈ B, (1 : ℝ) / (B.card : ℝ) * (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
        (t / (B.card : ℝ)) * ∑ S ∈ B, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ S ∈ B, (1 : ℝ) / (B.card : ℝ) *
          Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
        (1 / (B.card : ℝ)) * ∑ S ∈ B, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) :=
      (Finset.mul_sum ..).symm
    rw [h1, h2] at hjensen
    calc Real.exp ((t / (B.card : ℝ)) * ∑ S ∈ B, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2))
        ≤ (1 / (B.card : ℝ)) * ∑ S ∈ B, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) := hjensen
      _ ≤ (1 / (B.card : ℝ)) * ((2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 : ℝ) ^ (m - 1) / (B.card : ℝ)) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by ring
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (B.card : ℝ) / t by positivity)
  have hlhs : (B.card : ℝ) / t * ((t / (B.card : ℝ)) *
      ∑ S ∈ B, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
      ∑ S ∈ B, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2) := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm (B.card : ℝ) t,
      div_self (mul_ne_zero (ne_of_gt ht) (ne_of_gt hBpos)), one_mul]
  have hrhs : (B.card : ℝ) / t * (Real.log ((2 : ℝ) ^ (m - 1) / (B.card : ℝ)) +
      ((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) =
      (B.card : ℝ) / t * Real.log ((2 : ℝ) ^ (m - 1) / (B.card : ℝ)) +
        ((m - 1 : ℕ) : ℝ) * t * (B.card : ℝ) / 8 := by
    field_simp [ne_of_gt ht]
  linarith

/-- Symmetric lower deviation bound for `-∑_{S ∈ A} (|S| - (m-1)/2)`. -/
lemma subset_neg_weight_deviation_le {m : ℕ} (i : Fin m) (A : Finset (Finset (Fin m)))
    (hA_sub : A ⊆ HalfSubsets i) (hA_ne : A.Nonempty) (t : ℝ) (ht : 0 < t) :
    -(∑ S ∈ A, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) ≤
      (A.card : ℝ) / t * Real.log ((2 : ℝ) ^ (m - 1) / (A.card : ℝ)) +
        ((m - 1 : ℕ) : ℝ) * t * (A.card : ℝ) / 8 := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA_ne.card_pos
  have hjensen := convexOn_exp.map_sum_le
    (t := A) (w := fun _ => (1 : ℝ) / (A.card : ℝ))
    (p := fun S => (-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2))
    (fun _ _ => by positivity)
    (by simp [ne_of_gt hApos])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have hsum_le : ∑ S ∈ A, Real.exp ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) ≤
      (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
    have := half_cube_mgf_le i (-t)
    simp only [neg_sq] at this
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hA_sub fun _ _ _ => le_of_lt (Real.exp_pos _))
      this
  have hexp_le :
      Real.exp ((t / (A.card : ℝ)) * (-(∑ S ∈ A, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)))) ≤
      ((2 : ℝ) ^ (m - 1) / (A.card : ℝ)) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
    have h1 : ∑ S ∈ A, (1 : ℝ) / (A.card : ℝ) * ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
        (t / (A.card : ℝ)) * (-(∑ S ∈ A, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2))) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ S ∈ A, (1 : ℝ) / (A.card : ℝ) *
          Real.exp ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) =
        (1 / (A.card : ℝ)) * ∑ S ∈ A, Real.exp ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) :=
      (Finset.mul_sum ..).symm
    rw [h1, h2] at hjensen
    calc Real.exp ((t / (A.card : ℝ)) * (-(∑ S ∈ A, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2))))
        ≤ (1 / (A.card : ℝ)) * ∑ S ∈ A, Real.exp ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) := hjensen
      _ ≤ (1 / (A.card : ℝ)) * ((2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ((2 : ℝ) ^ (m - 1) / (A.card : ℝ)) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by ring
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)), Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (A.card : ℝ) / t by positivity)
  have hlhs : (A.card : ℝ) / t * ((t / (A.card : ℝ)) *
      (-(∑ S ∈ A, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)))) =
      -(∑ S ∈ A, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) := by
    rw [← mul_assoc, div_mul_div_comm, mul_comm (A.card : ℝ) t,
      div_self (mul_ne_zero (ne_of_gt ht) (ne_of_gt hApos)), one_mul]
  have hrhs : (A.card : ℝ) / t * (Real.log ((2 : ℝ) ^ (m - 1) / (A.card : ℝ)) +
      ((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) =
      (A.card : ℝ) / t * Real.log ((2 : ℝ) ^ (m - 1) / (A.card : ℝ)) +
        ((m - 1 : ℕ) : ℝ) * t * (A.card : ℝ) / 8 := by
    field_simp [ne_of_gt ht]
  linarith

/-- Monotonicity of `x ↦ x * log (A / x)` on `(0, A / exp 1]`. -/
lemma mul_log_div_mono {A x y : ℝ} (hA : 0 < A) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ A / Real.exp 1) :
    x * Real.log (A / x) ≤ y * Real.log (A / y) := by
  let f : ℝ → ℝ := fun u => u * Real.log (A / u)
  have hf_deriv : ∀ u ∈ Set.Icc x y, HasDerivAt f (Real.log (A / u) - 1) u := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx hu.1
    have hlog : HasDerivAt (fun s => Real.log (A / s)) (-(1 / u)) u := by
      have h1 : ∀ s ∈ Set.Ioi (0 : ℝ), Real.log (A / s) = Real.log A - Real.log s :=
        fun s hs => Real.log_div (ne_of_gt hA) (ne_of_gt hs)
      have h2 : HasDerivAt (fun s => Real.log A - Real.log s) (0 - u⁻¹) u :=
        (hasDerivAt_const u (Real.log A)).sub (Real.hasDerivAt_log (ne_of_gt hu_pos))
      have h3 := h2.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hu_pos) fun s hs => h1 s hs)
      convert h3 using 1; field_simp [ne_of_gt hu_pos]; ring
    have hmul : HasDerivAt f (1 * Real.log (A / u) + u * (-(1 / u))) u :=
      (hasDerivAt_id' u).mul hlog
    convert hmul using 1
    field_simp [ne_of_gt hu_pos]
    ring
  have hf_mono : MonotoneOn f (Set.Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x y)
      (fun u hu => (hf_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hf_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
    intro u hu
    have hu' := interior_subset hu
    have hu_pos : 0 < u := lt_of_lt_of_le hx hu'.1
    rw [(hf_deriv u hu').deriv]
    have hge_e : Real.exp 1 ≤ A / u := by
      rw [le_div_iff₀ hu_pos]
      have h1 : y * Real.exp 1 ≤ A := (le_div_iff₀ (Real.exp_pos 1)).mp hy
      nlinarith [hu'.2, Real.exp_pos 1]
    have hlog_ge : 1 ≤ Real.log (A / u) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) hge_e
    linarith
  exact hf_mono ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy

/-- **Sharpened Chernoff–MGF Bound for Finite Abelian Groups with `≤ 2` Two-Torsion Characters**:
For every `m ≥ 2` and valid `(m+1)`-tuple `g : Fin (m+1) → G` with `|BadChars| ≤ 2` and `2^m < |G|`,
`(2 : ℝ)^m + (2 : ℝ)^m / (72 * (m : ℝ) * √((m : ℝ) * Real.log (m + 1))) ≤ |G|`. -/
theorem abelian_mgf_gap_of_badChars_le_two {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 2 ≤ m) (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hbad2 : (Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card ≤ 2)
    (hstrict : 2 ^ m < Fintype.card G) :
    (2 : ℝ) ^ m +
      (2 : ℝ) ^ m / (72 * (m : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) ≤
      (Fintype.card G : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    rw [← Real.log_exp 1]
    refine Real.log_le_log (Real.exp_pos 1) ?_
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hm3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 1 by omega)
    linarith
  have hlog_pos : 0 < Real.log ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hsqrt_pos : 0 < Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos hm_pos hlog_pos)
  set D : ℝ := 72 * (m : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
  have hD_pos : 0 < D := by positivity
  by_cases hm12 : m < 12
  · -- For `2 ≤ m ≤ 11`, `2^m ≤ D`, so `2^m / D ≤ 1 ≤ |G| - 2^m`!
    have hE1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
      have hnat : 2 ^ m + 1 ≤ Fintype.card G := hstrict
      have hR : (2 : ℝ) ^ m + 1 ≤ (Fintype.card G : ℝ) := by exact_mod_cast hnat
      linarith
    have h2m_le_D : (2 : ℝ) ^ m ≤ D := by
      have hD_ge : 72 * (m : ℝ) * Real.sqrt (m : ℝ) ≤ D := by
        dsimp [D]
        have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
        nlinarith
      -- Check `2^m ≤ 72 * m * √m`, i.e., `(2^m)^2 ≤ 5184 * m^3`, for all `2 ≤ m ≤ 11`!
      have hsq_nat : (2 ^ m) ^ 2 ≤ 5184 * m ^ 3 := by
        interval_cases m <;> norm_num
      have hsq_R : ((2 : ℝ) ^ m) ^ 2 ≤ (72 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
        have h1 : (72 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = 5184 * (m : ℝ) ^ 3 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
        rw [h1]
        exact_mod_cast hsq_nat
      have hle_mid : (2 : ℝ) ^ m ≤ 72 * (m : ℝ) * Real.sqrt (m : ℝ) := by
        exact le_of_sq_le_sq hsq_R (by positivity)
      linarith
    have hdiv1 : (2 : ℝ) ^ m / D ≤ 1 := (div_le_one hD_pos).mpr h2m_le_D
    linarith
  · push Not at hm12
    have hm12R : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
    by_cases hG_big : 3 * 2 ^ m ≤ 2 * Fintype.card G
    · -- Already `|G| ≥ (3/2) * 2^m`, while `2^m / D < (1/2) * 2^m` since `D > 2`!
      have hG_R : 3 * (2 : ℝ) ^ m ≤ 2 * (Fintype.card G : ℝ) := by exact_mod_cast hG_big
      have hD_ge2 : (2 : ℝ) ≤ D := by
        dsimp [D]
        have h1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
        nlinarith
      have hdiv_half : (2 : ℝ) ^ m / D ≤ (2 : ℝ) ^ m / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge2
      linarith
    · push Not at hG_big
      -- Main MGF proof for `m ≥ 12` and `2 * |G| < 3 * 2^m`!
      by_contra hlt_goal
      push Not at hlt_goal
      set E0 : ℝ := (2 : ℝ) ^ m / D
      have hE0_pos : 0 < E0 := by positivity
      have hE_lt : ((Fintype.card G - 2 ^ m : ℕ) : ℝ) < E0 := by
        have hsub : ((Fintype.card G - 2 ^ m : ℕ) : ℝ) = (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
          rw [Nat.cast_sub (le_of_lt hstrict), Nat.cast_pow, Nat.cast_ofNat]
        linarith
      -- Lower bound from `abelian_fourier_exit_sum_ge`: RHS ≥ (2^m / 2) / 9 = 2^m / 18!
      have hfourier := abelian_fourier_exit_sum_ge g hg hG_big
      have hbinom := four_mul_central_binom_le (by omega : 8 ≤ m)
      have hbadR : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) ≤ 2 := by
        exact_mod_cast hbad2
      have hGge : (2 : ℝ) ^ m ≤ (Fintype.card G : ℝ) := by exact_mod_cast le_of_lt hstrict
      have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by positivity
      have hbinomR : (4 : ℝ) * (Nat.choose (2 * m) m : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hbinom
      have hterm : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) *
          (Nat.choose (2 * m) m : ℝ) / (Fintype.card G : ℝ) ≤ (2 : ℝ) ^ m / 2 := by
        rw [div_le_div_iff₀ hGpos (by norm_num : (0 : ℝ) < 2)]
        have h4m : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
        have hch_nn : (0 : ℝ) ≤ (Nat.choose (2 * m) m : ℝ) := Nat.cast_nonneg _
        have h1 : ((Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card : ℝ) *
            (Nat.choose (2 * m) m : ℝ) * 2 ≤ 4 * (Nat.choose (2 * m) m : ℝ) := by nlinarith
        have h2 : (4 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (Fintype.card G : ℝ) := by
          rw [← h4m]; exact mul_le_mul_of_nonneg_left hGge (by positivity)
        linarith
      have hlb_sum : (2 : ℝ) ^ m / 18 ≤
          ∑ i : Fin m, ∑ k ∈ Finset.range m,
            ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
        linarith
      -- Upper bound each `i : Fin m` using MGF with `t = √(8 * log (D / 2) / m)`!
      have hD_ge_2e : 2 * Real.exp 1 ≤ D := by
        dsimp [D]
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have h1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
        nlinarith
      have hE0_le_e : E0 ≤ (2 : ℝ) ^ (m - 1) / Real.exp 1 := by
        have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          rw [← pow_succ', show (m - 1) + 1 = m by omega]
        dsimp [E0]
        rw [h2m, div_le_div_iff₀ hD_pos (Real.exp_pos 1)]
        have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (m - 1) := by positivity
        nlinarith
      have hratio : (2 : ℝ) ^ (m - 1) / E0 = D / 2 := by
        have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          rw [← pow_succ', show (m - 1) + 1 = m by omega]
        dsimp [E0]
        rw [h2m]
        have hpow_ne : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
        field_simp [hpow_ne, ne_of_gt hD_pos]
      have hlogD2_ge1 : (1 : ℝ) ≤ Real.log (D / 2) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (by linarith)
      set L : ℝ := Real.log (D / 2)
      have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hlogD2_ge1
      set t : ℝ := Real.sqrt (8 * L / (m : ℝ))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = 8 * L / (m : ℝ) := Real.sq_sqrt (by positivity)
      -- Bound each `i : Fin m`: `∑_k ... ≤ E0 * (1 + √(2 * m * L))`!
      have hi_ub : ∀ i : Fin m,
          ∑ k ∈ Finset.range m,
            ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) ≤
          E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) := by
        intro i
        have hwt := layer_exit_sum_le_weight_drop g hg i
        have hcard_eq := (exit_entry_card_and_weight g hg i).1
        have hwtR :
            ∑ k ∈ Finset.range m,
              ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) ≤
            ((ExitSubsets g i).card : ℝ) +
              (∑ T ∈ EntrySubsets g i, (T.card : ℝ) - ∑ S ∈ ExitSubsets g i, (S.card : ℝ)) := by
          have hZ : ((∑ k ∈ Finset.range m,
              (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℤ) : ℝ) ≤
            (((ExitSubsets g i).card : ℤ) +
              (∑ T ∈ EntrySubsets g i, (T.card : ℤ) - ∑ S ∈ ExitSubsets g i, (S.card : ℤ)) : ℝ) := by
            exact_mod_cast hwt
          simpa [Int.cast_sum] using hZ
        by_cases he0 : (ExitSubsets g i).card = 0
        · have hA_emp : ExitSubsets g i = ∅ := Finset.card_eq_zero.mp he0
          have hB_emp : EntrySubsets g i = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hA_emp, hB_emp] at hwtR
          simp only [Finset.card_empty, Nat.cast_zero, Finset.sum_empty, sub_self, add_zero] at hwtR
          exact le_trans hwtR (by positivity)
        · have hA_ne : (ExitSubsets g i).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero he0)
          have hB_ne : (EntrySubsets g i).Nonempty := Finset.card_pos.mp (by omega)
          have he_pos : (0 : ℝ) < ((ExitSubsets g i).card : ℝ) := by exact_mod_cast hA_ne.card_pos
          have he_le_E0 : ((ExitSubsets g i).card : ℝ) ≤ E0 := by
            have hle : ((ExitSubsets g i).card : ℝ) ≤ ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by
              exact_mod_cast card_exitSubsets_le_excess g hg i
            linarith
          have hdevB := subset_weight_deviation_le i (EntrySubsets g i) (Finset.filter_subset _ _) hB_ne t ht_pos
          have hdevA := subset_neg_weight_deviation_le i (ExitSubsets g i) (Finset.filter_subset _ _) hA_ne t ht_pos
          have hdiff_eq :
              ∑ T ∈ EntrySubsets g i, (T.card : ℝ) - ∑ S ∈ ExitSubsets g i, (S.card : ℝ) =
              (∑ T ∈ EntrySubsets g i, ((T.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) +
              (-(∑ S ∈ ExitSubsets g i, ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2))) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
              hcard_eq, nsmul_eq_mul]
            set s1 : ℝ := ∑ T ∈ EntrySubsets g i, (T.card : ℝ)
            set s2 : ℝ := ∑ S ∈ ExitSubsets g i, (S.card : ℝ)
            ring
          rw [hcard_eq] at hdevB
          have hmlog := mul_log_div_mono (A := (2 : ℝ) ^ (m - 1)) (by positivity) he_pos he_le_E0 hE0_le_e
          rw [hratio] at hmlog
          have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          have hstep_B : ((ExitSubsets g i).card : ℝ) / t *
                Real.log ((2 : ℝ) ^ (m - 1) / ((ExitSubsets g i).card : ℝ)) +
                ((m - 1 : ℕ) : ℝ) * t * ((ExitSubsets g i).card : ℝ) / 8 ≤
              E0 / t * L + (m : ℝ) * t * E0 / 8 := by
            have h1 : ((ExitSubsets g i).card : ℝ) / t *
                  Real.log ((2 : ℝ) ^ (m - 1) / ((ExitSubsets g i).card : ℝ)) ≤ E0 / t * L := by
              rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
              exact div_le_div_of_nonneg_right hmlog (le_of_lt ht_pos)
            have h2 : ((m - 1 : ℕ) : ℝ) * t * ((ExitSubsets g i).card : ℝ) / 8 ≤ (m : ℝ) * t * E0 / 8 := by
              have h3 : ((m - 1 : ℕ) : ℝ) * ((ExitSubsets g i).card : ℝ) ≤ (m : ℝ) * E0 :=
                mul_le_mul hm1_le he_le_E0 (le_of_lt he_pos) (le_of_lt hm_pos)
              nlinarith
            linarith
          have h2opt : 2 * (E0 / t * L + (m : ℝ) * t * E0 / 8) = E0 * Real.sqrt (2 * (m : ℝ) * L) := by
            have hsq2 : (2 * (L / t) + (m : ℝ) * t / 4) ^ 2 = 2 * (m : ℝ) * L := by
              have h1 : (2 * (L / t) + (m : ℝ) * t / 4) ^ 2 =
                  4 * L ^ 2 / t ^ 2 + (m : ℝ) * L + (m : ℝ) ^ 2 * t ^ 2 / 16 := by
                field_simp [ne_of_gt ht_pos]; ring
              rw [h1, ht_sq]
              field_simp [ne_of_gt hL_pos, ne_of_gt hm_pos]; ring
            have hpos2 : 0 ≤ 2 * (L / t) + (m : ℝ) * t / 4 := by positivity
            have hrt : 2 * (L / t) + (m : ℝ) * t / 4 = Real.sqrt (2 * (m : ℝ) * L) := by
              rw [← hsq2, Real.sqrt_sq hpos2]
            rw [← hrt]; ring
          linarith
      -- Sum `hi_ub` over all `i : Fin m`:
      have hub_sum :
          ∑ i : Fin m, ∑ k ∈ Finset.range m,
            ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) ≤
          (m : ℝ) * E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) := by
        calc ∑ i : Fin m, ∑ k ∈ Finset.range m,
                ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ)
            ≤ ∑ _i : Fin m, E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) :=
              Finset.sum_le_sum fun i _ => hi_ub i
          _ = (m : ℝ) * E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      -- Now derive the contradiction: `(m * E0) * (1 + √(2 * m * L)) < 2^m / 18`!
      -- Notice `m * E0 = 2^m / (72 * √(m * log (m + 1)))`!
      -- So we need `1 + √(2 * m * L) < 4 * √(m * log (m + 1))`!
      -- Since `√(m * log (m + 1)) ≥ √12 > 3`, `1 < (1/2) * √(m * log (m+1))`, so it suffices to show
      -- `2 * L < (7/2)^2 * log (m + 1) = (49/4) * log (m + 1)`, i.e., `L < 6 * log (m + 1)`,
      -- i.e., `D / 2 < (m + 1)^6`!
      have hD2_lt : D / 2 < ((m + 1 : ℕ) : ℝ) ^ 6 := by
        have hlog_le_m : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)
          linarith
        have hsqrt_le : Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) := by
          rw [Real.sqrt_le_left (by positivity)]
          have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
          have h1 : (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul hm_le hlog_le_m (le_of_lt hlog_pos) (by positivity)
          linarith [sq ((m + 1 : ℕ) : ℝ)]
        have hm1_ge13 : (13 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 13 ≤ m + 1 by omega)
        have hpow4 : (36 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 4 := by
          calc (36 : ℝ) < (13 : ℝ) ^ 4 := by norm_num
            _ ≤ ((m + 1 : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hm1_ge13 4
        have hm_lt : (m : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
        have h36 : 36 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 6 := by
          calc 36 * (m : ℝ) * ((m + 1 : ℕ) : ℝ)
              < 36 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
                have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                nlinarith
            _ = 36 * ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
            _ < ((m + 1 : ℕ) : ℝ) ^ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 :=
                mul_lt_mul_of_pos_right hpow4 (by positivity)
            _ = ((m + 1 : ℕ) : ℝ) ^ 6 := by ring
        have hD2_le : D / 2 ≤ 36 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          dsimp [D]
          have : 36 * (m : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
              36 * (m : ℝ) * ((m + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
          linarith
        linarith
      have hL_lt : L < 6 * Real.log ((m + 1 : ℕ) : ℝ) := by
        dsimp [L]
        have h1 : Real.log (D / 2) < Real.log (((m + 1 : ℕ) : ℝ) ^ 6) :=
          Real.log_lt_log (by positivity) hD2_lt
        rw [Real.log_pow] at h1
        simpa using h1
      have hsqrt_ratio : 1 + Real.sqrt (2 * (m : ℝ) * L) <
          4 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
        have h1 : Real.sqrt (2 * (m : ℝ) * L) <
            Real.sqrt (12 * ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) := by
          refine Real.sqrt_lt_sqrt (by positivity) ?_
          have : 2 * (m : ℝ) * L < 2 * (m : ℝ) * (6 * Real.log ((m + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_left hL_lt (by positivity)
          linarith
        have h12 : Real.sqrt (12 * ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) =
            Real.sqrt 12 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
          Real.sqrt_mul (by norm_num) _
        have hrt12 : Real.sqrt 12 < (3.5 : ℝ) := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hrt_big : (3 : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          nlinarith
        have hmul12 : Real.sqrt 12 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) <
            3.5 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_right hrt12 hsqrt_pos
        linarith
      have hcontra : (m : ℝ) * E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) < (2 : ℝ) ^ m / 18 := by
        have hmE0 : (m : ℝ) * E0 =
            (2 : ℝ) ^ m / (72 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) := by
          dsimp [E0, D]
          field_simp [ne_of_gt hm_pos, ne_of_gt hsqrt_pos]
        rw [hmE0]
        have h1 : (2 : ℝ) ^ m / (72 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) *
              (1 + Real.sqrt (2 * (m : ℝ) * L)) <
            (2 : ℝ) ^ m / (72 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) *
              (4 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) :=
          mul_lt_mul_of_pos_left hsqrt_ratio (by positivity)
        have h2 : (2 : ℝ) ^ m / (72 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) *
              (4 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) = (2 : ℝ) ^ m / 18 := by
          field_simp [ne_of_gt hsqrt_pos]; ring
        linarith
      linarith

/-- **HEADLINE THEOREM 3 (Sharpened Chernoff–MGF Cyclic Lower Bound)**:
For every `n ≥ 3`, every `N > 0`, and every valid `n`-element subset `A ⊆ ZMod N`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (72 * (n - 1) * √((n - 1) * log n)) ≤ N`. -/
theorem cyclic_min_modulus_mgf_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (2 : ℝ) ^ (n - 1) +
      (2 : ℝ) ^ (n - 1) / (72 * ((n - 1 : ℕ) : ℝ) *
        Real.sqrt (((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤ (N : ℝ) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  have hstrict : 2 ^ m < Fintype.card (ZMod N) := by
    simpa [ZMod.card] using zmod_strict_gt_two_pow hm g hg
  have hmgf := abelian_mgf_gap_of_badChars_le_two hm g hg
    (card_two_torsion_chars_zmod_le_two N) hstrict
  simpa [ZMod.card] using hmgf

/-- **HEADLINE THEOREM 4 (Sharpened Chernoff–MGF Odd-Order Abelian Group Lower Bound)**:
For every odd-order finite abelian group `G` carrying a valid `n`-tuple (`n ≥ 3`),
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (72 * (n - 1) * √((n - 1) * log n)) ≤ |G|`. -/
theorem odd_order_abelian_mgf_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 3 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    (2 : ℝ) ^ (n - 1) +
      (2 : ℝ) ^ (n - 1) / (72 * ((n - 1 : ℕ) : ℝ) *
        Real.sqrt (((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤ (Fintype.card G : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  have hstrict : 2 ^ m < Fintype.card G := (odd_order_abelian_gap hodd (m + 1) hn g hg).1
  have hbad1 : (Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1)).card ≤ 2 := by
    obtain ⟨k, hk⟩ := hodd
    have hsub : Finset.univ.filter (fun ψ : AddChar G ℂ => ∀ x : G, ψ (2 • x) = 1) ⊆ {(0 : AddChar G ℂ)} := by
      intro ψ hψ
      rw [Finset.mem_singleton]
      have h2 := (Finset.mem_filter.mp hψ).2
      ext x
      have hcard0 : (2 * k + 1) • x = 0 := by
        rw [← hk]
        obtain ⟨t, ht⟩ := addOrderOf_dvd_card (x := x)
        rw [ht, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
      have h1 : ψ ((2 * k + 1) • x) = 1 := by rw [hcard0, AddChar.map_zero_eq_one]
      have h2k : ψ ((2 * k) • x) = 1 := by
        rw [mul_nsmul, AddChar.map_nsmul_eq_pow, h2 x, one_pow]
      have hadd : ψ ((2 * k + 1) • x) = ψ ((2 * k) • x) * ψ x := by
        rw [add_nsmul, one_nsmul, AddChar.map_add_eq_mul]
      rw [hadd, h2k, one_mul] at h1
      exact h1
    exact le_trans (Finset.card_le_card hsub) (by simp)
  simpa using abelian_mgf_gap_of_badChars_le_two hm g hg hbad1 hstrict

end MGFSharpening

/-! ### Section 8: Sharp No-Order-2-Difference Bounds & Iterated 2-Torsion Quotient Reduction -/

section TwoTorsionQuotient

/-- Any valid tuple `g : Fin n → G` is injective. -/
lemma validTuple_injective {n : ℕ} {G : Type*} [AddCommGroup G]
    (g : Fin n → G) (hg : ValidTuple g) : Function.Injective g := by
  classical
  intro i j hij
  by_contra hne
  let k : Fin n → ℕ := fun s => if s = i then 2 else if s = j then 0 else 1
  have hk_sum : ∑ s : Fin n, k s = n := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    have hsplit : ∑ s : Fin n, k s = k i + (k j + ∑ s ∈ (Finset.univ.erase i).erase j, k s) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      rw [← Finset.add_sum_erase _ _ hj]
    have hrest : ∑ s ∈ (Finset.univ.erase i).erase j, k s =
        ((Finset.univ.erase i).erase j).card := by
      calc ∑ s ∈ (Finset.univ.erase i).erase j, k s
          = ∑ _s ∈ (Finset.univ.erase i).erase j, (1 : ℕ) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
            have hsi : s ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            simp [k, hsi, hsj]
        _ = ((Finset.univ.erase i).erase j).card := by simp
    have hcard : ((Finset.univ.erase i).erase j).card + 2 = n := by
      have h1 := Finset.card_erase_add_one hj
      have h2 := Finset.card_erase_add_one (Finset.mem_univ i)
      simp only [Finset.card_univ, Fintype.card_fin] at h2
      omega
    have hki : k i = 2 := by simp [k]
    have hkj : k j = 0 := by simp [k, Ne.symm hne]
    omega
  have hk_val : ∑ s : Fin n, k s • g s = ∑ s : Fin n, g s := by
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj]
    have hrest : ∑ s ∈ (Finset.univ.erase i).erase j, k s • g s =
        ∑ s ∈ (Finset.univ.erase i).erase j, g s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsj : s ≠ j := (Finset.mem_erase.mp hs).1
      have hsi : s ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
      simp [k, hsi, hsj]
    have hki : k i = 2 := by simp [k]
    have hkj : k j = 0 := by simp [k, Ne.symm hne]
    rw [hki, hkj, hrest, zero_smul, zero_add, two_smul, hij, add_assoc]
  have h1 := hg k hk_sum hk_val i
  simp [k] at h1

/-- `ValidTuple` is preserved under additive group isomorphisms. -/
lemma validTuple_comp_addEquiv {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {g : Fin n → G} (hg : ValidTuple g) :
    ValidTuple (fun i => e (g i)) := by
  intro k hk hsum
  apply hg k hk
  apply e.injective
  simpa [map_sum, map_nsmul] using hsum

/-- **Sharp `n = 2` no-order-2-difference bound**: `|G| ≥ 3`. -/
theorem no_two_torsion_diff_two_ge_three {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin 2 → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin 2, i ≠ j → 2 • (g i - g j) ≠ 0) :
    3 ≤ Fintype.card G := by
  classical
  let a : G := diff g 0
  have ha0 : a ≠ 0 := by
    intro h
    have heq : ssum g {0} = ssum g ∅ := by simpa [ssum, a] using h
    have := ssum_injective g hg heq
    simp at this
  have h2a : 2 • a ≠ 0 := hno2 1 0 (by decide)
  have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hane : a ≠ -a := by
    intro h
    apply h2a
    rw [two_smul]
    calc a + a = -a + a := by rw [← h]
      _ = 0 := neg_add_cancel a
  let S : Finset G := {0, a, -a}
  have hcardS : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hane
    · simp [ha0.symm, hna0.symm]
  calc 3 = S.card := hcardS.symm
    _ ≤ Fintype.card G := Finset.card_le_univ S

/-- **Sharp `n = 3` no-order-2-difference bound**: `|G| ≥ 7` (attained by `{0, 1, 3} ⊆ ZMod 7`). -/
theorem no_two_torsion_diff_three_ge_seven {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin 3 → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin 3, i ≠ j → 2 • (g i - g j) ≠ 0) :
    7 ≤ Fintype.card G := by
  classical
  let a : G := diff g (0 : Fin 2)
  let b : G := diff g (1 : Fin 2)
  have ha0 : a ≠ 0 := by
    intro h
    have := ssum_injective g hg (show ssum g {0} = ssum g ∅ by simpa [ssum, a] using h)
    simp at this
  have hb0 : b ≠ 0 := by
    intro h
    have := ssum_injective g hg (show ssum g {1} = ssum g ∅ by simpa [ssum, b] using h)
    simp at this
  have hab_ne : a ≠ b := by
    intro h
    have := ssum_injective g hg (show ssum g {0} = ssum g {1} by simpa [ssum, a, b] using h)
    have : (0 : Fin 2) ∈ ({1} : Finset (Fin 2)) := by rw [← this]; simp
    simp at this
  have hab_add_ne : a + b ≠ 0 := by
    intro h
    have h01 : ssum g ({0, 1} : Finset (Fin 2)) = a + b := by
      simp [ssum, a, b]
    have := ssum_injective g hg (show ssum g ({0, 1} : Finset (Fin 2)) = ssum g ∅ by rw [h01, h]; simp [ssum])
    have : (0 : Fin 2) ∈ (∅ : Finset (Fin 2)) := by rw [← this]; simp
    simp at this
  have h2a : 2 • a ≠ 0 := hno2 1 0 (by decide)
  have h2b : 2 • b ≠ 0 := hno2 2 0 (by decide)
  have h2ab : 2 • (a - b) ≠ 0 := by
    have heq : a - b = g 1 - g 2 := by dsimp [a, b, diff]; abel
    rw [heq]
    exact hno2 1 2 (by decide)
  have h2a_b : 2 • a - b ≠ 0 := by
    intro h
    let d : Fin 2 → ℤ := ![2, -1]
    have hd_ge : ∀ j : Fin 2, (-1 : ℤ) ≤ d j := fun j => by fin_cases j <;> decide
    have hd_sum : ∑ j : Fin 2, d j ≤ 1 := by simp [Fin.sum_univ_two, d]
    have hd_rel : ∑ j : Fin 2, d j • diff g j = 0 := by
      simp only [Fin.sum_univ_two, d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2z : (2 : ℤ) • diff g 0 = 2 • a := by simp [a, two_smul]
      have hm1 : (-1 : ℤ) • diff g 1 = -b := by simp [b]
      rw [h2z, hm1, ← sub_eq_add_neg]
      exact h
    have h0 := no_valid_relation g hg d hd_ge hd_sum hd_rel 0
    simp [d] at h0
  have h2b_a : 2 • b - a ≠ 0 := by
    intro h
    let d : Fin 2 → ℤ := ![-1, 2]
    have hd_ge : ∀ j : Fin 2, (-1 : ℤ) ≤ d j := fun j => by fin_cases j <;> decide
    have hd_sum : ∑ j : Fin 2, d j ≤ 1 := by simp [Fin.sum_univ_two, d]
    have hd_rel : ∑ j : Fin 2, d j • diff g j = 0 := by
      simp only [Fin.sum_univ_two, d, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2z : (2 : ℤ) • diff g 1 = 2 • b := by simp [b, two_smul]
      have hm1 : (-1 : ℤ) • diff g 0 = -a := by simp [a]
      rw [h2z, hm1, add_comm, ← sub_eq_add_neg]
      exact h
    have h1 := no_valid_relation g hg d hd_ge hd_sum hd_rel 1
    simp [d] at h1
  -- The 7 distinct elements `{0, a, b, -a, -b, a - b, b - a}`:
  have h01 : (0 : G) ≠ a := ha0.symm
  have h02 : (0 : G) ≠ b := hb0.symm
  have h03 : (0 : G) ≠ -a := (neg_ne_zero.mpr ha0).symm
  have h04 : (0 : G) ≠ -b := (neg_ne_zero.mpr hb0).symm
  have h05 : (0 : G) ≠ a - b := (sub_ne_zero.mpr hab_ne).symm
  have h06 : (0 : G) ≠ b - a := (sub_ne_zero.mpr hab_ne.symm).symm
  have h13 : a ≠ -a := fun h => h2a (by rw [two_smul]; calc a + a = -a + a := by rw [← h]
    _ = 0 := neg_add_cancel a)
  have h14 : a ≠ -b := fun h => hab_add_ne (add_eq_zero_iff_eq_neg.mpr h)
  have h15 : a ≠ a - b := fun h => hb0 (by have h1 : a - (a - b) = 0 := sub_eq_zero.mpr h; abel_nf at h1; exact h1)
  have h16 : a ≠ b - a := fun h => h2a_b (by rw [two_smul]; have h1 : a - (b - a) = 0 := sub_eq_zero.mpr h; abel_nf at h1 ⊢; exact h1)
  have h23 : b ≠ -a := fun h => hab_add_ne (by rw [add_comm]; exact add_eq_zero_iff_eq_neg.mpr h)
  have h24 : b ≠ -b := fun h => h2b (by rw [two_smul]; calc b + b = -b + b := by rw [← h]
    _ = 0 := neg_add_cancel b)
  have h25 : b ≠ a - b := fun h => h2b_a (by rw [two_smul]; have h1 : b - (a - b) = 0 := sub_eq_zero.mpr h; abel_nf at h1 ⊢; exact h1)
  have h26 : b ≠ b - a := fun h => ha0 (by have h1 : b - (b - a) = 0 := sub_eq_zero.mpr h; abel_nf at h1; exact h1)
  have h34 : -a ≠ -b := fun h => hab_ne (neg_inj.mp h)
  have h35 : -a ≠ a - b := fun h => h2a_b (by rw [two_smul]; have h1 : (a - b) - (-a) = 0 := sub_eq_zero.mpr h.symm; abel_nf at h1 ⊢; exact h1)
  have h36 : -a ≠ b - a := fun h => hb0 (by have h1 : (b - a) - (-a) = 0 := sub_eq_zero.mpr h.symm; abel_nf at h1; exact h1)
  have h45 : -b ≠ a - b := fun h => ha0 (by have h1 : (a - b) - (-b) = 0 := sub_eq_zero.mpr h.symm; abel_nf at h1; exact h1)
  have h46 : -b ≠ b - a := fun h => h2b_a (by rw [two_smul]; have h1 : (b - a) - (-b) = 0 := sub_eq_zero.mpr h.symm; abel_nf at h1 ⊢; exact h1)
  have h56 : a - b ≠ b - a := fun h => h2ab (by rw [two_smul]; have h1 : (a - b) - (b - a) = 0 := sub_eq_zero.mpr h; abel_nf at h1 ⊢; exact h1)
  let S : Finset G := {0, a, b, -a, -b, a - b, b - a}
  have hcardS : S.card = 7 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    · simp [h56]
    · simp [h45, h46]
    · simp [h34, h35, h36]
    · simp [h23, h24, h25, h26]
    · simp [hab_ne, h13, h14, h15, h16]
    · simp [h01, h02, h03, h04, h05, h06]
  calc 7 = S.card := hcardS.symm
    _ ≤ Fintype.card G := Finset.card_le_univ S

/-- **Sharp `n ≥ 4` no-order-2-difference linear-gap theorem**:
for every finite abelian group `G`, every `n ≥ 4`, and every valid `n`-tuple `g : Fin n → G`
with no order-2 differences (`∀ i ≠ j, 2 • (g i - g j) ≠ 0`),
`2^(n - 1) + 2 * (n - 1) ≤ |G|`.
Exact and sharp at `n = 4` (`2^3 + 6 = 14`, attained by `{0, 1, 4, 6} ⊆ ZMod 14`). -/
theorem no_two_torsion_diff_linear_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 4 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin n, i ≠ j → 2 • (g i - g j) ≠ 0) :
    2 ^ (n - 1) + 2 * (n - 1) ≤ Fintype.card G := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm3 : 3 ≤ m := by omega
  simp only [Nat.add_sub_cancel]
  let P : G := ssum g Finset.univ
  let U : Finset G := Finset.univ.image (fun i : Fin m => 2 • diff g i)
  let W : Finset G := Finset.univ.image (fun i : Fin m => P - 2 • diff g i)
  -- 1. `i ↦ 2 • diff g i` is injective:
  have h2_inj : Function.Injective (fun i : Fin m => 2 • diff g i) := by
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hdiff : diff g i - diff g j = g i.succ - g j.succ := by
      dsimp [diff]; abel
    have h0 : 2 • (g i.succ - g j.succ) = 0 := by
      rw [← hdiff, smul_sub, hij, sub_self]
    exact hno2 i.succ j.succ (fun h => hne (Fin.succ_injective _ h)) h0
  have hU_card : U.card = m := by
    rw [Finset.card_image_of_injective _ h2_inj, Finset.card_univ, Fintype.card_fin]
  have hW_inj : Function.Injective (fun i : Fin m => P - 2 • diff g i) := by
    intro i j hij
    exact h2_inj (sub_right_injective hij)
  have hW_card : W.card = m := by
    rw [Finset.card_image_of_injective _ hW_inj, Finset.card_univ, Fintype.card_fin]
  -- 2. Helper: `2 • diff g i ∉ SigmaSet g` for every `i`:
  have h2_not_sigma : ∀ i : Fin m, 2 • diff g i ∉ SigmaSet g := by
    intro i hmem
    rcases Finset.mem_image.mp hmem with ⟨T, _, hT⟩
    by_cases hTe : T = ∅
    · subst hTe
      simp only [ssum, Finset.sum_empty] at hT
      exact hno2 i.succ 0 (Fin.succ_ne_zero i) hT.symm
    · by_cases hi : i ∈ T
      · have h1 : ssum g {i} = ssum g (T.erase i) := by
          have hT' : ssum g T = diff g i + ssum g (T.erase i) := by
            unfold ssum; rw [← Finset.add_sum_erase _ _ hi]
          rw [hT', two_smul] at hT
          simpa [ssum] using (add_left_cancel hT).symm
        have heq := ssum_injective g hg h1
        have : i ∈ T.erase i := by rw [← heq]; simp
        exact (Finset.mem_erase.mp this).1 rfl
      · have hle := level_drop g hg i (Finset.notMem_empty i) hi
          (by simpa [ssum] using hT.symm)
        simp only [Finset.card_empty] at hle
        have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hTe)
        omega
  -- 3. `Disjoint (SigmaSet g) U`:
  have hdisj_SU : Disjoint (SigmaSet g) U := by
    rw [Finset.disjoint_left]
    intro x hxS hxU
    rcases Finset.mem_image.mp hxU with ⟨i, _, rfl⟩
    exact h2_not_sigma i hxS
  -- 4. `Disjoint (SigmaSet g) W`:
  have hdisj_SW : Disjoint (SigmaSet g) W := by
    rw [Finset.disjoint_left]
    intro x hxS hxW
    rcases Finset.mem_image.mp hxS with ⟨T, _, rfl⟩
    rcases Finset.mem_image.mp hxW with ⟨i, _, hEq⟩
    have hcomp : ssum g T + ssum g Tᶜ = P := by
      dsimp [P, ssum]
      exact Finset.sum_add_sum_compl T (diff g)
    have h2eq : ssum g Tᶜ = 2 • diff g i := by
      have : ssum g Tᶜ = P - ssum g T := eq_sub_of_add_eq' hcomp
      rw [this, ← hEq, sub_sub_cancel]
    exact h2_not_sigma i (Finset.mem_image.mpr ⟨Tᶜ, Finset.mem_univ _, h2eq⟩)
  -- 5. `Disjoint U W` (uses `m ≥ 3` via `no_valid_relation`!):
  have hdisj_UW : Disjoint U W := by
    rw [Finset.disjoint_left]
    intro x hxU hxW
    rcases Finset.mem_image.mp hxU with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxW with ⟨j, _, hEq⟩
    -- `P - 2 • a_j = 2 • a_i`, i.e., `2 • a_i + 2 • a_j - P = 0`
    let d : Fin m → ℤ := fun k => (if k = i then 2 else 0) + (if k = j then 2 else 0) - 1
    have hd_ge : ∀ k : Fin m, (-1 : ℤ) ≤ d k := fun k => by dsimp [d]; split_ifs <;> omega
    have hd_sum : ∑ k : Fin m, d k ≤ 1 := by
      have : ∑ k : Fin m, d k = 2 + 2 - (m : ℤ) := by
        simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      omega
    have hd_rel : ∑ k : Fin m, d k • diff g k = 0 := by
      have h1 : ∑ k : Fin m, d k • diff g k =
          (2 : ℤ) • diff g i + (2 : ℤ) • diff g j - P := by
        simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ite_smul, P, ssum]
      have h2i : (2 : ℤ) • diff g i = 2 • diff g i := by simp [two_smul]
      have h2j : (2 : ℤ) • diff g j = 2 • diff g j := by simp [two_smul]
      rw [h1, h2i, h2j]
      have hadd : 2 • diff g i + 2 • diff g j = P := by
        have := eq_add_of_sub_eq hEq
        simpa [add_comm] using this.symm
      rw [hadd, sub_self]
    have hdi := no_valid_relation g hg d hd_ge hd_sum hd_rel i
    dsimp [d] at hdi
    split_ifs at hdi <;> omega
  -- 6. Total cardinality `|SigmaSet g ∪ U ∪ W| = 2^m + 2*m ≤ |G|`:
  have hdisj_SU_W : Disjoint (SigmaSet g ∪ U) W :=
    Finset.disjoint_union_left.mpr ⟨hdisj_SW, hdisj_UW⟩
  have hcard_total : (SigmaSet g ∪ U ∪ W).card = 2 ^ m + 2 * m := by
    rw [Finset.card_union_of_disjoint hdisj_SU_W, Finset.card_union_of_disjoint hdisj_SU,
      card_sigmaSet g hg, hU_card, hW_card]
    omega
  calc 2 ^ m + 2 * m = (SigmaSet g ∪ U ∪ W).card := hcard_total.symm
    _ ≤ Fintype.card G := Finset.card_le_univ _

/-- Single-step 2-torsion quotient: if a valid `(m + 1)`-tuple has an order-2 difference
`v = g i - g j` (`i ≠ j`, `2 • v = 0`), then `H = {0, v} ≤ G` has order 2 and deleting `i`
yields a valid `m`-tuple in `G ⧸ H`. -/
lemma single_step_two_torsion_quotient {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    (g : Fin (m + 1) → G) (hg : ValidTuple g)
    {i j : Fin (m + 1)} (hij : i ≠ j) (hv2 : 2 • (g i - g j) = 0) :
    ∃ (H : AddSubgroup G) (g' : Fin m → G ⧸ H),
      Nat.card H = 2 ∧ ValidTuple g' := by
  classical
  let v : G := g i - g j
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (fun h => hij (validTuple_injective g hg h))
  have hv_add : v + v = 0 := by rwa [two_smul] at hv2
  have hv_neg : -v = v := neg_eq_iff_add_eq_zero.mpr hv_add
  let H : AddSubgroup G :=
    { carrier := {0, v}
      zero_mem' := by simp
      add_mem' := by
        rintro a b (rfl | rfl) (rfl | rfl) <;> simp [hv_add]
      neg_mem' := by
        rintro a (rfl | rfl) <;> simp [hv_neg] }
  have hH_card : Nat.card H = 2 := by
    rw [Nat.card_eq_fintype_card]
    have hset : (Finset.univ.filter (fun x : G => x ∈ H)) = {0, v} := by
      ext x; simp [H]
    calc Fintype.card H
        = (Finset.univ.filter (fun x : G => x ∈ H)).card := Fintype.card_subtype _
      _ = ({0, v} : Finset G).card := by rw [hset]
      _ = 2 := Finset.card_pair hv_ne.symm
  obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hij.symm
  let g' : Fin m → G ⧸ H := fun r => QuotientAddGroup.mk' H (g (i.succAbove r))
  refine ⟨H, g', hH_card, ?_⟩
  intro k hk hsum
  have hmk_eq : QuotientAddGroup.mk' H (∑ r : Fin m, k r • g (i.succAbove r)) =
      QuotientAddGroup.mk' H (∑ r : Fin m, g (i.succAbove r)) := by
    simpa [g', map_sum, map_nsmul] using hsum
  have hdiff_mem : (∑ r : Fin m, k r • g (i.succAbove r)) - (∑ r : Fin m, g (i.succAbove r)) ∈ H := by
    have hq : QuotientAddGroup.mk' H
        ((∑ r : Fin m, k r • g (i.succAbove r)) - (∑ r : Fin m, g (i.succAbove r))) = 0 := by
      rw [map_sub, hmk_eq, sub_self]
    exact (QuotientAddGroup.eq_zero_iff _).mp hq
  rcases hdiff_mem with h0 | hv_eq
  · -- Subcase 1: difference is `0`; extend by `1` at `i`.
    have heq_sum : ∑ r : Fin m, k r • g (i.succAbove r) = ∑ r : Fin m, g (i.succAbove r) :=
      sub_eq_zero.mp h0
    let K : Fin (m + 1) → ℕ := Fin.insertNth i 1 k
    have hK_count : ∑ s : Fin (m + 1), K s = m + 1 := by
      rw [Fin.sum_univ_succAbove _ i]
      simp [K, hk, add_comm]
    have hK_val : ∑ s : Fin (m + 1), K s • g s = ∑ s : Fin (m + 1), g s := by
      rw [Fin.sum_univ_succAbove _ i]
      conv_rhs => rw [Fin.sum_univ_succAbove _ i]
      simp [K, heq_sum]
    have hall := hg K hK_count hK_val
    intro r
    simpa [K] using hall (i.succAbove r)
  · -- Subcase 2: difference is `v = g i - g j`; extend by `0` at `i` and `+1` at `j = i.succAbove j0`.
    have heq_sum : ∑ r : Fin m, k r • g (i.succAbove r) =
        (∑ r : Fin m, g (i.succAbove r)) + (g i - g j) := eq_add_of_sub_eq' hv_eq
    let k' : Fin m → ℕ := fun r => if r = j0 then k r + 1 else k r
    let K : Fin (m + 1) → ℕ := Fin.insertNth i 0 k'
    have hk'_sum : ∑ r : Fin m, k' r = m + 1 := by
      have h1 : ∑ r : Fin m, k' r = ∑ r : Fin m, (k r + if r = j0 then 1 else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [k']; split_ifs <;> omega
      rw [h1, Finset.sum_add_distrib, hk]
      simp
    have hK_count : ∑ s : Fin (m + 1), K s = m + 1 := by
      rw [Fin.sum_univ_succAbove _ i]
      simp [K, hk'_sum]
    have hk'_val : ∑ r : Fin m, k' r • g (i.succAbove r) =
        (∑ r : Fin m, k r • g (i.succAbove r)) + g j := by
      have h1 : ∑ r : Fin m, k' r • g (i.succAbove r) =
          ∑ r : Fin m, (k r • g (i.succAbove r) + if r = j0 then g (i.succAbove r) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        dsimp [k']
        split_ifs with hr
        · rw [add_smul, one_smul]
        · rw [add_zero]
      rw [h1, Finset.sum_add_distrib]
      simp [hj0]
    have hK_val : ∑ s : Fin (m + 1), K s • g s = ∑ s : Fin (m + 1), g s := by
      rw [Fin.sum_univ_succAbove _ i]
      conv_rhs => rw [Fin.sum_univ_succAbove _ i]
      simp only [K, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_smul, zero_add]
      rw [hk'_val, heq_sum]
      abel
    have hKi := hg K hK_count hK_val i
    simp [K] at hKi

/-- Third isomorphism equivalence `(G ⧸ H) ⧸ W ≃+ G ⧸ W.comap (QuotientAddGroup.mk' H)`. -/
private def quotientQuotientEquivComap {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) (W : AddSubgroup (G ⧸ H)) :
    (G ⧸ H) ⧸ W ≃+ G ⧸ W.comap (QuotientAddGroup.mk' H) :=
  let V := W.comap (QuotientAddGroup.mk' H)
  let f1 : G ⧸ H →+ G ⧸ V :=
    QuotientAddGroup.lift H (QuotientAddGroup.mk' V) (by
      intro x hx
      rw [AddMonoidHom.mem_ker, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' H x ∈ W
      have : QuotientAddGroup.mk' H x = 0 := (QuotientAddGroup.eq_zero_iff x).mpr hx
      rw [this]
      exact W.zero_mem)
  let toF : (G ⧸ H) ⧸ W →+ G ⧸ V :=
    QuotientAddGroup.lift W f1 (by
      intro q hq
      rw [AddMonoidHom.mem_ker]
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H q
      change QuotientAddGroup.mk' V x = 0
      exact (QuotientAddGroup.eq_zero_iff x).mpr hq)
  let invF : G ⧸ V →+ (G ⧸ H) ⧸ W :=
    QuotientAddGroup.lift V ((QuotientAddGroup.mk' W).comp (QuotientAddGroup.mk' H)) (by
      intro x hx
      rw [AddMonoidHom.mem_ker]
      change QuotientAddGroup.mk' W (QuotientAddGroup.mk' H x) = 0
      exact (QuotientAddGroup.eq_zero_iff _).mpr hx)
  { toFun := toF
    invFun := invF
    map_add' := toF.map_add'
    left_inv := by
      intro q
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective W q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H y
      rfl
    right_inv := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective V q
      rfl }

/-- **HEADLINE THEOREM 5 (Iterated 2-Torsion Quotient Reduction Theorem)**:
For every finite abelian group `G` and every valid `n`-tuple (`n ≥ 1`), there exist
`1 ≤ t ≤ n`, a subgroup `V ≤ G` of order `2^(n - t)`, and a valid `t`-tuple `h : Fin t → G ⧸ V`
with **no order-2 differences** (`∀ i ≠ j, 2 • (h i - h j) ≠ 0`). -/
theorem iterated_two_torsion_reduction (n : ℕ) (hn : 1 ≤ n) :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] (g : Fin n → G), ValidTuple g →
      ∃ (t : ℕ) (_ : 1 ≤ t) (_ : t ≤ n) (V : AddSubgroup G) (h : Fin t → G ⧸ V),
        Nat.card V = 2 ^ (n - t) ∧ ValidTuple h ∧
          (∀ i j : Fin t, i ≠ j → 2 • (h i - h j) ≠ 0) := by
  induction n with
  | zero => omega
  | succ m ih =>
    intro G _ _ g hg
    classical
    by_cases hno2 : ∀ i j : Fin (m + 1), i ≠ j → 2 • (g i - g j) ≠ 0
    · -- Base case: no order-2 differences; take `V = ⊥` and `t = m + 1`.
      let e : G ≃+ G ⧸ (⊥ : AddSubgroup G) := (QuotientAddGroup.quotientBot).symm
      refine ⟨m + 1, by omega, le_rfl, ⊥, fun i => e (g i), ?_, validTuple_comp_addEquiv e hg, ?_⟩
      · simp
      · intro i j hij h0
        apply hno2 i j hij
        apply e.injective
        simpa [map_nsmul, map_sub, map_zero] using h0
    · -- Inductive step: extract an order-2 difference `v = g i - g j` and quotient by `H = {0, v}`.
      push Not at hno2
      rcases hno2 with ⟨i, j, hij, hv2⟩
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        exact hij (Fin.ext (by omega))
      obtain ⟨H, g', hH_card, hg'⟩ := single_step_two_torsion_quotient g hg hij hv2
      have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
      obtain ⟨t, ht1, htm, W, h', hW_card, hh'_val, hh'_no2⟩ := ih hm1 g' hg'
      let V : AddSubgroup G := W.comap (QuotientAddGroup.mk' H)
      let e : (G ⧸ H) ⧸ W ≃+ G ⧸ V := quotientQuotientEquivComap H W
      -- Compute `Nat.card V = 2 ^ (m + 1 - t)` via Lagrange's theorem and `e`:
      have hV_card : Nat.card V = 2 ^ (m + 1 - t) := by
        have hG_V : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
          simpa [AddSubgroup.index_eq_card] using V.index_mul_card
        have hG_H : Nat.card (G ⧸ H) * Nat.card H = Nat.card G := by
          simpa [AddSubgroup.index_eq_card] using H.index_mul_card
        have hGH_W : Nat.card ((G ⧸ H) ⧸ W) * Nat.card W = Nat.card (G ⧸ H) := by
          simpa [AddSubgroup.index_eq_card] using W.index_mul_card
        have he_card : Nat.card ((G ⧸ H) ⧸ W) = Nat.card (G ⧸ V) := Nat.card_congr e.toEquiv
        have hmul_eq : Nat.card (G ⧸ V) * Nat.card V =
            Nat.card (G ⧸ V) * (Nat.card W * Nat.card H) := by
          calc Nat.card (G ⧸ V) * Nat.card V = Nat.card G := hG_V
            _ = Nat.card (G ⧸ H) * Nat.card H := hG_H.symm
            _ = (Nat.card ((G ⧸ H) ⧸ W) * Nat.card W) * Nat.card H := by rw [hGH_W]
            _ = Nat.card (G ⧸ V) * (Nat.card W * Nat.card H) := by rw [he_card, mul_assoc]
        have hq_pos : 0 < Nat.card (G ⧸ V) := Nat.card_pos
        have hV_eq : Nat.card V = Nat.card W * Nat.card H :=
          Nat.eq_of_mul_eq_mul_left hq_pos hmul_eq
        rw [hV_eq, hW_card, hH_card]
        have hexp : m + 1 - t = (m - t) + 1 := by omega
        rw [hexp, pow_succ]
      refine ⟨t, ht1, by omega, V, fun r => e (h' r), hV_card, validTuple_comp_addEquiv e hh'_val, ?_⟩
      intro r s hrs h0
      apply hh'_no2 r s hrs
      apply e.injective
      simpa [map_nsmul, map_sub, map_zero] using h0

/-- **HEADLINE THEOREM 6 (Universal Non-Elementary-2 Finite Abelian Group Gap)**:
For every finite abelian group `G` and every valid `n`-tuple (`n ≥ 3`),
**either** `|G| = 2^(n - 1)` and `G` has exponent 2 (`G ≅ (ℤ/2ℤ)^(n - 1)`),
**or** `min (3 * 2^(n - 2)) (2^(n - 1) + 2 * (n - 1)) ≤ |G|`. -/
theorem non_elem2_abelian_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 3 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      min (3 * 2 ^ (n - 2)) (2 ^ (n - 1) + 2 * (n - 1)) ≤ Fintype.card G := by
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
    refine Finset.sum_eq_zero fun j _ => ?_
    exact diff_two_smul_eq_zero_of_card_eq g hg hEq j
  · right
    obtain ⟨t, ht1, htn, V, h, hV_card, hh_val, hh_no2⟩ :=
      iterated_two_torsion_reduction (m + 1) (by omega) g hg
    have : Fintype (G ⧸ V) := Fintype.ofFinite (G ⧸ V)
    have hLag : Fintype.card G = Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t) := by
      have h1 : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
        simpa [AddSubgroup.index_eq_card] using V.index_mul_card
      rw [hV_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      exact h1.symm
    have hsub2 : m + 1 - 2 = m - 1 := by omega
    rw [hsub2]
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      simp only [Nat.add_sub_cancel] at hLag
      have hq_ge2 : 2 ≤ Fintype.card (G ⧸ V) := by
        have hpos : 0 < Fintype.card (G ⧸ V) := Fintype.card_pos
        by_contra hlt
        have hq1 : Fintype.card (G ⧸ V) = 1 := by omega
        rw [hq1, one_mul] at hLag
        exact hEq hLag
      have hge : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
        have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        calc 3 * 2 ^ (m - 1) ≤ 4 * 2 ^ (m - 1) := by omega
          _ = 2 * 2 ^ m := by rw [h2m]; ring
          _ ≤ Fintype.card (G ⧸ V) * 2 ^ m := Nat.mul_le_mul_right _ hq_ge2
          _ = Fintype.card G := hLag.symm
      exact le_trans (min_le_left _ _) hge
    · by_cases ht_eq2 : t = 2
      · subst ht_eq2
        have hq_ge3 : 3 ≤ Fintype.card (G ⧸ V) := no_two_torsion_diff_two_ge_three h hh_val hh_no2
        have hge : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
          rw [hLag, show m + 1 - 2 = m - 1 by omega]
          exact Nat.mul_le_mul_right _ hq_ge3
        exact le_trans (min_le_left _ _) hge
      · by_cases ht_eq3 : t = 3
        · subst ht_eq3
          have hq_ge7 : 7 ≤ Fintype.card (G ⧸ V) := no_two_torsion_diff_three_ge_seven h hh_val hh_no2
          have hge : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
            have hpow : 2 ^ (m - 1) = 2 * 2 ^ (m + 1 - 3) := by
              have : m - 1 = (m + 1 - 3) + 1 := by omega
              conv_lhs => rw [this, pow_succ']
            rw [hLag, hpow]
            calc 3 * (2 * 2 ^ (m + 1 - 3)) = 6 * 2 ^ (m + 1 - 3) := by ring
              _ ≤ 7 * 2 ^ (m + 1 - 3) := by omega
              _ ≤ Fintype.card (G ⧸ V) * 2 ^ (m + 1 - 3) := Nat.mul_le_mul_right _ hq_ge7
          exact le_trans (min_le_left _ _) hge
        · have ht_ge4 : 4 ≤ t := by omega
          have hq_lin : 2 ^ (t - 1) + 2 * (t - 1) ≤ Fintype.card (G ⧸ V) :=
            no_two_torsion_diff_linear_gap t ht_ge4 h hh_val hh_no2
          have hpow_comb : 2 ^ (t - 1) * 2 ^ (m + 1 - t) = 2 ^ m := by
            rw [← pow_add]
            congr 1; omega
          have hpow_ge : ∀ d : ℕ, d + 1 ≤ 2 ^ d := by
            intro d
            induction d with
            | zero => norm_num
            | succ k ihk => rw [pow_succ]; omega
          have hlin_boost : m ≤ (t - 1) * 2 ^ (m + 1 - t) := by
            have hd := hpow_ge (m + 1 - t)
            have ht1_pos : 1 ≤ t - 1 := by omega
            have h1 : (t - 1) * ((m + 1 - t) + 1) ≤ (t - 1) * 2 ^ (m + 1 - t) :=
              Nat.mul_le_mul_left _ hd
            have h2 : m ≤ (t - 1) * ((m + 1 - t) + 1) := by
              have : (t - 1) * ((m + 1 - t) + 1) = (t - 1) * (m + 1 - t) + (t - 1) := by ring
              have h3 : 1 * (m + 1 - t) ≤ (t - 1) * (m + 1 - t) :=
                Nat.mul_le_mul_right _ ht1_pos
              omega
            omega
          have hge : 2 ^ m + 2 * m ≤ Fintype.card G := by
            calc 2 ^ m + 2 * m
                ≤ 2 ^ m + 2 * ((t - 1) * 2 ^ (m + 1 - t)) := by omega
              _ = (2 ^ (t - 1) + 2 * (t - 1)) * 2 ^ (m + 1 - t) := by
                  rw [add_mul, hpow_comb]; ring
              _ ≤ Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t) := Nat.mul_le_mul_right _ hq_lin
              _ = Fintype.card G := hLag.symm
          exact le_trans (min_le_right _ _) hge

/-- **Exact Conceptual Proof of Conjecture 1 at `n = 3`**: `N ≥ 6`. -/
theorem cyclic_min_modulus_three (N : ℕ) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = 3) (hval : IsValidMod A) : 6 ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_gap 3 (by decide) g hg with ⟨hcard4, hexp2⟩ | hmin
  · exfalso
    rw [ZMod.card] at hcard4
    subst hcard4
    have h1 := hexp2 (1 : ZMod 4)
    revert h1; decide
  · simpa [ZMod.card] using hmin

/-- **Exact Conceptual Proof of Conjecture 1 at `n = 4`**: `N ≥ 12`. -/
theorem cyclic_min_modulus_four (N : ℕ) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = 4) (hval : IsValidMod A) : 12 ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_gap 4 (by decide) g hg with ⟨hcard8, hexp2⟩ | hmin
  · exfalso
    rw [ZMod.card] at hcard8
    subst hcard8
    have h1 := hexp2 (1 : ZMod 8)
    revert h1; decide
  · simpa [ZMod.card] using hmin

end TwoTorsionQuotient

end MinModulusGap
