import MinModulusGapBollobas

/-!
# General-`n` Type-A (`NoTwoTorsionDiff` / Half-Turn-Free) Structural Lower Bounds

This module proves two general-`n` structural theorems for Type-A (half-turn-free /
no-order-2-difference) valid sets, directly addressing the gap between the universal
`(23/16) · 2^(n-1)` lower bound and the conjectured Type-A threshold `2^n - 2` (even `n`) /
`2^n - 1` (odd `n`):

1. **Order-3 Difference Super-Ceiling (`order3_no_two_torsion_diff_super_ceiling`)**:
   In general abelian groups allowing order-2 differences, the order-3 branch is tight at
   `(3/2) · 2^(n-1)` (attained by `ℤ/3ℤ × (ℤ/2ℤ)^(n-2)`). Under `NoTwoTorsionDiff`, we prove
   that in `Q = G ⧸ ⟨d_i⟩`, at most ONE remaining difference `d_j` can have `2 • d_j + ⟨d_i⟩`
   inside the projected subset-sum set `Σ_Q`, forcing:
   - `3 * 2^(n - 2) + (n - 3) ≤ |G|` and
   - `3 * 2^(n - 2) + 3 ≤ |G|` for all `n ≥ 4`,
   strictly breaking the `(3/2) · 2^(n-1)` general-abelian ceiling for every `n ≥ 4`.

2. **Even-Modulus Parity Decomposition & Unbalanced-Parity Type-A Reduction**
   (`even_modulus_parity_decomposition`, `even_modulus_same_parity_super_bound`,
   `even_modulus_unbalanced_parity_reduction`, `even_modulus_unbalanced_parity_from_prev_bound`):
   For any `M > 0` and any valid half-turn-free `n`-subset `A ⊆ ZMod (2 * M)`:
   - Partitioning `A` by parity modulo `2` and dividing by `2` produces two valid,
     **half-turn-free** subsets `A_even, A_odd ⊆ ZMod M` with `#A_even + #A_odd = #A`.
   - If all elements have the same parity (`n ≥ 3`), `2^n < 2 * M` unconditionally
     (exceeding the Type-A threshold `2^n - 2` / `2^n - 1`).
   - If `min(#A_even, #A_odd) ≤ 1` (the exact parity structure of the extremal even Type-A
     construction at `N = 2^n - 2`), then `ZMod M` contains a valid half-turn-free
     `(n - 1)`-subset; hence the odd-size Type-A bound `2^(n - 1) - 1 ≤ M` immediately implies
     `2^n - 2 ≤ 2 * M` for every even `n`.
-/

open Finset
open scoped BigOperators

namespace MinModulusGap.TypeAStructure

section Order3SuperCeiling

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq G] in
/-- Under `ValidTuple g`, `NoTwoTorsionDiff`, and `3 • diff g i = 0`, any `j ≠ i` whose double
`2 • diff g j` lands in `Σ(Fin m \ {i}) + ⟨diff g i⟩` must satisfy `2 • diff g j + diff g i = diff g k`
for some `k ≠ i` (with `k ≠ j`). -/
theorem order3_doubling_mem_quotient_imp (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (i j : Fin m) (hji : j ≠ i) (h3i : 3 • diff g i = 0)
    (S : Finset (Fin m)) (hiS : i ∉ S) (c : Fin 3)
    (heq : 2 • diff g j = ssum g S + c.val • diff g i) :
    ∃ k : Fin m, k ≠ i ∧ k ≠ j ∧ 2 • diff g j + diff g i = diff g k := by
  have h2j : 2 • diff g j ≠ 0 := hno2 j.succ 0 (Fin.succ_ne_zero j)
  -- First rule out `j ∈ S` (would yield a subset-sum collision mod `⟨diff g i⟩`).
  have hjS : j ∉ S := by
    intro hjS
    have hsplit : ssum g S = diff g j + ssum g (S.erase j) := by
      unfold ssum; rw [← Finset.add_sum_erase _ _ hjS]
    rw [hsplit, two_nsmul] at heq
    have hcancel : diff g j = ssum g (S.erase j) + c.val • diff g i := by
      have h1 : diff g j + diff g j = diff g j + (ssum g (S.erase j) + c.val • diff g i) := by
        calc diff g j + diff g j = diff g j + ssum g (S.erase j) + c.val • diff g i := heq
          _ = diff g j + (ssum g (S.erase j) + c.val • diff g i) := by abel
      exact add_left_cancel h1
    have hiEr : i ∉ S.erase j := fun h => hiS (Finset.mem_of_mem_erase h)
    fin_cases c
    · simp only [zero_smul, add_zero] at hcancel
      have hss : ssum g {j} = ssum g (S.erase j) := by simpa [ssum] using hcancel
      have hEq := ssum_injective g hg hss
      exact Finset.notMem_erase j S (hEq ▸ Finset.mem_singleton_self j)
    · simp only [one_smul] at hcancel
      have hss : ssum g {j} = ssum g (insert i (S.erase j)) := by
        unfold ssum; rw [Finset.sum_singleton, Finset.sum_insert hiEr, add_comm]; exact hcancel
      have hEq := ssum_injective g hg hss
      have hi_in : i ∈ ({j} : Finset (Fin m)) := hEq ▸ Finset.mem_insert_self i _
      exact hji.symm (Finset.mem_singleton.mp hi_in)
    · change diff g j = ssum g (S.erase j) + 2 • diff g i at hcancel
      have hss : ssum g (insert i {j}) = ssum g (S.erase j) := by
        unfold ssum
        rw [Finset.sum_insert (by simp [hji.symm]), Finset.sum_singleton]
        calc diff g i + diff g j
            = diff g i + (ssum g (S.erase j) + 2 • diff g i) := by rw [hcancel]
          _ = ssum g (S.erase j) + (diff g i + 2 • diff g i) := by abel
          _ = ssum g (S.erase j) + 3 • diff g i := by
              rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
          _ = ssum g (S.erase j) := by rw [h3i, add_zero]
      have hEq := ssum_injective g hg hss
      have hi_in : i ∈ S.erase j := hEq ▸ Finset.mem_insert_self i _
      exact hiEr hi_in
  -- Now split on `c : Fin 3`.
  fin_cases c
  · -- `c = 0`: `2 • diff g j = ssum g S`
    exfalso
    simp only [zero_smul, add_zero] at heq
    by_cases hS0 : S = ∅
    · rw [hS0, ssum, Finset.sum_empty] at heq; exact h2j heq
    · have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hS0)
      let d : Fin m → ℤ := fun x => (if x = j then 2 else 0) - (if x ∈ S then 1 else 0)
      have hd_ge : ∀ x, -1 ≤ d x := fun x => by dsimp [d]; split_ifs <;> omega
      have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
        have hcalc : ∑ x : Fin m, d x = 2 - (S.card : ℤ) := by
          simp only [d, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
        omega
      have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
        have hcalc : ∑ x : Fin m, d x • diff g x = (2 : ℤ) • diff g j - ssum g S := by
          simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_zsmul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
          rfl
        rw [hcalc, show (2 : ℤ) • diff g j = 2 • diff g j from natCast_zsmul _ 2, heq, sub_self]
      have hdj := no_valid_relation g hg d hd_ge hd_sum hd_val j
      simp [d, hjS] at hdj
  · -- `c = 1`: `2 • diff g j = ssum g (insert i S)`
    exfalso
    simp only [one_smul] at heq
    let S' := insert i S
    have hjS' : j ∉ S' := by simp [S', hji, hjS]
    have hS'pos : 1 ≤ S'.card := by rw [Finset.card_insert_of_notMem hiS]; omega
    have heq' : 2 • diff g j = ssum g S' := by
      unfold ssum; rw [Finset.sum_insert hiS, add_comm]; exact heq
    let d : Fin m → ℤ := fun x => (if x = j then 2 else 0) - (if x ∈ S' then 1 else 0)
    have hd_ge : ∀ x, -1 ≤ d x := fun x => by dsimp [d]; split_ifs <;> omega
    have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
      have hcalc : ∑ x : Fin m, d x = 2 - (S'.card : ℤ) := by
        simp only [d, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      omega
    have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
      have hcalc : ∑ x : Fin m, d x • diff g x = (2 : ℤ) • diff g j - ssum g S' := by
        simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_zsmul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
        rfl
      rw [hcalc, show (2 : ℤ) • diff g j = 2 • diff g j from natCast_zsmul _ 2, heq', sub_self]
    have hdj := no_valid_relation g hg d hd_ge hd_sum hd_val j
    simp [d, hjS'] at hdj
  · -- `c = 2`: `2 • diff g j + diff g i = ssum g S`
    change 2 • diff g j = ssum g S + 2 • diff g i at heq
    have heq2 : 2 • diff g j + diff g i = ssum g S := by
      calc 2 • diff g j + diff g i
          = ssum g S + (2 • diff g i + diff g i) := by rw [heq]; abel
        _ = ssum g S + 3 • diff g i := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, one_nsmul]
        _ = ssum g S := by rw [h3i, add_zero]
    by_cases hS0 : S.card = 0
    · exfalso
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      rw [hSe, ssum, Finset.sum_empty] at heq2
      have h2diff : 2 • (g j.succ - g i.succ) = 0 := by
        have hsub : g j.succ - g i.succ = diff g j - diff g i := by unfold diff; abel
        rw [hsub, smul_sub]
        calc 2 • diff g j - 2 • diff g i
            = (2 • diff g j + diff g i) - (diff g i + 2 • diff g i) := by abel
          _ = 0 - 3 • diff g i := by
              rw [heq2, show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
          _ = 0 := by rw [h3i, sub_zero]
      exact hno2 j.succ i.succ (Fin.succ_injective _ |>.ne hji) h2diff
    · by_cases hS1 : S.card = 1
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS1
        have hki : k ≠ i := fun h => hiS (h ▸ Finset.mem_singleton_self k)
        have hkj : k ≠ j := fun h => hjS (h ▸ Finset.mem_singleton_self k)
        exact ⟨k, hki, hkj, by simpa [ssum] using heq2⟩
      · exfalso
        have hSge2 : 2 ≤ S.card := by omega
        let d : Fin m → ℤ := fun x =>
          (if x = j then 2 else 0) + (if x = i then 1 else 0) - (if x ∈ S then 1 else 0)
        have hd_ge : ∀ x, -1 ≤ d x := fun x => by dsimp [d]; split_ifs <;> omega
        have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
          have hcalc : ∑ x : Fin m, d x = 2 + 1 - (S.card : ℤ) := by
            simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter,
              Finset.univ_inter]
          omega
        have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
          have hcalc : ∑ x : Fin m, d x • diff g x =
              (2 : ℤ) • diff g j + diff g i - ssum g S := by
            simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
              ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
              Finset.sum_ite_mem, Finset.univ_inter]
            rfl
          rw [hcalc, show (2 : ℤ) • diff g j = 2 • diff g j from natCast_zsmul _ 2, heq2, sub_self]
        have hdj := no_valid_relation g hg d hd_ge hd_sum hd_val j
        simp [d, hji, hjS] at hdj

omit [Fintype G] [DecidableEq G] in
/-- Under `ValidTuple g`, `NoTwoTorsionDiff`, and `3 • diff g i = 0`, **at most ONE** `j ≠ i`
can satisfy `∃ k ≠ i, 2 • diff g j + diff g i = diff g k`. -/
theorem order3_at_most_one_doubling_hit (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (i j₁ j₂ k₁ k₂ : Fin m)
    (hj₁i : j₁ ≠ i) (hj₂i : j₂ ≠ i) (hk₁i : k₁ ≠ i) (hk₂i : k₂ ≠ i)
    (h3i : 3 • diff g i = 0)
    (heq₁ : 2 • diff g j₁ + diff g i = diff g k₁)
    (heq₂ : 2 • diff g j₂ + diff g i = diff g k₂) :
    j₁ = j₂ := by
  by_contra hne
  have hk_ne : k₁ ≠ k₂ := by
    intro hkeq
    subst hkeq
    have h2eq : 2 • (g j₁.succ - g j₂.succ) = 0 := by
      have hsub : g j₁.succ - g j₂.succ = diff g j₁ - diff g j₂ := by unfold diff; abel
      rw [hsub, smul_sub]
      have h1 : 2 • diff g j₁ = 2 • diff g j₂ := add_right_cancel (heq₁.trans heq₂.symm)
      rw [h1, sub_self]
    exact hno2 j₁.succ j₂.succ (Fin.succ_injective _ |>.ne hne) h2eq
  let d : Fin m → ℤ := fun x =>
    (if x = j₁ then 2 else 0) + (if x = j₂ then 2 else 0) -
    (if x = k₁ then 1 else 0) - (if x = k₂ then 1 else 0) - (if x = i then 1 else 0)
  have hd_ge : ∀ x, -1 ≤ d x := by
    intro x
    dsimp [d]
    by_cases xk1 : x = k₁
    · subst xk1; simp only [↓reduceIte, hk_ne, hk₁i]; split_ifs <;> omega
    · by_cases xk2 : x = k₂
      · subst xk2; simp only [xk1, ↓reduceIte, hk₂i]; split_ifs <;> omega
      · simp only [xk1, xk2, ↓reduceIte]; split_ifs <;> omega
  have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
    have hcalc : ∑ x : Fin m, d x = 2 + 2 - 1 - 1 - 1 := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    omega
  have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
    have hcalc : ∑ x : Fin m, d x • diff g x =
        (2 : ℤ) • diff g j₁ + (2 : ℤ) • diff g j₂ - diff g k₁ - diff g k₂ - diff g i := by
      simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcalc, show (2 : ℤ) • diff g j₁ = 2 • diff g j₁ from natCast_zsmul _ 2,
      show (2 : ℤ) • diff g j₂ = 2 • diff g j₂ from natCast_zsmul _ 2, ← heq₁, ← heq₂]
    calc 2 • diff g j₁ + 2 • diff g j₂ - (2 • diff g j₁ + diff g i) -
          (2 • diff g j₂ + diff g i) - diff g i
        = -(diff g i + diff g i + diff g i) := by abel
      _ = -(3 • diff g i) := by
          rw [show (3 : ℕ) = 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, one_nsmul]
      _ = 0 := by rw [h3i, neg_zero]
  have hdi := no_valid_relation g hg d hd_ge hd_sum hd_val i
  simp [d, hj₁i.symm, hj₂i.symm, hk₁i.symm, hk₂i.symm] at hdi

omit [DecidableEq G] in
/-- **HEADLINE THEOREM (Order-3 Difference Super-Ceiling under `NoTwoTorsionDiff`)**:
For every finite abelian group `G`, every `n ≥ 4`, and every valid `n`-tuple `g : Fin n → G`
with `NoTwoTorsionDiff` possessing a difference of order `3` (`3 • (g r - g s) = 0`, `r ≠ s`):
1. `3 * 2 ^ (n - 2) + (n - 3) ≤ Fintype.card G` (equivalently
   `2 * |G| ≥ 3 * 2^(n - 1) + 2 * (n - 3)`), and
2. `3 * 2 ^ (n - 2) + 3 ≤ Fintype.card G` (strictly breaking the `(3/2) · 2^(n-1)` ceiling!). -/
theorem order3_no_two_torsion_diff_super_ceiling {n : ℕ} (hn : 4 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin n, r ≠ s → 2 • (g r - g s) ≠ 0)
    (r s : Fin n) (hrs : r ≠ s) (h3rs : 3 • (g r - g s) = 0) :
    3 * 2 ^ (n - 2) + (n - 3) ≤ Fintype.card G ∧
    3 * 2 ^ (n - 2) + 3 ≤ Fintype.card G := by
  classical
  -- Reindex `g` via a permutation placing `s` at `0` and `r` at `1`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm3 : 3 ≤ m := by omega
  -- Build an equivalence `σ : Fin (m + 1) ≃ Fin (m + 1)` with `σ 0 = s`.
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap (0 : Fin (m + 1)) s
  let g' : Fin (m + 1) → G := g ∘ σ
  have hg' : ValidTuple g' := by
    intro k hk hsum
    have hk' : ∑ x : Fin (m + 1), k (σ.symm x) = m + 1 := by
      rw [Equiv.sum_comp σ.symm k]; exact hk
    have hsum' : ∑ x : Fin (m + 1), k (σ.symm x) • g x = ∑ x : Fin (m + 1), g x := by
      calc ∑ x : Fin (m + 1), k (σ.symm x) • g x
          = ∑ y : Fin (m + 1), k y • g (σ y) := by
              rw [← Equiv.sum_comp σ (fun x => k (σ.symm x) • g x)]
              refine Finset.sum_congr rfl fun y _ => by simp
        _ = ∑ y : Fin (m + 1), g (σ y) := hsum
        _ = ∑ x : Fin (m + 1), g x := Equiv.sum_comp σ g
    have hall := hg (fun x => k (σ.symm x)) hk' hsum'
    intro y
    simpa using hall (σ y)
  have hno2' : ∀ a b : Fin (m + 1), a ≠ b → 2 • (g' a - g' b) ≠ 0 := fun a b hab =>
    hno2 (σ a) (σ b) (σ.injective.ne hab)
  have hσ0 : σ 0 = s := Equiv.swap_apply_left 0 s
  have hσr_ne0 : σ.symm r ≠ 0 := by
    intro h0; exact hrs (by rw [← hσ0, ← h0, Equiv.apply_symm_apply])
  obtain ⟨i, hi_eq⟩ : ∃ i : Fin m, i.succ = σ.symm r :=
    ⟨(σ.symm r).pred hσr_ne0, Fin.succ_pred _ _⟩
  have h3i : 3 • diff g' i = 0 := by
    unfold diff; dsimp [g']; rw [hi_eq, Equiv.apply_symm_apply, hσ0]; exact h3rs
  have h2i : 2 • diff g' i ≠ 0 := hno2' i.succ 0 (Fin.succ_ne_zero i)
  -- Subgroup `H = ⟨diff g' i⟩` has exact cardinality `3`.
  let H : AddSubgroup G := AddSubgroup.zmultiples (diff g' i)
  have hH_mem : ∀ x : G, x ∈ H ↔ ∃ c : Fin 3, x = c.val • diff g' i := by
    intro x
    simp only [H, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, rfl⟩
      have hmod : (z % 3).toNat < 3 := by omega
      refine ⟨⟨(z % 3).toNat, hmod⟩, ?_⟩
      have hdiv : z = 3 * (z / 3) + z % 3 := (Int.mul_ediv_add_emod z 3).symm
      have hpos : 0 ≤ z % 3 := Int.emod_nonneg z (by decide)
      calc z • diff g' i
          = (3 * (z / 3) + z % 3) • diff g' i := by rw [← hdiv]
        _ = (z / 3) • ((3 : ℤ) • diff g' i) + (z % 3) • diff g' i := by
            rw [add_zsmul, mul_comm 3 (z / 3), mul_zsmul]
        _ = (z % 3) • diff g' i := by
            rw [show (3 : ℤ) • diff g' i = 3 • diff g' i from natCast_zsmul _ 3, h3i, smul_zero,
              zero_add]
        _ = ((z % 3).toNat : ℤ) • diff g' i := by rw [Int.toNat_of_nonneg hpos]
        _ = (z % 3).toNat • diff g' i := natCast_zsmul _ _
    · rintro ⟨c, rfl⟩
      exact ⟨c.val, natCast_zsmul _ _⟩
  have hH_inj : Function.Injective (fun c : Fin 3 => c.val • diff g' i) := by
    intro a b hab
    have h1i : diff g' i ≠ 0 := fun h0 => h2i (by rw [h0, smul_zero])
    fin_cases a <;> fin_cases b <;> simp only [zero_smul, one_nsmul] at hab ⊢
    · exact False.elim (h1i hab.symm)
    · exact False.elim (h2i hab.symm)
    · exact False.elim (h1i hab)
    · exact False.elim (h1i (add_left_cancel (show diff g' i + 0 = diff g' i + diff g' i by
        rw [add_zero, ← two_nsmul]; exact hab)).symm)
    · exact False.elim (h2i hab)
    · exact False.elim (h1i (add_left_cancel (show diff g' i + diff g' i = diff g' i + 0 by
        rw [add_zero, ← two_nsmul]; exact hab)))
  have hH_card : Fintype.card H = 3 := by
    let eH : Fin 3 ≃ H := Equiv.ofBijective
      (fun c => ⟨c.val • diff g' i, (hH_mem _).mpr ⟨c, rfl⟩⟩)
      ⟨fun a b h => hH_inj (congrArg Subtype.val h),
       fun ⟨x, hx⟩ => by obtain ⟨c, rfl⟩ := (hH_mem x).mp hx; exact ⟨c, rfl⟩⟩
    rw [← Fintype.card_congr eH, Fintype.card_fin]
  -- Quotient `Q = G ⧸ H` and Lagrange's theorem `|G| = 3 * |Q|`.
  let π : G →+ G ⧸ H := QuotientAddGroup.mk' H
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have hLag : Fintype.card G = 3 * Fintype.card (G ⧸ H) := by
    have h1 : Nat.card (G ⧸ H) * Nat.card H = Nat.card G := by
      simpa [AddSubgroup.index_eq_card] using H.index_mul_card
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hH_card] at h1
    omega
  -- Projected subset sums `SigmaQ = (HalfSubsets i).image (π ∘ ssum g')` has cardinality `2^(m - 1)`.
  let SigmaQ : Finset (G ⧸ H) := (HalfSubsets i).image (fun S => π (ssum g' S))
  have hSigmaQ_inj : Set.InjOn (fun S => π (ssum g' S)) (HalfSubsets i) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hi₁ : i ∉ S₁ := (Finset.mem_filter.mp hS₁).2
    have hi₂ : i ∉ S₂ := (Finset.mem_filter.mp hS₂).2
    have hmem : ssum g' S₁ - ssum g' S₂ ∈ H := by
      dsimp only at heq
      have h0 : π (ssum g' S₁ - ssum g' S₂) = 0 := by rw [map_sub, heq, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨c, hc⟩ := (hH_mem _).mp hmem
    fin_cases c
    · simp only [zero_smul] at hc
      exact ssum_injective g' hg' (sub_eq_zero.mp hc)
    · exfalso
      simp only [one_smul] at hc
      have hss : ssum g' S₁ = ssum g' (insert i S₂) := by
        have h1 : ssum g' S₁ = diff g' i + ssum g' S₂ := by rw [← hc]; abel
        simpa [ssum, Finset.sum_insert hi₂] using h1
      exact hi₁ ((ssum_injective g' hg' hss) ▸ Finset.mem_insert_self i S₂)
    · exfalso
      change ssum g' S₁ - ssum g' S₂ = 2 • diff g' i at hc
      have hss : ssum g' (insert i S₁) = ssum g' S₂ := by
        unfold ssum; rw [Finset.sum_insert hi₁]
        have h1 : ssum g' S₁ = ssum g' S₂ + 2 • diff g' i := eq_add_of_sub_eq' hc
        calc diff g' i + ssum g' S₁
            = ssum g' S₂ + (diff g' i + 2 • diff g' i) := by rw [h1]; abel
          _ = ssum g' S₂ + 3 • diff g' i := by
              rw [show (3 : ℕ) = 1 + 2 by rfl, add_nsmul, one_nsmul]
          _ = ssum g' S₂ := by rw [h3i, add_zero]
      exact hi₂ ((ssum_injective g' hg' hss) ▸ Finset.mem_insert_self i S₁)
  have hhalf_card : (HalfSubsets i).card = 2 ^ (m - 1) := by
    have h1 : HalfSubsets i = (Finset.univ.erase i).powerset := by
      ext S
      simp only [HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      constructor
      · intro hiS j hj
        exact Finset.mem_erase.mpr ⟨fun hji => hiS (hji ▸ hj), Finset.mem_univ j⟩
      · intro hsub hiS
        exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
    rw [h1, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hSigmaQ_card : SigmaQ.card = 2 ^ (m - 1) := by
    rw [Finset.card_image_of_injOn hSigmaQ_inj, hhalf_card]
  -- Let `J = {j ∈ Fin m \ {i} : π (2 • diff g' j) ∉ SigmaQ}`. Then `J.card ≥ m - 2`.
  let J : Finset (Fin m) := (Finset.univ.erase i).filter fun j => π (2 • diff g' j) ∉ SigmaQ
  let Bad : Finset (Fin m) := (Finset.univ.erase i).filter fun j => π (2 • diff g' j) ∈ SigmaQ
  have hBad_le1 : Bad.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ => ?_
    have hj₁i : j₁ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₁).1).1
    have hj₂i : j₂ ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj₂).1).1
    obtain ⟨S₁, hS₁, hEq₁⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₁).2
    obtain ⟨S₂, hS₂, hEq₂⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj₂).2
    have hm₁ : 2 • diff g' j₁ - ssum g' S₁ ∈ H :=
      (QuotientAddGroup.eq_zero_iff _).mp (by
        change π (2 • diff g' j₁ - ssum g' S₁) = 0; rw [map_sub, hEq₁, sub_self])
    have hm₂ : 2 • diff g' j₂ - ssum g' S₂ ∈ H :=
      (QuotientAddGroup.eq_zero_iff _).mp (by
        change π (2 • diff g' j₂ - ssum g' S₂) = 0; rw [map_sub, hEq₂, sub_self])
    obtain ⟨c₁, hc₁⟩ := (hH_mem _).mp hm₁
    obtain ⟨c₂, hc₂⟩ := (hH_mem _).mp hm₂
    obtain ⟨k₁, hk₁i, _, hk₁eq⟩ := order3_doubling_mem_quotient_imp g' hg' hno2' i j₁ hj₁i h3i
      S₁ (Finset.mem_filter.mp hS₁).2 c₁ (eq_add_of_sub_eq' hc₁)
    obtain ⟨k₂, hk₂i, _, hk₂eq⟩ := order3_doubling_mem_quotient_imp g' hg' hno2' i j₂ hj₂i h3i
      S₂ (Finset.mem_filter.mp hS₂).2 c₂ (eq_add_of_sub_eq' hc₂)
    exact order3_at_most_one_doubling_hit g' hg' hno2' i j₁ j₂ k₁ k₂ hj₁i hj₂i hk₁i hk₂i h3i
      hk₁eq hk₂eq
  have hJ_ge : m - 2 ≤ J.card := by
    have hpart : Bad.card + J.card = (Finset.univ.erase i).card := by
      simpa only [Bad, J, Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i)
          (fun j => π (2 • diff g' j) ∈ SigmaQ) (fun _ => (1 : ℕ))
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hpart
    omega
  -- Every fiber of `j ↦ π (2 • diff g' j)` on `J` has size `≤ 3`!
  let Miss : Finset (G ⧸ H) := J.image (fun j => π (2 • diff g' j))
  have hMiss_disj : Disjoint SigmaQ Miss := by
    rw [Finset.disjoint_right]
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hj).2
  have hJ_le_3Miss : J.card ≤ 3 * Miss.card := by
    have hfib : ∀ q ∈ Miss, (J.filter fun j => π (2 • diff g' j) = q).card ≤ 3 := by
      intro q hq
      obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hq
      have hcard_le : (J.filter fun j => π (2 • diff g' j) = π (2 • diff g' j₀)).card ≤
          (Finset.univ : Finset H).card := by
        refine Finset.card_le_card_of_injOn
          (fun j => if h : π (2 • diff g' j) = π (2 • diff g' j₀) then
            ⟨2 • diff g' j - 2 • diff g' j₀,
              (QuotientAddGroup.eq_zero_iff _).mp (by
                change π (2 • diff g' j - 2 • diff g' j₀) = 0; rw [map_sub, h, sub_self])⟩
            else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro j₁ hj₁ j₂ hj₂ heq
        have h1 : π (2 • diff g' j₁) = π (2 • diff g' j₀) := (Finset.mem_filter.mp hj₁).2
        have h2 : π (2 • diff g' j₂) = π (2 • diff g' j₀) := (Finset.mem_filter.mp hj₂).2
        simp only [h1, h2, ↓reduceDIte] at heq
        by_contra hne
        have hval : 2 • diff g' j₁ - 2 • diff g' j₀ = 2 • diff g' j₂ - 2 • diff g' j₀ :=
          congrArg Subtype.val heq
        have h2eq : 2 • (g' j₁.succ - g' j₂.succ) = 0 := by
          have hsub : g' j₁.succ - g' j₂.succ = diff g' j₁ - diff g' j₂ := by unfold diff; abel
          rw [hsub, smul_sub, sub_eq_zero]
          exact sub_left_inj.mp hval
        exact hno2' j₁.succ j₂.succ (Fin.succ_injective _ |>.ne hne) h2eq
      simpa [hH_card] using hcard_le
    calc J.card
        = ∑ q ∈ Miss, (J.filter fun j => π (2 • diff g' j) = q).card := by
            rw [Finset.card_eq_sum_card_image (fun j => π (2 • diff g' j)) J]
      _ ≤ ∑ _q ∈ Miss, 3 := Finset.sum_le_sum hfib
      _ = 3 * Miss.card := by simp [mul_comm]
  have hQ_ge : 2 ^ (m - 1) + Miss.card ≤ Fintype.card (G ⧸ H) := by
    have hle := Finset.card_le_univ (SigmaQ ∪ Miss)
    rw [Finset.card_union_of_disjoint hMiss_disj, hSigmaQ_card] at hle
    exact hle
  have hMiss_pos : 1 ≤ Miss.card := by omega
  have hsub1 : m + 1 - 2 = m - 1 := by omega
  have hsub2 : m + 1 - 3 = m - 2 := by omega
  rw [hsub1, hsub2]
  omega

end Order3SuperCeiling

section EvenModulusParityDecomposition

/-- Even-parity half-projection of `A ⊆ ZMod (2 * M)` into `ZMod M`:
`{x / 2 mod M : x ∈ A, x.val % 2 = 0}`. -/
def evenPart {M : ℕ} (A : Finset (ZMod (2 * M))) : Finset (ZMod M) :=
  (A.filter fun x => x.val % 2 = 0).image fun x => ((x.val / 2 : ℕ) : ZMod M)

/-- Odd-parity half-projection of `A ⊆ ZMod (2 * M)` into `ZMod M`:
`{(x - 1) / 2 mod M : x ∈ A, x.val % 2 = 1}`. -/
def oddPart {M : ℕ} (A : Finset (ZMod (2 * M))) : Finset (ZMod M) :=
  (A.filter fun x => x.val % 2 = 1).image fun x => ((x.val / 2 : ℕ) : ZMod M)

private lemma half_injOn_parity {M : ℕ} (hM : 0 < M) (p : ℕ) (_hp : p < 2)
    (A : Finset (ZMod (2 * M))) :
    Set.InjOn (fun x : ZMod (2 * M) => ((x.val / 2 : ℕ) : ZMod M))
      (A.filter fun x => x.val % 2 = p) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  intro x hx y hy heq
  have hxp : x.val % 2 = p := (Finset.mem_filter.mp hx).2
  have hyp : y.val % 2 = p := (Finset.mem_filter.mp hy).2
  have hlt_x : x.val / 2 < M := by have := ZMod.val_lt x; omega
  have hlt_y : y.val / 2 < M := by have := ZMod.val_lt y; omega
  have hmod : x.val / 2 ≡ y.val / 2 [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ M).mp heq
  have hdiv_eq : x.val / 2 = y.val / 2 := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y] using hmod
  have hval_eq : x.val = y.val := by omega
  rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hval_eq]

private lemma parity_part_valid {M : ℕ} (hM : 0 < M) (p : ℕ) (hp : p < 2)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A) :
    #((A.filter fun x => x.val % 2 = p).image fun x => ((x.val / 2 : ℕ) : ZMod M)) =
      #(A.filter fun x => x.val % 2 = p) ∧
    IsValidMod ((A.filter fun x => x.val % 2 = p).image fun x => ((x.val / 2 : ℕ) : ZMod M)) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  set P := A.filter fun x => x.val % 2 = p
  set B := P.image fun x => ((x.val / 2 : ℕ) : ZMod M)
  let φ : ZMod (2 * M) → ZMod M := fun x => ((x.val / 2 : ℕ) : ZMod M)
  have hφ_inj : Set.InjOn φ P := half_injOn_parity hM p hp A
  have hcard : #B = #P := Finset.card_image_of_injOn hφ_inj
  refine ⟨hcard, ?_⟩
  intro mB hmB_sum hmB_val u huB
  obtain ⟨x₀, hx₀P, rfl⟩ := Finset.mem_image.mp huB
  let mA : ZMod (2 * M) → ℕ := fun x => if x ∈ P then mB (φ x) else 1
  have hmA_sum : ∑ x ∈ A, mA x = #A := by
    have hsplit := Finset.sum_filter_add_sum_filter_not A (fun x => x.val % 2 = p) mA
    have h1 : ∑ x ∈ P, mA x = #P := by
      calc ∑ x ∈ P, mA x = ∑ x ∈ P, mB (φ x) :=
            Finset.sum_congr rfl fun x hx => by simp [mA, hx]
        _ = ∑ y ∈ B, mB y := (Finset.sum_image hφ_inj).symm
        _ = #B := hmB_sum
        _ = #P := hcard
    have h2 : ∑ x ∈ A.filter (fun x => ¬ x.val % 2 = p), mA x =
        (A.filter fun x => ¬ x.val % 2 = p).card := by
      calc ∑ x ∈ A.filter (fun x => ¬ x.val % 2 = p), mA x
          = ∑ _x ∈ A.filter (fun x => ¬ x.val % 2 = p), 1 :=
            Finset.sum_congr rfl fun x hx => by
              have hnot : x ∉ P := fun hxP => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxP).2
              simp [mA, hnot]
        _ = _ := by simp
    have hcard_split : #P + #(A.filter fun x => ¬ x.val % 2 = p) = #A := by
      simpa [P] using Finset.sum_filter_add_sum_filter_not A (fun x => x.val % 2 = p) (fun _ => (1 : ℕ))
    change ∑ x ∈ P, mA x + ∑ x ∈ A.filter (fun x => ¬ x.val % 2 = p), mA x = ∑ x ∈ A, mA x at hsplit
    omega
  have hmA_val : ∑ x ∈ A, (mA x : ZMod (2 * M)) * x = ∑ x ∈ A, x := by
    rw [← Finset.sum_filter_add_sum_filter_not A (fun x => x.val % 2 = p)
          (fun x => (mA x : ZMod (2 * M)) * x),
        ← Finset.sum_filter_add_sum_filter_not A (fun x => x.val % 2 = p) (fun x => x)]
    congr 1
    · have hP_cnt : ∑ x ∈ P, mB (φ x) = #P := by
        rw [← Finset.sum_image hφ_inj, hmB_sum, hcard]
      have hmodM : (∑ x ∈ P, mB (φ x) * (x.val / 2) : ℕ) ≡ (∑ x ∈ P, x.val / 2 : ℕ) [MOD M] := by
        apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
        have hL : ((∑ x ∈ P, mB (φ x) * (x.val / 2) : ℕ) : ZMod M) = ∑ y ∈ B, (mB y : ZMod M) * y := by
          rw [Finset.sum_image hφ_inj, Nat.cast_sum]
          refine Finset.sum_congr rfl fun x _ => by simp [φ]
        have hR : ((∑ x ∈ P, x.val / 2 : ℕ) : ZMod M) = ∑ y ∈ B, y := by
          rw [Finset.sum_image hφ_inj, Nat.cast_sum]
        rw [hL, hR, hmB_val]
      have hmod2M : 2 * (∑ x ∈ P, mB (φ x) * (x.val / 2)) ≡
          2 * (∑ x ∈ P, x.val / 2) [MOD 2 * M] := by
        rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
        exact congrArg (2 * ·) hmodM
      have hcast2M : ((2 * (∑ x ∈ P, mB (φ x) * (x.val / 2)) : ℕ) : ZMod (2 * M)) =
          ((2 * (∑ x ∈ P, x.val / 2) : ℕ) : ZMod (2 * M)) :=
        (ZMod.natCast_eq_natCast_iff _ _ (2 * M)).mpr hmod2M
      have hpx : ∀ x ∈ P, x = ((2 * (x.val / 2) + p : ℕ) : ZMod (2 * M)) := by
        intro x hx
        have hxp : x.val % 2 = p := (Finset.mem_filter.mp hx).2
        have h2 : 2 * (x.val / 2) + p = x.val := by omega
        rw [h2, ZMod.natCast_zmod_val]
      have hL_eq : ∑ x ∈ P, (mA x : ZMod (2 * M)) * x =
          ((2 * (∑ x ∈ P, mB (φ x) * (x.val / 2)) : ℕ) : ZMod (2 * M)) +
          ((#P * p : ℕ) : ZMod (2 * M)) := by
        calc ∑ x ∈ P, (mA x : ZMod (2 * M)) * x
            = ∑ x ∈ P, (mB (φ x) : ZMod (2 * M)) * ((2 * (x.val / 2) + p : ℕ) : ZMod (2 * M)) :=
              Finset.sum_congr rfl fun x hx => by simp [mA, hx, ← hpx x hx]
          _ = ∑ x ∈ P, (((2 * (mB (φ x) * (x.val / 2)) : ℕ) : ZMod (2 * M)) +
                ((mB (φ x) * p : ℕ) : ZMod (2 * M))) :=
              Finset.sum_congr rfl fun x _ => by push_cast; ring
          _ = ((∑ x ∈ P, 2 * (mB (φ x) * (x.val / 2)) : ℕ) : ZMod (2 * M)) +
              ((∑ x ∈ P, mB (φ x) * p : ℕ) : ZMod (2 * M)) := by
              rw [Finset.sum_add_distrib, Nat.cast_sum, Nat.cast_sum]
          _ = ((2 * (∑ x ∈ P, mB (φ x) * (x.val / 2)) : ℕ) : ZMod (2 * M)) +
              ((#P * p : ℕ) : ZMod (2 * M)) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul, hP_cnt]
      have hR_eq : ∑ x ∈ P, x =
          ((2 * (∑ x ∈ P, x.val / 2) : ℕ) : ZMod (2 * M)) +
          ((#P * p : ℕ) : ZMod (2 * M)) := by
        calc ∑ x ∈ P, x
            = ∑ x ∈ P, ((2 * (x.val / 2) + p : ℕ) : ZMod (2 * M)) :=
              Finset.sum_congr rfl fun x hx => hpx x hx
          _ = ((∑ x ∈ P, 2 * (x.val / 2) : ℕ) : ZMod (2 * M)) +
              ((∑ _x ∈ P, p : ℕ) : ZMod (2 * M)) := by
              simp only [Nat.cast_add, Finset.sum_add_distrib, Nat.cast_sum]
          _ = ((2 * (∑ x ∈ P, x.val / 2) : ℕ) : ZMod (2 * M)) +
              ((#P * p : ℕ) : ZMod (2 * M)) := by
              rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      rw [hL_eq, hR_eq, hcast2M]
    · refine Finset.sum_congr rfl fun x hx => ?_
      have hnot : x ∉ P := fun hxP => (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxP).2
      simp [mA, hnot]
  have h1 := hval mA hmA_sum hmA_val x₀ (Finset.mem_filter.mp hx₀P).1
  simpa [mA, hx₀P] using h1

private lemma parity_part_halfTurnFree {M : ℕ} (hM : 0 < M) (p : ℕ) (_hp : p < 2)
    {A : Finset (ZMod (2 * M))}
    (hhtf : ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y) :
    ∀ u ∈ ((A.filter fun x => x.val % 2 = p).image fun x => ((x.val / 2 : ℕ) : ZMod M)),
      ∀ v ∈ ((A.filter fun x => x.val % 2 = p).image fun x => ((x.val / 2 : ℕ) : ZMod M)),
      2 • (u - v) = 0 → u = v := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  let φ : ZMod (2 * M) → ZMod M := fun x => ((x.val / 2 : ℕ) : ZMod M)
  intro u hu v hv h2uv
  obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y, hyP, rfl⟩ := Finset.mem_image.mp hv
  have hxA : x ∈ A := (Finset.mem_filter.mp hxP).1
  have hyA : y ∈ A := (Finset.mem_filter.mp hyP).1
  have hxp : x.val % 2 = p := (Finset.mem_filter.mp hxP).2
  have hyp : y.val % 2 = p := (Finset.mem_filter.mp hyP).2
  have h2M : (2 * (x.val / 2) : ℕ) ≡ (2 * (y.val / 2) : ℕ) [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    have h0 : (2 : ZMod M) * (φ x - φ y) = 0 := by simpa [two_nsmul, two_mul] using h2uv
    have heq : (2 : ZMod M) * φ x = (2 : ZMod M) * φ y := sub_eq_zero.mp (by rw [← mul_sub]; exact h0)
    simpa [φ] using heq
  have h2_2M : 2 * (2 * (x.val / 2)) ≡ 2 * (2 * (y.val / 2)) [MOD 2 * M] := by
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
    exact congrArg (2 * ·) h2M
  have h2xy : 2 • (x - y) = 0 := by
    have hcast : ((2 * (2 * (x.val / 2)) : ℕ) : ZMod (2 * M)) =
        ((2 * (2 * (y.val / 2)) : ℕ) : ZMod (2 * M)) :=
      (ZMod.natCast_eq_natCast_iff _ _ (2 * M)).mpr h2_2M
    have hpx : x = ((2 * (x.val / 2) + p : ℕ) : ZMod (2 * M)) := by
      have h2 : 2 * (x.val / 2) + p = x.val := by omega
      rw [h2, ZMod.natCast_zmod_val]
    have hpy : y = ((2 * (y.val / 2) + p : ℕ) : ZMod (2 * M)) := by
      have h2 : 2 * (y.val / 2) + p = y.val := by omega
      rw [h2, ZMod.natCast_zmod_val]
    rw [two_nsmul, ← two_mul, mul_sub, sub_eq_zero]
    conv_lhs => rw [hpx]
    conv_rhs => rw [hpy]
    push_cast at hcast ⊢
    linear_combination hcast
  exact congrArg φ (hhtf x hxA y hyA h2xy)

private lemma isValidMod_subset {M : ℕ} {S B : Finset (ZMod M)}
    (hvS : IsValidMod S) (hBS : B ⊆ S) : IsValidMod B := by
  classical
  intro mB hmB_sum hmB_val x hxB
  let mS : ZMod M → ℕ := fun y => if y ∈ B then mB y else 1
  have hmS_sum : ∑ y ∈ S, mS y = #S := by
    have h1 : ∑ y ∈ S, mS y = (∑ y ∈ B, mS y) + ∑ y ∈ S \ B, mS y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBS]
    have hB1 : ∑ y ∈ B, mS y = #B := by
      calc ∑ y ∈ B, mS y = ∑ y ∈ B, mB y := Finset.sum_congr rfl fun y hy => by simp [mS, hy]
        _ = #B := hmB_sum
    have hD1 : ∑ y ∈ S \ B, mS y = #(S \ B) := by
      calc ∑ y ∈ S \ B, mS y = ∑ _y ∈ S \ B, 1 :=
            Finset.sum_congr rfl fun y hy => by simp [mS, (Finset.mem_sdiff.mp hy).2]
        _ = #(S \ B) := by simp
    rw [h1, hB1, hD1, Finset.card_sdiff_of_subset hBS]
    have := Finset.card_le_card hBS
    omega
  have hmS_val : ∑ y ∈ S, (mS y : ZMod M) * y = ∑ y ∈ S, y := by
    have h1 : ∑ y ∈ S, (mS y : ZMod M) * y =
        (∑ y ∈ B, (mS y : ZMod M) * y) + ∑ y ∈ S \ B, (mS y : ZMod M) * y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBS]
    have h2 : ∑ y ∈ S, y = (∑ y ∈ B, y) + ∑ y ∈ S \ B, y := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBS]
    rw [h1, h2]
    congr 1
    · calc ∑ y ∈ B, (mS y : ZMod M) * y = ∑ y ∈ B, (mB y : ZMod M) * y :=
            Finset.sum_congr rfl fun y hy => by simp [mS, hy]
        _ = ∑ y ∈ B, y := hmB_val
    · refine Finset.sum_congr rfl fun y hy => by simp [mS, (Finset.mem_sdiff.mp hy).2]
  simpa [mS, hxB] using hvS mS hmS_sum hmS_val x (hBS hxB)

/-- **General Even-Modulus Parity Decomposition (Original Problem — No Half-Turn-Free Required)**:
For ANY `M > 0` and ANY valid `A ⊆ ZMod (2 * M)` (with or without half-turn pairs),
its even and odd halves `evenPart A, oddPart A ⊆ ZMod M` satisfy
`#(evenPart A) + #(oddPart A) = #A`, and BOTH are valid in `ZMod M`. -/
theorem even_modulus_valid_parity_decomposition {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A) :
    #(evenPart A) + #(oddPart A) = #A ∧
    IsValidMod (evenPart A) ∧ IsValidMod (oddPart A) := by
  have he := parity_part_valid hM 0 (by decide) hval
  have ho := parity_part_valid hM 1 (by decide) hval
  have hpart : (A.filter fun x => x.val % 2 = 0).card + (A.filter fun x => x.val % 2 = 1).card = #A := by
    have h1 : (A.filter fun x => x.val % 2 = 0).card + (A.filter fun x => ¬ x.val % 2 = 0).card = #A := by
      simpa using Finset.sum_filter_add_sum_filter_not A (fun x => x.val % 2 = 0) (fun _ => (1 : ℕ))
    have h2 : (A.filter fun x => ¬ x.val % 2 = 0) = A.filter fun x => x.val % 2 = 1 := by
      ext x; simp only [Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by omega⟩
    rw [h2] at h1; exact h1
  exact ⟨by dsimp [evenPart, oddPart]; rw [he.1, ho.1, hpart], he.2, ho.2⟩

/-- **General Same-Parity Super-Bound (`N > 2^n`, Original Problem)**:
For ANY valid `n`-subset `A ⊆ ZMod (2 * M)` (`n ≥ 3`, with or without half-turn pairs)
whose elements all have the same parity modulo `2`, `2^n < 2 * M` unconditionally. -/
theorem even_modulus_valid_same_parity_super_bound {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (_hcard : #A = n) (hval : IsValidMod A)
    (hsame : #(evenPart A) = n ∨ #(oddPart A) = n) :
    2 ^ n < 2 * M := by
  obtain ⟨_, hvE, hvO⟩ := even_modulus_valid_parity_decomposition hM hval
  have hlt : 2 ^ (n - 1) < M := by
    have hgap : (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (16 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤ (M : ℝ) := by
      rcases hsame with hE | hO
      · exact cyclic_min_modulus_bollobas_hoeffding_gap n M hn hM (evenPart A) hE hvE
      · exact cyclic_min_modulus_bollobas_hoeffding_gap n M hn hM (oddPart A) hO hvO
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) / (16 * Real.sqrt (((n - 1 : ℕ) : ℝ))) := by
      have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      positivity
    have hltR : ((2 ^ (n - 1) : ℕ) : ℝ) < (M : ℝ) := by
      push_cast; linarith
    exact_mod_cast hltR
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ]; ring
  omega

/-- **General Unbalanced-Parity Reduction (Original Problem — No Half-Turn Pair Required)**:
For ANY valid `n`-subset `A ⊆ ZMod (2 * M)` (`n ≥ 3`) with `min(#even, #odd) ≤ 1`
(matching every optimal solution `N_min(n)` for `n = 3..8`), `ZMod M` contains a valid
`(n - 1)`-subset `B`, WITHOUT requiring a half-turn pair! -/
theorem even_modulus_valid_unbalanced_reduction {n M : ℕ} (_hn : 3 ≤ n) (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (_hcard : #A = n) (hval : IsValidMod A)
    (hunbal : n - 1 ≤ #(evenPart A) ∨ n - 1 ≤ #(oddPart A)) :
    ∃ B : Finset (ZMod M), #B = n - 1 ∧ IsValidMod B := by
  obtain ⟨_, hvE, hvO⟩ := even_modulus_valid_parity_decomposition hM hval
  rcases hunbal with hE | hO
  · obtain ⟨B, hBS, hBc⟩ := Finset.exists_subset_card_eq hE
    exact ⟨B, hBc, isValidMod_subset hvE hBS⟩
  · obtain ⟨B, hBS, hBc⟩ := Finset.exists_subset_card_eq hO
    exact ⟨B, hBc, isValidMod_subset hvO hBS⟩

/-- **General Unbalanced-Parity Doubling Induction (Original Problem)**:
If every valid `(n - 1)`-subset of `ZMod M` forces `L ≤ M`, then every valid `n`-subset
`A ⊆ ZMod (2 * M)` with `min(#even, #odd) ≤ 1` forces `2 * L ≤ 2 * M` (e.g. for `n = 8`,
`N_min(7) = 124` immediately yields `248 ≤ 2 * M` for ALL even-modulus unbalanced-parity
8-sets, including Type-A without half-turn pairs). -/
theorem even_modulus_valid_unbalanced_from_prev_bound {n M L : ℕ} (hn : 3 ≤ n) (hM : 0 < M)
    (hprev : ∀ B : Finset (ZMod M), #B = n - 1 → IsValidMod B → L ≤ M)
    {A : Finset (ZMod (2 * M))} (hcard : #A = n) (hval : IsValidMod A)
    (hunbal : n - 1 ≤ #(evenPart A) ∨ n - 1 ≤ #(oddPart A)) :
    2 * L ≤ 2 * M := by
  obtain ⟨B, hBc, hBv⟩ := even_modulus_valid_unbalanced_reduction hn hM hcard hval hunbal
  have hM_ge := hprev B hBc hBv
  omega

/-- **Even-Modulus Parity Decomposition Theorem (Type-A / Half-Turn-Free)**:
For any `M > 0` and any valid half-turn-free `A ⊆ ZMod (2 * M)`, its even and odd halves
`evenPart A, oddPart A ⊆ ZMod M` satisfy `#(evenPart A) + #(oddPart A) = #A`, and BOTH are
valid and half-turn-free in `ZMod M`. -/
theorem even_modulus_parity_decomposition {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A)
    (hhtf : ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y) :
    #(evenPart A) + #(oddPart A) = #A ∧
    IsValidMod (evenPart A) ∧ (∀ u ∈ evenPart A, ∀ v ∈ evenPart A, 2 • (u - v) = 0 → u = v) ∧
    IsValidMod (oddPart A) ∧ (∀ u ∈ oddPart A, ∀ v ∈ oddPart A, 2 • (u - v) = 0 → u = v) := by
  obtain ⟨hsum, hvE, hvO⟩ := even_modulus_valid_parity_decomposition hM hval
  exact ⟨hsum, hvE, parity_part_halfTurnFree hM 0 (by decide) hhtf,
    hvO, parity_part_halfTurnFree hM 1 (by decide) hhtf⟩

/-- **Same-Parity Super-Bound (`N > 2^n`, Type-A)**:
If all elements of a valid half-turn-free `n`-subset `A ⊆ ZMod (2 * M)` (`n ≥ 3`) have the same
parity modulo `2`, then `2^n < 2 * M` (strictly exceeding `2^n` unconditionally!). -/
theorem even_modulus_same_parity_super_bound {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hcard : #A = n) (hval : IsValidMod A)
    (_hhtf : ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y)
    (hsame : #(evenPart A) = n ∨ #(oddPart A) = n) :
    2 ^ n < 2 * M :=
  even_modulus_valid_same_parity_super_bound hn hM hcard hval hsame

/-- **Unbalanced-Parity Type-A Reduction (`min(#even, #odd) ≤ 1`)**:
If a valid half-turn-free `n`-subset `A ⊆ ZMod (2 * M)` (`n ≥ 3`) has at most `1` element of
one parity (`#(evenPart A) ≥ n - 1` or `#(oddPart A) ≥ n - 1`), then `ZMod M` contains a valid
half-turn-free `(n - 1)`-subset. -/
theorem even_modulus_unbalanced_parity_reduction {n M : ℕ} (_hn : 3 ≤ n) (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (_hcard : #A = n) (hval : IsValidMod A)
    (hhtf : ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y)
    (hunbal : n - 1 ≤ #(evenPart A) ∨ n - 1 ≤ #(oddPart A)) :
    ∃ B : Finset (ZMod M), #B = n - 1 ∧ IsValidMod B ∧
      ∀ u ∈ B, ∀ v ∈ B, 2 • (u - v) = 0 → u = v := by
  obtain ⟨_, hvE, htfE, hvO, htfO⟩ := even_modulus_parity_decomposition hM hval hhtf
  rcases hunbal with hE | hO
  · obtain ⟨B, hBS, hBc⟩ := Finset.exists_subset_card_eq hE
    exact ⟨B, hBc, isValidMod_subset hvE hBS, fun u hu v hv => htfE u (hBS hu) v (hBS hv)⟩
  · obtain ⟨B, hBS, hBc⟩ := Finset.exists_subset_card_eq hO
    exact ⟨B, hBc, isValidMod_subset hvO hBS, fun u hu v hv => htfO u (hBS hu) v (hBS hv)⟩

/-- **Conditional Even-`n` Type-A Bound for Unbalanced Parity**:
Assuming the Type-A lower bound `2^(n - 1) - 1 ≤ M` holds for size `n - 1` (e.g. odd `n - 1`),
every valid half-turn-free `n`-subset `A ⊆ ZMod (2 * M)` with `min(#even, #odd) ≤ 1` satisfies
`2^n - 2 ≤ 2 * M`. -/
theorem even_modulus_unbalanced_parity_from_prev_bound {n M : ℕ} (hn : 3 ≤ n) (hM : 0 < M)
    (hprev : ∀ B : Finset (ZMod M), #B = n - 1 → IsValidMod B →
      (∀ u ∈ B, ∀ v ∈ B, 2 • (u - v) = 0 → u = v) → 2 ^ (n - 1) - 1 ≤ M)
    {A : Finset (ZMod (2 * M))} (hcard : #A = n) (hval : IsValidMod A)
    (hhtf : ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y)
    (hunbal : n - 1 ≤ #(evenPart A) ∨ n - 1 ≤ #(oddPart A)) :
    2 ^ n - 2 ≤ 2 * M := by
  obtain ⟨B, hBc, hBv, hBhtf⟩ :=
    even_modulus_unbalanced_parity_reduction hn hM hcard hval hhtf hunbal
  have hM_ge := hprev B hBc hBv hBhtf
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc 2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (by omega)
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ]; ring
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
  omega

end EvenModulusParityDecomposition

section GlobalDoublingMonotonicity

variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-- **Global Doubling Cardinality Bound (`2 • Φ(S) = Φ(T)`)**:
For any valid tuple `g : Fin (m + 1) → G` and any nonempty `S ⊆ Fin m` with `2 • ssum g S = ssum g T`:
`T.card + 2 ≤ 2 * S.card`. -/
theorem doubling_hit_card_bound (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (S T : Finset (Fin m)) (hSne : S.Nonempty)
    (heq : 2 • ssum g S = ssum g T) :
    T.card + 2 ≤ 2 * S.card := by
  classical
  let d : Fin m → ℤ := fun x => (if x ∈ S then 2 else 0) - (if x ∈ T then 1 else 0)
  have hd_ge : ∀ x, -1 ≤ d x := fun x => by dsimp [d]; split_ifs <;> omega
  have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
    have hcalc : ∑ x : Fin m, d x • diff g x = (2 : ℤ) • ssum g S - ssum g T := by
      simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_zsmul,
        Finset.sum_ite_mem, Finset.univ_inter]
      rw [← Finset.smul_sum]; rfl
    rw [hcalc, show (2 : ℤ) • ssum g S = 2 • ssum g S from natCast_zsmul _ 2, heq, sub_self]
  by_contra hlt
  have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
    have hcalc : ∑ x : Fin m, d x = 2 * (S.card : ℤ) - (T.card : ℤ) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    omega
  obtain ⟨s₀, hs₀⟩ := hSne
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_val s₀
  dsimp [d] at hd0
  simp only [hs₀, ↓reduceIte] at hd0
  split_ifs at hd0 <;> omega

/-- **Global Doubling Edge Weight-Monotonicity**:
For any valid tuple `g : Fin (m + 1) → G` and any hypercube edge `S ⊂ S ∪ {i}` (`i ∉ S`)
whose endpoints BOTH double into `Σ(g)` (`2 • ssum g S = ssum g T₁` and
`2 • ssum g (insert i S) = ssum g T₂`), the target weight is strictly non-increasing:
`T₂.card ≤ T₁.card`. -/
theorem doubling_edge_weight_nonincreasing (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) (S T₁ T₂ : Finset (Fin m)) (hiS : i ∉ S)
    (heq₁ : 2 • ssum g S = ssum g T₁)
    (heq₂ : 2 • ssum g (insert i S) = ssum g T₂) :
    T₂.card ≤ T₁.card := by
  classical
  have hstep : 2 • diff g i + ssum g T₁ = ssum g T₂ := by
    have hss : ssum g (insert i S) = diff g i + ssum g S := by
      unfold ssum; rw [Finset.sum_insert hiS]
    rw [hss, smul_add, heq₁] at heq₂
    exact heq₂
  let d : Fin m → ℤ := fun x =>
    (if x = i then 2 else 0) + (if x ∈ T₁ then 1 else 0) - (if x ∈ T₂ then 1 else 0)
  have hd_ge : ∀ x, -1 ≤ d x := fun x => by dsimp [d]; split_ifs <;> omega
  have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
    have hcalc : ∑ x : Fin m, d x • diff g x = (2 : ℤ) • diff g i + ssum g T₁ - ssum g T₂ := by
      simp only [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ite_smul, zero_smul, one_zsmul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_mem, Finset.univ_inter]
      rfl
    rw [hcalc, show (2 : ℤ) • diff g i = 2 • diff g i from natCast_zsmul _ 2, hstep, sub_self]
  by_contra hlt
  have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
    have hcalc : ∑ x : Fin m, d x = 2 + (T₁.card : ℤ) - (T₂.card : ℤ) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    omega
  have hdi := no_valid_relation g hg d hd_ge hd_sum hd_val i
  dsimp [d] at hdi
  simp only [↓reduceIte] at hdi
  split_ifs at hdi <;> omega

end GlobalDoublingMonotonicity

section BalancedParityCrossObstructions

/-- In `ZMod (2 * M)`, no odd difference `x - y` (`x.val % 2 ≠ y.val % 2`) can have order `3`. -/
theorem even_modulus_odd_diff_no_order3 {M : ℕ} (hM : 0 < M)
    {x y : ZMod (2 * M)} (hpar : x.val % 2 ≠ y.val % 2) :
    3 • (x - y) ≠ 0 := by
  have : NeZero (2 * M) := ⟨by omega⟩
  intro h3
  have hcast : ((3 * (x.val : ℤ) - 3 * (y.val : ℤ) : ℤ) : ZMod (2 * M)) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val x, ZMod.natCast_zmod_val y]
    simpa [nsmul_eq_mul, mul_sub] using h3
  have hdvd : ((2 * M : ℕ) : ℤ) ∣ (3 * (x.val : ℤ) - 3 * (y.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * M)).mp hcast
  obtain ⟨q, hq⟩ := hdvd
  have hmod2 : (3 * (x.val : ℤ) - 3 * (y.val : ℤ)) % 2 = 0 := by
    rw [hq, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]; omega
  omega

/-- In `ZMod (4 * K)`, no odd difference `x - y` (`x.val % 2 ≠ y.val % 2`) can have order `2`
(i.e. no even-odd half-turn pair exists when `M = 2 * K` is even). -/
theorem even_modulus_even_M_odd_diff_no_order2 {K : ℕ} (hK : 0 < K)
    {x y : ZMod (2 * (2 * K))} (hpar : x.val % 2 ≠ y.val % 2) :
    2 • (x - y) ≠ 0 := by
  have : NeZero (2 * (2 * K)) := ⟨by omega⟩
  intro h2
  have hcast : ((2 * (x.val : ℤ) - 2 * (y.val : ℤ) : ℤ) : ZMod (2 * (2 * K))) = 0 := by
    push_cast
    rw [ZMod.natCast_zmod_val x, ZMod.natCast_zmod_val y]
    simpa [nsmul_eq_mul, mul_sub] using h2
  have hdvd : ((2 * (2 * K) : ℕ) : ℤ) ∣ (2 * (x.val : ℤ) - 2 * (y.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (2 * (2 * K))).mp hcast
  obtain ⟨q, hq⟩ := hdvd
  have hmod4 : (2 * (x.val : ℤ) - 2 * (y.val : ℤ)) % 4 = 0 := by
    have hq4 : 2 * (x.val : ℤ) - 2 * (y.val : ℤ) = 4 * ((K : ℤ) * q) := by
      rw [hq]; push_cast; ring
    rw [hq4]; omega
  omega

/-- Achievable multiset-deficit sum `δ = ∑_{x ∈ B} (m x - 1) * x` in `ZMod M` with `∑_{x ∈ B} m x = c`. -/
def IsAchievableDelta {M : ℕ} (B : Finset (ZMod M)) (c : ℕ) (δ : ZMod M) : Prop :=
  ∃ m : ZMod M → ℕ, (∑ x ∈ B, m x = c) ∧ (∑ x ∈ B, (m x : ZMod M) * x - ∑ x ∈ B, x = δ)

/-- **Cross-Parity Deficit-Sum Obstruction (Original Problem)**:
For any `M > 0` and any valid `A ⊆ ZMod (2 * M)` with `E = evenPart A`, `O = oddPart A`:
1. At `k = 0` (same-parity): `Δ_E(#E) ∩ (-Δ_O(#O)) = {0}` in `ZMod M`.
2. At every `k ≠ 0` (cross-parity, `0 ≤ #E - 2k`, `0 ≤ #O + 2k`):
   `(Δ_E(#E - 2k) + k) ∩ (-Δ_O(#O + 2k)) = ∅` in `ZMod M`. -/
theorem even_modulus_cross_parity_disjoint {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A) :
    (∀ δ : ZMod M, IsAchievableDelta (evenPart A) #(evenPart A) δ →
      IsAchievableDelta (oddPart A) #(oddPart A) (-δ) → δ = 0) ∧
    (∀ (k : ℤ), k ≠ 0 → 0 ≤ (#(evenPart A) : ℤ) - 2 * k → 0 ≤ (#(oddPart A) : ℤ) + 2 * k →
      ∀ δ : ZMod M,
        ¬ (IsAchievableDelta (evenPart A) (#(evenPart A) - 2 * k).toNat δ ∧
           IsAchievableDelta (oddPart A) (#(oddPart A) + 2 * k).toNat (-δ - (k : ZMod M)))) := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  set P₀ := A.filter fun x => x.val % 2 = 0
  set P₁ := A.filter fun x => x.val % 2 = 1
  let φ : ZMod (2 * M) → ZMod M := fun x => ((x.val / 2 : ℕ) : ZMod M)
  have hφ₀ : Set.InjOn φ P₀ := half_injOn_parity hM 0 (by decide) A
  have hφ₁ : Set.InjOn φ P₁ := half_injOn_parity hM 1 (by decide) A
  have hcE : #(evenPart A) = #P₀ := Finset.card_image_of_injOn hφ₀
  have hcO : #(oddPart A) = #P₁ := Finset.card_image_of_injOn hφ₁
  have hdisjP : Disjoint P₀ P₁ := by
    rw [Finset.disjoint_left]
    intro x hx₀ hx₁
    have h0 := (Finset.mem_filter.mp hx₀).2
    have h1 := (Finset.mem_filter.mp hx₁).2
    omega
  have hunionP : P₀ ∪ P₁ = A := by
    ext x
    simp only [P₀, P₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases h0 : x.val % 2 = 0 <;> [left; right] <;> exact ⟨hx, by omega⟩
  have hlift : ∀ (k : ℤ) (hkE : 0 ≤ (#P₀ : ℤ) - 2 * k) (hkO : 0 ≤ (#P₁ : ℤ) + 2 * k)
      (mE mO : ZMod M → ℕ),
      ∑ e ∈ evenPart A, mE e = ((#P₀ : ℤ) - 2 * k).toNat →
      ∑ o ∈ oddPart A, mO o = ((#P₁ : ℤ) + 2 * k).toNat →
      (∑ e ∈ evenPart A, (mE e : ZMod M) * e - ∑ e ∈ evenPart A, e) +
      (∑ o ∈ oddPart A, (mO o : ZMod M) * o - ∑ o ∈ oddPart A, o) + (k : ZMod M) = 0 →
      ∀ x ∈ A, (if x ∈ P₀ then mE (φ x) else mO (φ x)) = 1 := by
    intro k hkE hkO mE mO hmE_s hmO_s hsumM
    let mA : ZMod (2 * M) → ℕ := fun x => if x ∈ P₀ then mE (φ x) else mO (φ x)
    have hmA_P0 : ∑ x ∈ P₀, mA x = ((#P₀ : ℤ) - 2 * k).toNat := by
      calc ∑ x ∈ P₀, mA x = ∑ x ∈ P₀, mE (φ x) := Finset.sum_congr rfl fun x hx => by simp [mA, hx]
        _ = ∑ e ∈ evenPart A, mE e := (Finset.sum_image hφ₀).symm
        _ = ((#P₀ : ℤ) - 2 * k).toNat := hmE_s
    have hmA_P1 : ∑ x ∈ P₁, mA x = ((#P₁ : ℤ) + 2 * k).toNat := by
      calc ∑ x ∈ P₁, mA x = ∑ x ∈ P₁, mO (φ x) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hnot : x ∉ P₀ := Finset.disjoint_right.mp hdisjP hx
            simp [mA, hnot]
        _ = ∑ o ∈ oddPart A, mO o := (Finset.sum_image hφ₁).symm
        _ = ((#P₁ : ℤ) + 2 * k).toNat := hmO_s
    have hmA_sum : ∑ x ∈ A, mA x = #A := by
      rw [← hunionP, Finset.sum_union hdisjP, Finset.card_union_of_disjoint hdisjP, hmA_P0, hmA_P1]
      omega
    have hmA_val : ∑ x ∈ A, (mA x : ZMod (2 * M)) * x = ∑ x ∈ A, x := by
      have hsub0 : ∑ x ∈ A, (mA x : ZMod (2 * M)) * x - ∑ x ∈ A, x = 0 := by
        have hlift_int : (∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) - ∑ e ∈ evenPart A, (e.val : ℤ)) +
            (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + k ≡ 0 [ZMOD M] := by
          apply (ZMod.intCast_eq_intCast_iff _ _ M).mp
          push_cast
          simpa using hsumM
        have hlift_2M : 2 * ((∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) - ∑ e ∈ evenPart A, (e.val : ℤ)) +
            (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + k) ≡ 0 [ZMOD 2 * M] := by
          obtain ⟨q, hq⟩ := Int.ModEq.symm hlift_int |>.dvd
          have hq' : (∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) - ∑ e ∈ evenPart A, (e.val : ℤ)) +
              (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + k = (M : ℤ) * q := by
            linarith
          have hdvd : ((2 * M : ℕ) : ℤ) ∣ 2 * ((∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) -
              ∑ e ∈ evenPart A, (e.val : ℤ)) +
              (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + k) - 0 := by
            rw [sub_zero, hq']; exact ⟨q, by push_cast; ring⟩
          exact Int.modEq_zero_iff_dvd.mpr (by simpa [sub_zero] using hdvd)
        have hcast_2M : ((2 * ((∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) - ∑ e ∈ evenPart A, (e.val : ℤ)) +
            (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + k) : ℤ) : ZMod (2 * M)) = 0 := by
          simpa using (ZMod.intCast_eq_intCast_iff _ _ (2 * M)).mpr hlift_2M
        have hx0 : ∀ x ∈ P₀, (x : ZMod (2 * M)) = ((2 * ((φ x).val : ℤ) : ℤ) : ZMod (2 * M)) := by
          intro x hx
          have hxp : x.val % 2 = 0 := (Finset.mem_filter.mp hx).2
          have hlt : x.val / 2 < M := by have := ZMod.val_lt x; omega
          have hφv : (φ x).val = x.val / 2 := by
            simpa [φ] using ZMod.val_natCast_of_lt hlt
          rw [hφv]
          have h2 : (2 * ((x.val / 2 : ℕ) : ℤ) : ℤ) = (x.val : ℤ) := by omega
          rw [h2]; simp
        have hx1 : ∀ x ∈ P₁, (x : ZMod (2 * M)) = ((2 * ((φ x).val : ℤ) + 1 : ℤ) : ZMod (2 * M)) := by
          intro x hx
          have hxp : x.val % 2 = 1 := (Finset.mem_filter.mp hx).2
          have hlt : x.val / 2 < M := by have := ZMod.val_lt x; omega
          have hφv : (φ x).val = x.val / 2 := by
            simpa [φ] using ZMod.val_natCast_of_lt hlt
          rw [hφv]
          have h2 : (2 * ((x.val / 2 : ℕ) : ℤ) + 1 : ℤ) = (x.val : ℤ) := by omega
          rw [h2]; simp
        have hP0_diff : ∑ x ∈ P₀, (mA x : ZMod (2 * M)) * x - ∑ x ∈ P₀, x =
            ((2 * (∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) - ∑ e ∈ evenPart A, (e.val : ℤ)) : ℤ) : ZMod (2 * M)) := by
          have h1 : ∑ x ∈ P₀, (mA x : ZMod (2 * M)) * x =
              ((2 * (∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ)) : ℤ) : ZMod (2 * M)) := by
            calc ∑ x ∈ P₀, (mA x : ZMod (2 * M)) * x
                = ∑ x ∈ P₀, (mE (φ x) : ZMod (2 * M)) * ((2 * ((φ x).val : ℤ) : ℤ) : ZMod (2 * M)) :=
                  Finset.sum_congr rfl fun x hx => by simp only [mA, hx, ↓reduceIte]; rw [← hx0 x hx]
              _ = ∑ x ∈ P₀, ((2 * ((mE (φ x) : ℤ) * ((φ x).val : ℤ)) : ℤ) : ZMod (2 * M)) :=
                  Finset.sum_congr rfl fun x _ => by push_cast; ring
              _ = ((2 * (∑ x ∈ P₀, (mE (φ x) : ℤ) * ((φ x).val : ℤ)) : ℤ) : ZMod (2 * M)) := by
                  push_cast; rw [← Finset.mul_sum]
              _ = ((2 * (∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ)) : ℤ) : ZMod (2 * M)) := by
                  have hsum_img : ∑ x ∈ P₀, (mE (φ x) : ℤ) * ((φ x).val : ℤ) = ∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) := by
                    simpa [evenPart, P₀, φ] using (Finset.sum_image (f := fun e : ZMod M => (mE e : ℤ) * (e.val : ℤ)) hφ₀).symm
                  rw [hsum_img]
          have h2 : ∑ x ∈ P₀, x = ((2 * (∑ e ∈ evenPart A, (e.val : ℤ)) : ℤ) : ZMod (2 * M)) := by
            calc ∑ x ∈ P₀, x
                = ∑ x ∈ P₀, ((2 * ((φ x).val : ℤ) : ℤ) : ZMod (2 * M)) :=
                  Finset.sum_congr rfl fun x hx => hx0 x hx
              _ = ((2 * (∑ x ∈ P₀, ((φ x).val : ℤ)) : ℤ) : ZMod (2 * M)) := by
                  push_cast; rw [← Finset.mul_sum]
              _ = ((2 * (∑ e ∈ evenPart A, (e.val : ℤ)) : ℤ) : ZMod (2 * M)) := by
                  have hsum_img : ∑ x ∈ P₀, ((φ x).val : ℤ) = ∑ e ∈ evenPart A, (e.val : ℤ) := by
                    simpa [evenPart, P₀, φ] using (Finset.sum_image (f := fun e : ZMod M => (e.val : ℤ)) hφ₀).symm
                  rw [hsum_img]
          rw [h1, h2]
          push_cast; ring
        have hP1_diff : ∑ x ∈ P₁, (mA x : ZMod (2 * M)) * x - ∑ x ∈ P₁, x =
            ((2 * (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + 2 * k : ℤ) : ZMod (2 * M)) := by
          have hk_diff : ((∑ x ∈ P₁, (mA x : ℤ)) - (#P₁ : ℤ)) = 2 * k := by
            have h1 : (∑ x ∈ P₁, (mA x : ℤ)) = ((#P₁ : ℤ) + 2 * k) := by
              have hnat : ∑ x ∈ P₁, mA x = ((#P₁ : ℤ) + 2 * k).toNat := hmA_P1
              have hcast : ((∑ x ∈ P₁, mA x : ℕ) : ℤ) = ((((#P₁ : ℤ) + 2 * k).toNat : ℕ) : ℤ) :=
                congrArg (Int.ofNat) hnat
              simpa [Int.toNat_of_nonneg hkO] using hcast
            omega
          have h1 : ∑ x ∈ P₁, (mA x : ZMod (2 * M)) * x =
              ((2 * (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ)) + (∑ x ∈ P₁, (mA x : ℤ)) : ℤ) : ZMod (2 * M)) := by
            calc ∑ x ∈ P₁, (mA x : ZMod (2 * M)) * x
                = ∑ x ∈ P₁, (mO (φ x) : ZMod (2 * M)) * ((2 * ((φ x).val : ℤ) + 1 : ℤ) : ZMod (2 * M)) :=
                  Finset.sum_congr rfl fun x hx => by
                    have hnot : x ∉ P₀ := Finset.disjoint_right.mp hdisjP hx
                    simp only [mA, hnot, ↓reduceIte]; rw [← hx1 x hx]
              _ = ∑ x ∈ P₁, (((2 * ((mO (φ x) : ℤ) * ((φ x).val : ℤ)) : ℤ) : ZMod (2 * M)) +
                    ((mA x : ℤ) : ZMod (2 * M))) := by
                  refine Finset.sum_congr rfl fun x hx => ?_
                  have hnot : x ∉ P₀ := Finset.disjoint_right.mp hdisjP hx
                  simp only [mA, hnot, ↓reduceIte]
                  push_cast; ring
              _ = ((2 * (∑ x ∈ P₁, (mO (φ x) : ℤ) * ((φ x).val : ℤ)) + ∑ x ∈ P₁, (mA x : ℤ) : ℤ) : ZMod (2 * M)) := by
                  push_cast; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = ((2 * (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ)) + (∑ x ∈ P₁, (mA x : ℤ)) : ℤ) : ZMod (2 * M)) := by
                  have hsum_img : ∑ x ∈ P₁, (mO (φ x) : ℤ) * ((φ x).val : ℤ) = ∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) := by
                    simpa [oddPart, P₁, φ] using (Finset.sum_image (f := fun o : ZMod M => (mO o : ℤ) * (o.val : ℤ)) hφ₁).symm
                  rw [hsum_img]
          have h2 : ∑ x ∈ P₁, x =
              ((2 * (∑ o ∈ oddPart A, (o.val : ℤ)) + (#P₁ : ℤ) : ℤ) : ZMod (2 * M)) := by
            calc ∑ x ∈ P₁, x
                = ∑ x ∈ P₁, ((2 * ((φ x).val : ℤ) + 1 : ℤ) : ZMod (2 * M)) :=
                  Finset.sum_congr rfl fun x hx => hx1 x hx
              _ = ((2 * (∑ x ∈ P₁, ((φ x).val : ℤ)) + (#P₁ : ℤ) : ℤ) : ZMod (2 * M)) := by
                  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
                    Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
                    ← Finset.mul_sum, Int.cast_sum]
                  push_cast; rfl
              _ = ((2 * (∑ o ∈ oddPart A, (o.val : ℤ)) + (#P₁ : ℤ) : ℤ) : ZMod (2 * M)) := by
                  have hsum_img : ∑ x ∈ P₁, ((φ x).val : ℤ) = ∑ o ∈ oddPart A, (o.val : ℤ) := by
                    simpa [oddPart, P₁, φ] using (Finset.sum_image (f := fun o : ZMod M => (o.val : ℤ)) hφ₁).symm
                  rw [hsum_img]
          rw [h1, h2]
          push_cast
          have hcast_k : ((∑ x ∈ P₁, (mA x : ℤ) : ℤ) : ZMod (2 * M)) - ((#P₁ : ℤ) : ZMod (2 * M)) =
              ((2 * k : ℤ) : ZMod (2 * M)) := by
            rw [← Int.cast_sub, hk_diff]
          push_cast at hcast_k
          linear_combination hcast_k
        rw [← hunionP, Finset.sum_union hdisjP, Finset.sum_union hdisjP]
        calc (∑ x ∈ P₀, (mA x : ZMod (2 * M)) * x + ∑ x ∈ P₁, (mA x : ZMod (2 * M)) * x) -
              (∑ x ∈ P₀, x + ∑ x ∈ P₁, x)
            = (∑ x ∈ P₀, (mA x : ZMod (2 * M)) * x - ∑ x ∈ P₀, x) +
              (∑ x ∈ P₁, (mA x : ZMod (2 * M)) * x - ∑ x ∈ P₁, x) := by ring
          _ = ((2 * ((∑ e ∈ evenPart A, (mE e : ℤ) * (e.val : ℤ) - ∑ e ∈ evenPart A, (e.val : ℤ)) +
                (∑ o ∈ oddPart A, (mO o : ℤ) * (o.val : ℤ) - ∑ o ∈ oddPart A, (o.val : ℤ)) + k) : ℤ) : ZMod (2 * M)) := by
                rw [hP0_diff, hP1_diff]; push_cast; ring
          _ = 0 := hcast_2M
      exact sub_eq_zero.mp hsub0
    exact hval mA hmA_sum hmA_val
  constructor
  · intro δ ⟨mE, hmE_s, hmE_v⟩ ⟨mO, hmO_s, hmO_v⟩
    have hall := hlift 0 (by omega) (by omega) mE mO (by simpa [hcE] using hmE_s)
      (by simpa [hcO] using hmO_s) (by rw [hmE_v, hmO_v]; simp)
    rw [← hmE_v]
    calc ∑ e ∈ evenPart A, (mE e : ZMod M) * e - ∑ e ∈ evenPart A, e
        = ∑ e ∈ evenPart A, (1 : ZMod M) * e - ∑ e ∈ evenPart A, e := by
          congr 1; refine Finset.sum_congr rfl fun e he => ?_
          obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp he
          have h1 := hall x (Finset.mem_filter.mp hxP).1
          have h1' : mE ((x.val / 2 : ℕ) : ZMod M) = 1 := by
            dsimp only [P₀] at h1
            simpa [φ, hxP] using h1
          simp [h1']
      _ = 0 := by simp
  · intro k hk hEge hOge δ ⟨⟨mE, hmE_s, hmE_v⟩, ⟨mO, hmO_s, hmO_v⟩⟩
    have hall := hlift k (by omega) (by omega) mE mO (by simpa [hcE] using hmE_s)
      (by simpa [hcO] using hmO_s) (by rw [hmE_v, hmO_v]; ring)
    have hmO_all1 : ∑ o ∈ oddPart A, mO o = #P₁ := by
      calc ∑ o ∈ oddPart A, mO o = ∑ o ∈ oddPart A, 1 := by
            refine Finset.sum_congr rfl fun o ho => ?_
            obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp ho
            have h1 := hall x (Finset.mem_filter.mp hxP).1
            have hnot : x ∉ P₀ := Finset.disjoint_right.mp hdisjP hxP
            simp [hnot] at h1
            exact h1
        _ = #(oddPart A) := by simp
        _ = #P₁ := hcO
    have hmO_s' : ∑ o ∈ oddPart A, mO o = ((#P₁ : ℤ) + 2 * k).toNat := by simpa [hcO] using hmO_s
    omega

/-- **Cross-Parity `2k`-Subset Exclusion (Original Problem)**:
For any `M > 0`, any valid `A ⊆ ZMod (2 * M)`, any `k ≥ 1`, and any `S ⊆ evenPart A`,
`T ⊆ oddPart A` with `#S = 2 * k` and `#T = 2 * k`:
`∑ e ∈ S, e ≠ ∑ o ∈ T, o + (k : ZMod M)` in `ZMod M`. -/
theorem even_modulus_cross_parity_k_subset_disjoint {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A)
    {k : ℕ} (hk : 1 ≤ k)
    {S T : Finset (ZMod M)} (hSE : S ⊆ evenPart A) (hTO : T ⊆ oddPart A)
    (hSc : #S = 2 * k) (hTc : #T = 2 * k) :
    ∑ e ∈ S, e ≠ ∑ o ∈ T, o + (k : ZMod M) := by
  classical
  intro heq
  let mE : ZMod M → ℕ := fun e => if e ∈ S then 0 else 1
  let mO : ZMod M → ℕ := fun o => if o ∈ T then 2 else 1
  have hmE_s : ∑ e ∈ evenPart A, mE e = (#(evenPart A) - 2 * k) := by
    have h1 : ∑ e ∈ evenPart A, mE e =
        (∑ e ∈ S, mE e) + ∑ e ∈ evenPart A \ S, mE e := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hSE]
    have hS0 : ∑ e ∈ S, mE e = 0 := Finset.sum_eq_zero fun e he => by simp [mE, he]
    have hD1 : ∑ e ∈ evenPart A \ S, mE e = #(evenPart A \ S) := by
      calc ∑ e ∈ evenPart A \ S, mE e = ∑ _e ∈ evenPart A \ S, 1 :=
            Finset.sum_congr rfl fun e he => by simp [mE, (Finset.mem_sdiff.mp he).2]
        _ = #(evenPart A \ S) := by simp
    rw [h1, hS0, zero_add, hD1, Finset.card_sdiff_of_subset hSE, hSc]
  have hmO_s : ∑ o ∈ oddPart A, mO o = #(oddPart A) + 2 * k := by
    have h1 : ∑ o ∈ oddPart A, mO o =
        (∑ o ∈ T, mO o) + ∑ o ∈ oddPart A \ T, mO o := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTO]
    have hT2 : ∑ o ∈ T, mO o = 2 * #T := by
      calc ∑ o ∈ T, mO o = ∑ _o ∈ T, 2 := Finset.sum_congr rfl fun o ho => by simp [mO, ho]
        _ = 2 * #T := by simp [mul_comm]
    have hD1 : ∑ o ∈ oddPart A \ T, mO o = #(oddPart A \ T) := by
      calc ∑ o ∈ oddPart A \ T, mO o = ∑ _o ∈ oddPart A \ T, 1 :=
            Finset.sum_congr rfl fun o ho => by simp [mO, (Finset.mem_sdiff.mp ho).2]
        _ = #(oddPart A \ T) := by simp
    rw [h1, hT2, hD1, Finset.card_sdiff_of_subset hTO, hTc]
    have := Finset.card_le_card hTO
    omega
  have hmE_v : ∑ e ∈ evenPart A, (mE e : ZMod M) * e - ∑ e ∈ evenPart A, e = -(∑ e ∈ S, e) := by
    have h1 : ∑ e ∈ evenPart A, (mE e : ZMod M) * e = ∑ e ∈ evenPart A \ S, e := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hSE, Finset.sum_union Finset.disjoint_sdiff]
      have hS0 : ∑ e ∈ S, (mE e : ZMod M) * e = 0 :=
        Finset.sum_eq_zero fun e he => by simp [mE, he]
      have hD : ∑ e ∈ evenPart A \ S, (mE e : ZMod M) * e = ∑ e ∈ evenPart A \ S, e :=
        Finset.sum_congr rfl fun e he => by simp [mE, (Finset.mem_sdiff.mp he).2]
      rw [hS0, zero_add, hD]
    have h2 : ∑ e ∈ evenPart A, e = ∑ e ∈ S, e + ∑ e ∈ evenPart A \ S, e := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hSE, Finset.sum_union Finset.disjoint_sdiff]
    rw [h1, h2]; ring
  have hmO_v : ∑ o ∈ oddPart A, (mO o : ZMod M) * o - ∑ o ∈ oddPart A, o = ∑ o ∈ T, o := by
    have h1 : ∑ o ∈ oddPart A, (mO o : ZMod M) * o = 2 * ∑ o ∈ T, o + ∑ o ∈ oddPart A \ T, o := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hTO, Finset.sum_union Finset.disjoint_sdiff]
      have hT2 : ∑ o ∈ T, (mO o : ZMod M) * o = 2 * ∑ o ∈ T, o := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o ho => by simp [mO, ho]
      have hD : ∑ o ∈ oddPart A \ T, (mO o : ZMod M) * o = ∑ o ∈ oddPart A \ T, o := by
        refine Finset.sum_congr rfl fun o ho => by simp [mO, (Finset.mem_sdiff.mp ho).2]
      rw [hT2, hD]
    have h2 : ∑ o ∈ oddPart A, o = ∑ o ∈ T, o + ∑ o ∈ oddPart A \ T, o := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hTO, Finset.sum_union Finset.disjoint_sdiff]
    rw [h1, h2]; ring
  have hEge : 0 ≤ (#(evenPart A) : ℤ) - 2 * (k : ℤ) := by
    have := Finset.card_le_card hSE; omega
  have hOge : 0 ≤ (#(oddPart A) : ℤ) + 2 * (k : ℤ) := by omega
  have hdisj := (even_modulus_cross_parity_disjoint hM hval).2 (k : ℤ) (by omega) hEge hOge
    (-(∑ e ∈ S, e))
  refine hdisj ⟨⟨mE, ?_, hmE_v⟩, ⟨mO, ?_, ?_⟩⟩
  · convert hmE_s using 2; omega
  · convert hmO_s using 2; omega
  · rw [hmO_v, heq]; push_cast; ring

/-- **Balanced-Layer Cross-Parity Injection (Original Problem)**:
For any `M > 0`, any valid `A ⊆ ZMod (2 * M)`, any `c : ℤ`, and any `p ∈ {0, 1}`,
all pairs `(S, T)` with `S ⊆ evenPart A`, `T ⊆ oddPart A`, `#S - #T = c`, and `#S % 2 = p`
produce **distinct** elements `(∑ e ∈ S, e) - (∑ o ∈ T, o) - (((#S : ℤ) - p) / 2 : ℤ)` in `ZMod M`. -/
theorem even_modulus_balanced_layer_inj {M : ℕ} (hM : 0 < M)
    {A : Finset (ZMod (2 * M))} (hval : IsValidMod A)
    (c : ℤ) (p : ℕ) (_hp : p < 2)
    {S₁ S₂ T₁ T₂ : Finset (ZMod M)}
    (hS₁E : S₁ ⊆ evenPart A) (hS₂E : S₂ ⊆ evenPart A)
    (hT₁O : T₁ ⊆ oddPart A) (hT₂O : T₂ ⊆ oddPart A)
    (hc₁ : (#S₁ : ℤ) - (#T₁ : ℤ) = c) (hc₂ : (#S₂ : ℤ) - (#T₂ : ℤ) = c)
    (hp₁ : #S₁ % 2 = p) (hp₂ : #S₂ % 2 = p)
    (heq : ∑ e ∈ S₁, e - ∑ o ∈ T₁, o - ((((#S₁ : ℤ) - (p : ℤ)) / 2 : ℤ) : ZMod M) =
           ∑ e ∈ S₂, e - ∑ o ∈ T₂, o - ((((#S₂ : ℤ) - (p : ℤ)) / 2 : ℤ) : ZMod M)) :
    S₁ = S₂ ∧ T₁ = T₂ := by
  classical
  have : NeZero (2 * M) := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  let k : ℤ := ((#S₁ : ℤ) - (#S₂ : ℤ)) / 2
  have hk2 : 2 * k = (#S₁ : ℤ) - (#S₂ : ℤ) := by omega
  have hkT : 2 * k = (#T₁ : ℤ) - (#T₂ : ℤ) := by omega
  let mE : ZMod M → ℕ := fun e => 1 + (if e ∈ S₁ then 1 else 0) - (if e ∈ S₂ then 1 else 0)
  let mO : ZMod M → ℕ := fun o => 1 + (if o ∈ T₂ then 1 else 0) - (if o ∈ T₁ then 1 else 0)
  have hmE_s : (∑ e ∈ evenPart A, (mE e : ℤ)) = (#(evenPart A) : ℤ) + 2 * k := by
    have h1 : ∀ e ∈ evenPart A, (mE e : ℤ) = 1 + (if e ∈ S₁ then 1 else 0) - (if e ∈ S₂ then 1 else 0) := by
      intro e _; dsimp [mE]; split_ifs <;> omega
    calc (∑ e ∈ evenPart A, (mE e : ℤ))
        = ∑ e ∈ evenPart A, (1 + (if e ∈ S₁ then 1 else 0) - (if e ∈ S₂ then 1 else 0)) :=
          Finset.sum_congr rfl h1
      _ = #(evenPart A) + #(evenPart A ∩ S₁) - #(evenPart A ∩ S₂) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter]
      _ = (#(evenPart A) : ℤ) + 2 * k := by
          rw [Finset.inter_eq_right.mpr hS₁E, Finset.inter_eq_right.mpr hS₂E]; omega
  have hmO_s : (∑ o ∈ oddPart A, (mO o : ℤ)) = (#(oddPart A) : ℤ) - 2 * k := by
    have h1 : ∀ o ∈ oddPart A, (mO o : ℤ) = 1 + (if o ∈ T₂ then 1 else 0) - (if o ∈ T₁ then 1 else 0) := by
      intro o _; dsimp [mO]; split_ifs <;> omega
    calc (∑ o ∈ oddPart A, (mO o : ℤ))
        = ∑ o ∈ oddPart A, (1 + (if o ∈ T₂ then 1 else 0) - (if o ∈ T₁ then 1 else 0)) :=
          Finset.sum_congr rfl h1
      _ = #(oddPart A) + #(oddPart A ∩ T₂) - #(oddPart A ∩ T₁) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter]
      _ = (#(oddPart A) : ℤ) - 2 * k := by
          rw [Finset.inter_eq_right.mpr hT₁O, Finset.inter_eq_right.mpr hT₂O]; omega
  have hmE_v : ∑ e ∈ evenPart A, (mE e : ZMod M) * e - ∑ e ∈ evenPart A, e =
      ∑ e ∈ S₁, e - ∑ e ∈ S₂, e := by
    have h1 : ∀ e ∈ evenPart A, (mE e : ZMod M) * e =
        e + (if e ∈ S₁ then e else 0) - (if e ∈ S₂ then e else 0) := by
      intro e _; dsimp [mE]; split_ifs <;> simp [two_mul]
    calc ∑ e ∈ evenPart A, (mE e : ZMod M) * e - ∑ e ∈ evenPart A, e
        = ∑ e ∈ evenPart A, (e + (if e ∈ S₁ then e else 0) - (if e ∈ S₂ then e else 0)) -
          ∑ e ∈ evenPart A, e := by rw [Finset.sum_congr rfl h1]
      _ = ∑ e ∈ evenPart A ∩ S₁, e - ∑ e ∈ evenPart A ∩ S₂, e := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem]
          ring
      _ = ∑ e ∈ S₁, e - ∑ e ∈ S₂, e := by
          rw [Finset.inter_eq_right.mpr hS₁E, Finset.inter_eq_right.mpr hS₂E]
  have hmO_v : ∑ o ∈ oddPart A, (mO o : ZMod M) * o - ∑ o ∈ oddPart A, o =
      ∑ o ∈ T₂, o - ∑ o ∈ T₁, o := by
    have h1 : ∀ o ∈ oddPart A, (mO o : ZMod M) * o =
        o + (if o ∈ T₂ then o else 0) - (if o ∈ T₁ then o else 0) := by
      intro o _; dsimp [mO]; split_ifs <;> simp [two_mul]
    calc ∑ o ∈ oddPart A, (mO o : ZMod M) * o - ∑ o ∈ oddPart A, o
        = ∑ o ∈ oddPart A, (o + (if o ∈ T₂ then o else 0) - (if o ∈ T₁ then o else 0)) -
          ∑ o ∈ oddPart A, o := by rw [Finset.sum_congr rfl h1]
      _ = ∑ o ∈ oddPart A ∩ T₂, o - ∑ o ∈ oddPart A ∩ T₁, o := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_mem]
          ring
      _ = ∑ o ∈ T₂, o - ∑ o ∈ T₁, o := by
          rw [Finset.inter_eq_right.mpr hT₁O, Finset.inter_eq_right.mpr hT₂O]
  have hk_cast : (k : ZMod M) =
      ((((#S₁ : ℤ) - (p : ℤ)) / 2 : ℤ) : ZMod M) - ((((#S₂ : ℤ) - (p : ℤ)) / 2 : ℤ) : ZMod M) := by
    have hk_int : k = ((#S₁ : ℤ) - (p : ℤ)) / 2 - ((#S₂ : ℤ) - (p : ℤ)) / 2 := by omega
    rw [hk_int, Int.cast_sub]
  have hsum_zero : (∑ e ∈ evenPart A, (mE e : ZMod M) * e - ∑ e ∈ evenPart A, e) +
      (∑ o ∈ oddPart A, (mO o : ZMod M) * o - ∑ o ∈ oddPart A, o) + ((-k : ℤ) : ZMod M) = 0 := by
    rw [hmE_v, hmO_v, Int.cast_neg, hk_cast]
    linear_combination heq
  have hEge : 0 ≤ (#(evenPart A) : ℤ) - 2 * (-k) := by
    have := Finset.card_le_card hS₂E; omega
  have hOge : 0 ≤ (#(oddPart A) : ℤ) + 2 * (-k) := by
    have := Finset.card_le_card hT₁O; omega
  have hmE_nat : ∑ e ∈ evenPart A, mE e = (#(evenPart A) - 2 * (-k)).toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg hEge]
    push_cast
    omega
  have hmO_nat : ∑ o ∈ oddPart A, mO o = (#(oddPart A) + 2 * (-k)).toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Int.toNat_of_nonneg hOge]
    push_cast
    omega
  rw [hmE_v] at hsum_zero
  by_cases hk0 : k = 0
  · have hmE_0 : ∑ e ∈ evenPart A, mE e = #(evenPart A) := by
      simpa [hk0] using hmE_nat
    have hmO_0 : ∑ o ∈ oddPart A, mO o = #(oddPart A) := by
      simpa [hk0] using hmO_nat
    have hsum_zero0 : (∑ e ∈ S₁, e - ∑ e ∈ S₂, e) +
        (∑ o ∈ oddPart A, (mO o : ZMod M) * o - ∑ o ∈ oddPart A, o) = 0 := by
      simpa [hk0] using hsum_zero
    have hd := (even_modulus_cross_parity_disjoint hM hval).1
      (∑ e ∈ S₁, e - ∑ e ∈ S₂, e)
      ⟨mE, hmE_0, hmE_v⟩
      ⟨mO, hmO_0, by linear_combination hsum_zero0⟩
    have hvE := (even_modulus_valid_parity_decomposition hM hval).2.1
    have hvO := (even_modulus_valid_parity_decomposition hM hval).2.2
    have hmE_all1 := hvE mE hmE_0 (sub_eq_zero.mp (hmE_v.trans hd))
    have hmO_all1 := hvO mO hmO_0 (sub_eq_zero.mp (by linear_combination hsum_zero0 - hd))
    constructor
    · ext e; by_cases heE : e ∈ evenPart A
      · have h1 := hmE_all1 e heE; dsimp [mE] at h1; constructor <;> intro h <;> by_contra hn <;> simp [h, hn] at h1
      · exact ⟨fun h => False.elim (heE (hS₁E h)), fun h => False.elim (heE (hS₂E h))⟩
    · ext o; by_cases hoO : o ∈ oddPart A
      · have h1 := hmO_all1 o hoO; dsimp [mO] at h1; constructor <;> intro h <;> by_contra hn <;> simp [h, hn] at h1
      · exact ⟨fun h => False.elim (hoO (hT₁O h)), fun h => False.elim (hoO (hT₂O h))⟩
  · exfalso
    have hdisj := (even_modulus_cross_parity_disjoint hM hval).2 (-k) (by omega) hEge hOge
      (∑ e ∈ S₁, e - ∑ e ∈ S₂, e)
    refine hdisj ⟨⟨mE, hmE_nat, hmE_v⟩, ⟨mO, hmO_nat, ?_⟩⟩
    linear_combination hsum_zero

end BalancedParityCrossObstructions

end MinModulusGap.TypeAStructure
