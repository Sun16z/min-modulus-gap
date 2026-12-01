import MinModulusGap

/-!
# Combinatorial Double-Counting Gap for All Non-Elementary-2 Finite Abelian Groups

This file formally proves and kernel-verifies a strictly sharper `Ω(2^(n-1) / (n-1))`
exponential-gap lower bound for **every** non-elementary-2 finite abelian group `G`,
combining a general-group combinatorial double-counting argument on doubling shifts
`2 • a_i + Φ(P)` with the `iterated_two_torsion_reduction` theorem from `MinModulusGap.lean`.

## Main Theorems (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **`no_two_torsion_diff_double_count_gap`**:
   For any finite abelian group `G`, `n ≥ 2`, and valid `n`-tuple `g : Fin n → G` with no
   order-2 differences (`∀ i ≠ j, 2 • (g i - g j) ≠ 0`):
   `2 ^ (n - 1) - 1 ≤ (n - 1) * (|G| - 2 ^ (n - 1))`.

2. **`non_elem2_abelian_double_count_gap`**:
   For **every** finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple
   `g : Fin n → G`:
   **either** `|G| = 2 ^ (n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n-1)`),
   **or** `2 ^ (n - 1) - 1 ≤ (n - 1) * (|G| - 2 ^ (n - 1))`
   (equivalently `|G| ≥ 2 ^ (n - 1) + ⌈(2 ^ (n - 1) - 1) / (n - 1)⌉`).

3. **`cyclic_min_modulus_double_count_gap`** and **`odd_order_abelian_double_count_gap`**:
   Immediate corollaries for `ZMod N` (`n ≥ 3`, matching `IsValidMod` verbatim) and for all
   odd-order finite abelian groups (`n ≥ 2`).
-/

open Finset
open scoped BigOperators

namespace MinModulusGap

section DoubleCount

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Staying half-subsets for direction `i`: those `P ⊆ Fin m \ {i}` whose `2 a_i`-shift
lands back inside `HalfCube g i`. -/
def StaySubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter (fun P => 2 • diff g i + ssum g P ∈ HalfCube g i)

/-- Directions `i : Fin m` that hit `ssum g Q` via `2 • diff g i + ssum g P` for some `P`
avoiding `i`. -/
noncomputable def HitDirs (g : Fin (m + 1) → G) (Q : Finset (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i : Fin m => ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q)

/-- Double-counting pairs `(i, Q)` with `i ∉ Q`:
`∑ i : Fin m, |HalfSubsets i| = ∑ Q : Finset (Fin m), |Qᶜ|`. -/
private lemma sum_halfSubsets_card_eq_sum_compl_card (m : ℕ) :
    ∑ i : Fin m, (HalfSubsets i).card = ∑ Q : Finset (Fin m), (Qᶜ).card := by
  classical
  have hL : ∀ i : Fin m, (HalfSubsets i).card =
      ∑ Q : Finset (Fin m), if i ∉ Q then (1 : ℕ) else 0 := by
    intro i
    simp [HalfSubsets, Finset.sum_ite]
  have hR : ∀ Q : Finset (Fin m), (Qᶜ).card =
      ∑ i : Fin m, if i ∉ Q then (1 : ℕ) else 0 := by
    intro Q
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1
    ext i
    simp
  simp_rw [hL, hR]
  exact Finset.sum_comm

omit [Fintype G] in
/-- Partition of `HalfSubsets i` into `StaySubsets g i` and `ExitSubsets g i`. -/
private lemma card_stay_add_exit (g : Fin (m + 1) → G) (i : Fin m) :
    (StaySubsets g i).card + (ExitSubsets g i).card = (HalfSubsets i).card := by
  have := Finset.sum_filter_add_sum_filter_not (HalfSubsets i)
    (fun P => 2 • diff g i + ssum g P ∈ HalfCube g i) (fun _ => (1 : ℕ))
  simpa [StaySubsets, ExitSubsets] using this

omit [Fintype G] in
/-- Grouping staying pairs `(i, P)` by their target subset `Q` gives
`∑ i, |StaySubsets g i| = ∑ Q, |HitDirs g Q|`. -/
private lemma sum_staySubsets_card_eq_sum_hitDirs_card (g : Fin (m + 1) → G) (hg : ValidTuple g) :
    ∑ i : Fin m, (StaySubsets g i).card = ∑ Q : Finset (Fin m), (HitDirs g Q).card := by
  classical
  have hdir : ∀ i : Fin m, (StaySubsets g i).card =
      (Finset.univ.filter (fun Q : Finset (Fin m) =>
        ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q)).card := by
    intro i
    refine Finset.card_bij
      (fun P hP => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp hP).2))
      ?_ ?_ ?_
    · intro P hP
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hP).2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨P, (Finset.mem_filter.mp hP).1, hspec.2.symm⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      have hs1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hP₁).2)).2
      have hs2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hP₂).2)).2
      rw [heq] at hs1
      exact ssum_injective g hg (add_left_cancel (hs1.symm.trans hs2))
    · intro Q hQ
      obtain ⟨P, hP_half, hPQ⟩ := (Finset.mem_filter.mp hQ).2
      have hiP : i ∉ P := (Finset.mem_filter.mp hP_half).2
      have hiQ : i ∉ Q := by
        intro hiQ
        have hQ' : ssum g Q = diff g i + ssum g (Q.erase i) := by
          unfold ssum; rw [← Finset.add_sum_erase _ _ hiQ]
        rw [hQ'] at hPQ
        exact two_smul_ne_one_smul g hg i hiP (Finset.notMem_erase i Q) hPQ
      have hP_stay : P ∈ StaySubsets g i := by
        refine Finset.mem_filter.mpr ⟨hP_half, ?_⟩
        rw [HalfCube, Finset.mem_image]
        exact ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiQ⟩, hPQ.symm⟩
      refine ⟨P, hP_stay, ?_⟩
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hP_stay).2)
      exact ssum_injective g hg (hspec.2.trans hPQ)
  simp_rw [hdir]
  have hL : ∀ i : Fin m,
      (Finset.univ.filter (fun Q : Finset (Fin m) =>
        ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q)).card =
      ∑ Q : Finset (Fin m),
        if ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q then (1 : ℕ) else 0 := by
    intro i; simp
  have hR : ∀ Q : Finset (Fin m),
      (HitDirs g Q).card =
      ∑ i : Fin m,
        if ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q then (1 : ℕ) else 0 := by
    intro Q; simp [HitDirs]
  simp_rw [hL, hR]
  exact Finset.sum_comm

omit [Fintype G] in
/-- Every direction hitting `Q` lies outside `Q`. -/
private lemma hitDirs_subset_compl (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (Q : Finset (Fin m)) : HitDirs g Q ⊆ Qᶜ := by
  classical
  intro i hi
  rw [HitDirs, Finset.mem_filter] at hi
  obtain ⟨P, hP_half, hPQ⟩ := hi.2
  have hiP : i ∉ P := (Finset.mem_filter.mp hP_half).2
  rw [Finset.mem_compl]
  intro hiQ
  have hQ' : ssum g Q = diff g i + ssum g (Q.erase i) := by
    unfold ssum; rw [← Finset.add_sum_erase _ _ hiQ]
  rw [hQ'] at hPQ
  exact two_smul_ne_one_smul g hg i hiP (Finset.notMem_erase i Q) hPQ

omit [Fintype G] in
/-- Core fiber bound: if `g` has no order-2 differences, then for every `Q ≠ univ`,
`|HitDirs g Q| + 1 ≤ |Qᶜ|`. -/
private lemma card_hitDirs_add_one_le_compl (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin (m + 1), i ≠ j → 2 • (g i - g j) ≠ 0)
    (Q : Finset (Fin m)) (hQ : Q ≠ Finset.univ) :
    (HitDirs g Q).card + 1 ≤ (Qᶜ).card := by
  classical
  have hsub : HitDirs g Q ⊆ Qᶜ := hitDirs_subset_compl g hg Q
  have hQc_ne : (Qᶜ).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    apply hQ
    rw [← compl_compl Q, h]
    simp
  by_cases hne : (HitDirs g Q).Nonempty
  · -- For each `i ∈ HitDirs g Q`, pick its witness `P_i ∈ HalfSubsets i`.
    let wP : Fin m → Finset (Fin m) := fun i =>
      if h : ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q then
        Classical.choose h
      else ∅
    have hwP_spec : ∀ i ∈ HitDirs g Q,
        wP i ∈ HalfSubsets i ∧ 2 • diff g i + ssum g (wP i) = ssum g Q := by
      intro i hi
      have hex : ∃ P ∈ HalfSubsets i, 2 • diff g i + ssum g P = ssum g Q :=
        (Finset.mem_filter.mp hi).2
      simpa [wP, hex] using Classical.choose_spec hex
    -- Choose `i0 ∈ HitDirs g Q` minimizing `|(wP i)|`.
    obtain ⟨i0, hi0_mem, hi0_min⟩ :=
      Finset.exists_min_image (HitDirs g Q) (fun i => (wP i).card) hne
    set P0 : Finset (Fin m) := wP i0
    have hP0_half : P0 ∈ HalfSubsets i0 := (hwP_spec i0 hi0_mem).1
    have hP0_eq : 2 • diff g i0 + ssum g P0 = ssum g Q := (hwP_spec i0 hi0_mem).2
    have hi0_not_P0 : i0 ∉ P0 := (Finset.mem_filter.mp hP0_half).2
    have hi0_not_Q : i0 ∉ Q := Finset.mem_compl.mp (hsub hi0_mem)
    -- Step 1: `P0` is not a subset of `Q`.
    have hP0_not_sub : ¬ P0 ⊆ Q := by
      intro hsubQ
      have hdiff_sum : ssum g (Q \ P0) + ssum g P0 = ssum g Q := by
        unfold ssum; exact Finset.sum_sdiff hsubQ
      have h2eq : 2 • diff g i0 = ssum g (Q \ P0) := by
        have : 2 • diff g i0 + ssum g P0 = ssum g (Q \ P0) + ssum g P0 :=
          hP0_eq.trans hdiff_sum.symm
        exact add_right_cancel this
      by_cases hemp : Q \ P0 = ∅
      · rw [hemp, ssum, Finset.sum_empty] at h2eq
        exact hno2 i0.succ 0 (Fin.succ_ne_zero i0) h2eq
      · have hi0_not_sdiff : i0 ∉ Q \ P0 := fun h => hi0_not_Q (Finset.mem_sdiff.mp h).1
        have hdrop := level_drop g hg i0 (Finset.notMem_empty i0) hi0_not_sdiff
          (by simpa [ssum] using h2eq)
        have hpos : 0 < (Q \ P0).card :=
          Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hemp)
        simp only [Finset.card_empty] at hdrop
        omega
    -- Hence there exists `x ∈ P0` with `x ∉ Q` (so `x ∈ Qᶜ`).
    obtain ⟨x, hx_P0, hx_not_Q⟩ := Finset.not_subset.mp hP0_not_sub
    have hx_Qc : x ∈ Qᶜ := Finset.mem_compl.mpr hx_not_Q
    -- Step 2: `x ∉ HitDirs g Q` by minimality of `P0.card` and `no_valid_relation`.
    have hx_not_hit : x ∉ HitDirs g Q := by
      intro hx_hit
      set Px : Finset (Fin m) := wP x
      have hPx_half : Px ∈ HalfSubsets x := (hwP_spec x hx_hit).1
      have hPx_eq : 2 • diff g x + ssum g Px = ssum g Q := (hwP_spec x hx_hit).2
      have hx_not_Px : x ∉ Px := (Finset.mem_filter.mp hPx_half).2
      have hcard_le : P0.card ≤ Px.card := hi0_min x hx_hit
      have hxi0 : x ≠ i0 := fun h => hi0_not_P0 (h ▸ hx_P0)
      set P0' : Finset (Fin m) := P0.erase x
      have hx_not_P0' : x ∉ P0' := Finset.notMem_erase x P0
      let d : Fin m → ℤ := fun k =>
        (if k = i0 then 2 else 0) + (if k ∈ P0' then 1 else 0) -
          (if k = x then 1 else 0) - (if k ∈ Px then 1 else 0)
      have hd_ge : ∀ k : Fin m, (-1 : ℤ) ≤ d k := by
        intro k
        by_cases hkx : k = x
        · subst hkx
          simp [d, hxi0, hx_not_Px, hx_not_P0']
        · dsimp [d]
          split_ifs <;> omega
      have hd_sum : ∑ k : Fin m, d k ≤ 1 := by
        have hsum_d : ∑ k : Fin m, d k =
            2 + (P0'.card : ℤ) - 1 - (Px.card : ℤ) := by
          simp [d, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have herase : P0'.card + 1 = P0.card := Finset.card_erase_add_one hx_P0
        omega
      have hd_rel : ∑ k : Fin m, d k • diff g k = 0 := by
        have h1 : ∑ k : Fin m, d k • diff g k =
            (2 : ℤ) • diff g i0 + ssum g P0' - diff g x - ssum g Px := by
          simp [d, sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ite_smul, ssum]
        have h2i0 : (2 : ℤ) • diff g i0 = 2 • diff g i0 := by simp [two_smul]
        have hP0_split : diff g x + ssum g P0' = ssum g P0 := by
          unfold ssum; exact Finset.add_sum_erase _ _ hx_P0
        rw [h1, h2i0]
        have hsub_eq : 2 • diff g i0 + ssum g P0' - diff g x - ssum g Px =
            (2 • diff g i0 + ssum g P0) - (2 • diff g x + ssum g Px) := by
          rw [← hP0_split, two_smul]
          abel
        rw [hsub_eq, hP0_eq, hPx_eq, sub_self]
      have hdi0 := no_valid_relation g hg d hd_ge hd_sum hd_rel i0
      have hi0_not_er : i0 ∉ P0' := fun h => hi0_not_P0 (Finset.mem_of_mem_erase h)
      simp [d, hi0_not_er, hxi0.symm] at hdi0
      split_ifs at hdi0 <;> omega
    -- Step 3: `HitDirs g Q ⊆ Qᶜ.erase x` gives `|HitDirs g Q| + 1 ≤ |Qᶜ|`.
    have hsub_er : HitDirs g Q ⊆ (Qᶜ).erase x := by
      intro i hi
      refine Finset.mem_erase.mpr ⟨fun hix => hx_not_hit (hix ▸ hi), hsub hi⟩
    have hle := Finset.card_le_card hsub_er
    have her := Finset.card_erase_add_one hx_Qc
    omega
  · have hemp : HitDirs g Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.card_empty]
    have hpos : 1 ≤ (Qᶜ).card := hQc_ne.card_pos
    omega

/-- **HEADLINE THEOREM A (No-Order-2-Difference Double-Counting Gap)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`
with no order-2 differences (`∀ i ≠ j, 2 • (g i - g j) ≠ 0`),
`2 ^ (n - 1) - 1 ≤ (n - 1) * (|G| - 2 ^ (n - 1))`. -/
theorem no_two_torsion_diff_double_count_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin n, i ≠ j → 2 • (g i - g j) ≠ 0) :
    2 ^ (n - 1) - 1 ≤ (n - 1) * (Fintype.card G - 2 ^ (n - 1)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  -- 1. Sum `|HitDirs g Q| + 1 ≤ |Qᶜ|` over all `Q ≠ univ`.
  let nonUniv : Finset (Finset (Fin m)) := Finset.univ.erase Finset.univ
  have hnonUniv_card : nonUniv.card = 2 ^ m - 1 := by
    simp [nonUniv, Fintype.card_finset, Fintype.card_fin]
  have hsum_nonUniv :
      ∑ Q ∈ nonUniv, (HitDirs g Q).card + (2 ^ m - 1) ≤ ∑ Q ∈ nonUniv, (Qᶜ).card := by
    have h1 : ∑ Q ∈ nonUniv, ((HitDirs g Q).card + 1) ≤ ∑ Q ∈ nonUniv, (Qᶜ).card :=
      Finset.sum_le_sum fun Q hQ =>
        card_hitDirs_add_one_le_compl g hg hno2 Q (Finset.mem_erase.mp hQ).1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hnonUniv_card] at h1
    exact h1
  have huniv_hit : (HitDirs g (Finset.univ : Finset (Fin m))).card = 0 := by
    have hsub := hitDirs_subset_compl g hg (Finset.univ : Finset (Fin m))
    simp only [compl_univ, Finset.subset_empty] at hsub
    simp [hsub]
  have huniv_compl : ((Finset.univ : Finset (Fin m))ᶜ).card = 0 := by simp
  have hsum_all :
      ∑ Q : Finset (Fin m), (HitDirs g Q).card + (2 ^ m - 1) ≤
      ∑ Q : Finset (Fin m), (Qᶜ).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin m)))]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Finset.univ : Finset (Fin m)))]
    rw [huniv_hit, huniv_compl, zero_add, zero_add]
    exact hsum_nonUniv
  -- 2. Relate to `∑ i, |ExitSubsets g i|` via partition and double-counting.
  have hpart :
      ∑ i : Fin m, (StaySubsets g i).card + ∑ i : Fin m, (ExitSubsets g i).card =
      ∑ Q : Finset (Fin m), (Qᶜ).card := by
    rw [← Finset.sum_add_distrib]
    simp_rw [card_stay_add_exit]
    exact sum_halfSubsets_card_eq_sum_compl_card m
  rw [sum_staySubsets_card_eq_sum_hitDirs_card g hg] at hpart
  have hexit_lb : 2 ^ m - 1 ≤ ∑ i : Fin m, (ExitSubsets g i).card := by omega
  have hexit_ub : ∑ i : Fin m, (ExitSubsets g i).card ≤ m * (Fintype.card G - 2 ^ m) := by
    calc ∑ i : Fin m, (ExitSubsets g i).card
        ≤ ∑ _i : Fin m, (Fintype.card G - 2 ^ m) :=
          Finset.sum_le_sum fun i _ => card_exitSubsets_le_excess g hg i
      _ = m * (Fintype.card G - 2 ^ m) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact le_trans hexit_lb hexit_ub

/-- Elementary inequality `k + 1 ≤ 2 ^ k` (used to lift the double-counting gap through
`iterated_two_torsion_reduction`). -/
private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

/-- **HEADLINE THEOREM B (Universal Non-Elementary-2 Finite Abelian Group Double-Counting Gap)**:
For **every** finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`:
**either** `|G| = 2 ^ (n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n-1)`),
**or** `2 ^ (n - 1) - 1 ≤ (n - 1) * (|G| - 2 ^ (n - 1))`.

This strictly generalizes Sitjar's cyclic double-counting bound (Nov 2026) to all finite
abelian groups via `iterated_two_torsion_reduction`, with zero `sorry` and standard axioms only. -/
theorem non_elem2_abelian_double_count_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      2 ^ (n - 1) - 1 ≤ (n - 1) * (Fintype.card G - 2 ^ (n - 1)) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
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
    by_cases ht_eq1 : t = 1
    · subst ht_eq1
      simp only [Nat.add_sub_cancel] at hLag
      have hq_ge2 : 2 ≤ Fintype.card (G ⧸ V) := by
        have hpos : 0 < Fintype.card (G ⧸ V) := Fintype.card_pos
        by_contra hlt
        have hq1 : Fintype.card (G ⧸ V) = 1 := by omega
        rw [hq1, one_mul] at hLag
        exact hEq hLag
      have hdiff_ge : 2 ^ m ≤ Fintype.card G - 2 ^ m := by
        have : 2 * 2 ^ m ≤ Fintype.card G := by
          rw [hLag]; exact Nat.mul_le_mul_right _ hq_ge2
        omega
      calc 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
        _ ≤ Fintype.card G - 2 ^ m := hdiff_ge
        _ = 1 * (Fintype.card G - 2 ^ m) := (one_mul _).symm
        _ ≤ m * (Fintype.card G - 2 ^ m) := Nat.mul_le_mul_right _ hm1
    · have ht2 : 2 ≤ t := by omega
      have hq_gap : 2 ^ (t - 1) - 1 ≤ (t - 1) * (Fintype.card (G ⧸ V) - 2 ^ (t - 1)) :=
        no_two_torsion_diff_double_count_gap t ht2 h hh_val hh_no2
      have hq_ge : 2 ^ (t - 1) ≤ Fintype.card (G ⧸ V) := by
        obtain ⟨r, hr⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
        subst hr
        simpa using card_ge_two_pow h hh_val
      set k : ℕ := m + 1 - t
      have hpow_comb : 2 ^ (t - 1) * 2 ^ k = 2 ^ m := by
        rw [← pow_add]; congr 1; omega
      have hdiff_eq : Fintype.card G - 2 ^ m = (Fintype.card (G ⧸ V) - 2 ^ (t - 1)) * 2 ^ k := by
        rw [hLag, ← hpow_comb, Nat.sub_mul]
      have hscaled : (2 ^ (t - 1) - 1) * 2 ^ k ≤ (t - 1) * (Fintype.card G - 2 ^ m) := by
        rw [hdiff_eq, ← mul_assoc]
        exact Nat.mul_le_mul_right (2 ^ k) hq_gap
      -- Cancel `t - 1 ≥ 1` after multiplying by `m`:
      -- Suffices `(t - 1) * (2^m - 1) ≤ m * ((2^(t-1) - 1) * 2^k)`.
      have hkey : (t - 1) * (2 ^ m - 1) ≤ m * ((2 ^ (t - 1) - 1) * 2 ^ k) := by
        by_cases hk0 : k = 0
        · have htm : t - 1 = m := by omega
          rw [hk0, pow_zero, mul_one, htm]
        · have hk1 : 1 ≤ k := by omega
          have h2t_pos : 1 ≤ 2 ^ (t - 1) := Nat.one_le_pow _ _ (by decide)
          have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
          have h2t_ge : t - 1 ≤ 2 ^ (t - 1) - 1 := by
            have h1 := succ_le_two_pow (t - 2)
            have h2 : 2 ^ (t - 1) = 2 * 2 ^ (t - 2) := by
              rw [show t - 1 = (t - 2) + 1 by omega, pow_succ']
            omega
          have hmul_k : t - 1 ≤ k * (2 ^ (t - 1) - 1) :=
            le_trans h2t_ge (Nat.le_mul_of_pos_left _ hk1)
          have hm_split : m = k + (t - 1) := by omega
          -- `m * (2^(t-1) - 1) * 2^k = (k * (2^(t-1) - 1) + (t - 1) * (2^(t-1) - 1)) * 2^k`
          -- `≥ ((t - 1) + (t - 1) * (2^(t-1) - 1)) * 2^k = (t - 1) * 2^(t-1) * 2^k = (t - 1) * 2^m`.
          have hstep1 : (t - 1) * 2 ^ (t - 1) ≤ m * (2 ^ (t - 1) - 1) := by
            rw [hm_split, add_mul]
            have h3 : (t - 1) + (t - 1) * (2 ^ (t - 1) - 1) = (t - 1) * 2 ^ (t - 1) := by
              rw [add_comm, ← Nat.mul_add_one, Nat.sub_add_cancel h2t_pos]
            omega
          calc (t - 1) * (2 ^ m - 1)
              ≤ (t - 1) * 2 ^ m := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            _ = (t - 1) * 2 ^ (t - 1) * 2 ^ k := by rw [← hpow_comb, mul_assoc]
            _ ≤ m * (2 ^ (t - 1) - 1) * 2 ^ k := Nat.mul_le_mul_right _ hstep1
            _ = m * ((2 ^ (t - 1) - 1) * 2 ^ k) := by ring
      have hcomb : (t - 1) * (2 ^ m - 1) ≤ (t - 1) * (m * (Fintype.card G - 2 ^ m)) := by
        calc (t - 1) * (2 ^ m - 1)
            ≤ m * ((2 ^ (t - 1) - 1) * 2 ^ k) := hkey
          _ ≤ m * ((t - 1) * (Fintype.card G - 2 ^ m)) := Nat.mul_le_mul_left m hscaled
          _ = (t - 1) * (m * (Fintype.card G - 2 ^ m)) := by ring
      exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- **Corollary 1 (Cyclic Group `Ω(2^(n-1)/(n-1))` Gap, Verbatim `IsValidMod`)**:
For every `n ≥ 3`, `N > 0`, and valid `n`-subset `A ⊆ ZMod N`,
`2 ^ (n - 1) - 1 ≤ (n - 1) * (N - 2 ^ (n - 1))`. -/
theorem cyclic_min_modulus_double_count_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    2 ^ (n - 1) - 1 ≤ (n - 1) * (N - 2 ^ (n - 1)) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_double_count_gap n (by omega) g hg with ⟨hcard_eq, hexp2⟩ | hgap
  · exfalso
    rw [ZMod.card] at hcard_eq
    have hge4 : 4 ≤ N := by
      rw [hcard_eq]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h1 := hexp2 (1 : ZMod N)
    have hdvd : N ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [two_smul, one_add_one_eq_two] using h1
    have hle2 : N ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  · simpa [ZMod.card] using hgap

/-- Ceiling-form statement of `cyclic_min_modulus_double_count_gap`:
`2 ^ (n - 1) + (2 ^ (n - 1) - 1 + (n - 2)) / (n - 1) ≤ N`. -/
theorem cyclic_min_modulus_double_count_ceil (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    2 ^ (n - 1) + (2 ^ (n - 1) - 1 + (n - 2)) / (n - 1) ≤ N := by
  have hgap := cyclic_min_modulus_double_count_gap n N hn hN A hcard hval
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hge : 2 ^ m ≤ N := by simpa [ZMod.card] using card_ge_two_pow g hg
  simp only [Nat.add_sub_cancel] at hgap ⊢
  rw [show m + 1 - 2 = m - 1 by omega]
  have hdiv : (2 ^ m - 1 + (m - 1)) / m ≤ N - 2 ^ m := by
    have h1 : 2 ^ m - 1 + (m - 1) < m * (N - 2 ^ m + 1) := by
      rw [Nat.mul_add_one]; omega
    have h2 : (2 ^ m - 1 + (m - 1)) / m < N - 2 ^ m + 1 := Nat.div_lt_of_lt_mul h1
    omega
  omega

/-- **Corollary 2 (Odd-Order Finite Abelian Group `Ω(2^(n-1)/(n-1))` Gap)**:
For every odd-order finite abelian group `G`, `n ≥ 2`, and valid `n`-tuple `g : Fin n → G`,
`2 ^ (n - 1) - 1 ≤ (n - 1) * (|G| - 2 ^ (n - 1))`. -/
theorem odd_order_abelian_double_count_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    2 ^ (n - 1) - 1 ≤ (n - 1) * (Fintype.card G - 2 ^ (n - 1)) := by
  rcases non_elem2_abelian_double_count_gap n hn g hg with ⟨hcard_eq, _⟩ | hgap
  · exfalso
    rw [hcard_eq] at hodd
    obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
    rw [hk, pow_succ'] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul _)
  · exact hgap

end DoubleCount

end MinModulusGap
