import MinModulusGapFortyFiveThirtySeconds

/-!
# Unconditional `(23/16) · 2^(n-1)` (`1.4375`) Constant-Factor Lower Bound

This module upgrades the universal constant-factor exponential-gap lower bound from
`(45/32) · 2^(n-1) = 1.40625 · 2^(n-1)` (v6.0.0) to:

$$|G| \ge \frac{23}{16} \cdot 2^{n-1} = 1.4375 \cdot 2^{n-1}$$

(capturing **87.5%** of the gap from `1` to the sharp general-abelian ceiling `3/2 · 2^(n-1)`),
across **all** non-elementary-2 finite abelian groups (`n ≥ 2`), **all** odd-order finite abelian
groups (`n ≥ 2`), and **all** cyclic groups `ℤ/Nℤ` (`n ≥ 3`), with **zero direction switching**,
**zero `sorry`**, and **zero `native_decide`**.

## Key Breakthrough: Per-State Bollobás Conditioning + Universal No-Swap Lemma

Every branch in `MinModulusGapFortyFiveThirtySeconds.lean` except `case_no_small_b00` (with
`k ∈ {1, 2, 3}` pairs of type `(2, 2)` in `B(0, 0)`) was already `≥ 23/16`. To close the
remaining `1/32` gap:

1. **Universal Per-State Bollobás Conditioning (`per_state_bollobas`)**:
   For any symmetric Bollobás family `ℱ` on `X`, any subset `U ⊆ X`, and any state `S_U ⊆ U`,
   the hitting subfamily `ℱ_{S_U} = {p ∈ ℱ : p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U}` maps
   injectively via `(A, B) ↦ (A \ U, B \ U)` to a symmetric Bollobás family on `X \ U`.
2. **Universal No-Swap Lemma (`no_swap_gridPairs`)**:
   Under `NoTwoTorsionDiff`, no two pairs `p, q ∈ GridPairs g i L D` can differ by a single-element
   swap (`p.1 \ q.1 = {x} = q.2 \ p.2` and `q.1 \ p.1 = {y} = p.2 \ q.2`).
3. **Zero-Excess `B(0, 0)` Bound (`b00_twentythree_sixteenths_core`)**:
   Conditioning `GridBlock g i 0 0` on the union `U` (`|U| ≤ 6`) of `P_22` (`k ∈ {1, 2, 3}`)
   proves the unified inequality
   `512 * c(0,0) + (101 * wCell 0 1 + 101 * wCell 1 0 + 10 * wCell 1 1) * 2^(m-1) ≤ 160 * 2^(m-1)`.
   Adding `43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) ≤ 128` drops the total `K = 4` penalty
   from `304 * 2^(m-1)` to `288 * 2^(m-1)`, proving `23 * 2^m ≤ 16 * |G|`.
-/

namespace MinModulusGap

open scoped BigOperators

section PerStateBollobas

/-- **Universal Per-State Bollobás Conditioning**:
For any symmetric cross-intersecting Bollobás family `ℱ` on a finite ground set `α`,
any subset `U : Finset α`, and any state `S_U ⊆ U`, the subfamily of pairs hitting `S_U`
(`p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U`) has total reduced Bollobás weight `≤ 1`. -/
theorem per_state_bollobas {α : Type*} [DecidableEq α] [Fintype α]
    (ℱ : Finset (Finset α × Finset α))
    (hdisj : ∀ p ∈ ℱ, Disjoint p.1 p.2)
    (hcross : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → (p.1 ∩ q.2).Nonempty)
    (U S_U : Finset α) :
    ∑ p ∈ ℱ.filter (fun p => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U),
      (1 : ℝ) / (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) ≤ 1 := by
  classical
  set ℱ_hit := ℱ.filter (fun p => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U)
  let restrict : Finset α × Finset α → Finset α × Finset α := fun p => (p.1 \ U, p.2 \ U)
  have hcross_res : ∀ p ∈ ℱ_hit, ∀ q ∈ ℱ_hit, p ≠ q →
      ((p.1 \ U) ∩ (q.2 \ U)).Nonempty := by
    intro p hp q hq hne
    have hp' := Finset.mem_filter.mp hp
    have hq' := Finset.mem_filter.mp hq
    obtain ⟨x, hx⟩ := hcross p hp'.1 q hq'.1 hne
    have hxp : x ∈ p.1 := (Finset.mem_inter.mp hx).1
    have hxq : x ∈ q.2 := (Finset.mem_inter.mp hx).2
    have hxU : x ∉ U := by
      intro hxU
      have hxS : x ∈ S_U := hp'.2.1 (Finset.mem_inter.mpr ⟨hxp, hxU⟩)
      exact Finset.disjoint_left.mp hq'.2.2 (Finset.mem_inter.mpr ⟨hxq, hxU⟩) hxS
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hxU⟩,
      Finset.mem_sdiff.mpr ⟨hxq, hxU⟩⟩⟩
  have hinj : Set.InjOn restrict (↑ℱ_hit : Set (Finset α × Finset α)) := by
    intro p hp q hq heq
    by_contra hne
    obtain ⟨x, hx⟩ := hcross_res p hp q hq hne
    have hx1 : x ∈ p.1 \ U := (Finset.mem_inter.mp hx).1
    have hx2 : x ∈ q.2 \ U := (Finset.mem_inter.mp hx).2
    have hq1 : p.1 \ U = q.1 \ U := congrArg Prod.fst heq
    rw [hq1] at hx1
    exact Finset.disjoint_left.mp (hdisj q (Finset.mem_filter.mp hq).1)
      (Finset.mem_sdiff.mp hx1).1 (Finset.mem_sdiff.mp hx2).1
  have hbol := bollobas_two_families (Finset.univ \ U).card (Finset.univ \ U) rfl
    (ℱ_hit.image restrict)
    (by
      intro r hr
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl,
        Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl,
        (hdisj p (Finset.mem_filter.mp hp).1).mono Finset.sdiff_subset Finset.sdiff_subset⟩)
    (by
      intro r₁ hr₁ r₂ hr₂ hne
      obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hr₁
      obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hr₂
      have hpne : p₁ ≠ p₂ := fun h => hne (by rw [h])
      obtain ⟨x, hx⟩ := hcross_res p₁ hp₁ p₂ hp₂ hpne
      exact Finset.not_disjoint_iff.mpr ⟨x, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩)
  rw [Finset.sum_image hinj] at hbol
  exact hbol

/-- **Weighted Per-State Bollobás Inequality**:
Summing `R S_U` times `per_state_bollobas` over all states `S_U ∈ U.powerset` yields the
exact weight-redistribution bound for any nonnegative state budget `R`. -/
theorem weighted_per_state_bollobas {α : Type*} [DecidableEq α] [Fintype α]
    (ℱ : Finset (Finset α × Finset α))
    (hdisj : ∀ p ∈ ℱ, Disjoint p.1 p.2)
    (hcross : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → (p.1 ∩ q.2).Nonempty)
    (U : Finset α) (R : Finset α → ℝ) (hR : ∀ S_U ∈ U.powerset, 0 ≤ R S_U) :
    ∑ p ∈ ℱ,
      ((∑ S_U ∈ U.powerset.filter (fun S_U => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U), R S_U) /
        (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ)) ≤
      ∑ S_U ∈ U.powerset, R S_U := by
  classical
  have hstep : ∀ S_U ∈ U.powerset,
      ∑ p ∈ ℱ.filter (fun p => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U),
        R S_U / (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) ≤ R S_U := by
    intro S_U hS
    have h1 := per_state_bollobas ℱ hdisj hcross U S_U
    have h2 := mul_le_mul_of_nonneg_left h1 (hR S_U hS)
    rw [mul_one, Finset.mul_sum] at h2
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  have hsum := Finset.sum_le_sum hstep
  refine le_trans (le_of_eq ?_) hsum
  simp only [Finset.sum_filter, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun S_U _ => ?_
  split_ifs <;> ring

end PerStateBollobas

section NoSwapAndBinom

/-- **Universal No-Swap Lemma**:
Under `ValidTuple g` and `NoTwoTorsionDiff g`, no two pairs `p, q ∈ GridPairs g i L D` can
differ by a single-element swap (`p.1 \ q.1 = {x} = q.2 \ p.2` and `q.1 \ p.1 = {y} = p.2 \ q.2`). -/
theorem no_swap_gridPairs {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : Fin (m + 1) → G)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (i : Fin m) (L D : ℕ)
    {p q : Finset (Fin m) × Finset (Fin m)}
    (hp : p ∈ GridPairs g i L D) (hq : q ∈ GridPairs g i L D)
    {x y : Fin m}
    (hx1 : p.1 \ q.1 = {x}) (hx2 : q.2 \ p.2 = {x})
    (hy1 : q.1 \ p.1 = {y}) (hy2 : p.2 \ q.2 = {y}) : False := by
  have heq_p := (Finset.mem_filter.mp hp).2.2.2
  have heq_q := (Finset.mem_filter.mp hq).2.2.2
  have hsub : (ssum g p.1 - ssum g q.1) = (ssum g p.2 - ssum g q.2) := by
    have h1 : ((L + 2) • diff g i + ssum g p.1) - ((L + 2) • diff g i + ssum g q.1) =
        ssum g p.2 - ssum g q.2 := by rw [heq_p, heq_q]
    simpa [add_sub_add_left_eq_sub] using h1
  have hdiff_set : ∀ A B : Finset (Fin m), ssum g A - ssum g B = ssum g (A \ B) - ssum g (B \ A) := by
    intro A B
    have hdisj1 : Disjoint (A ∩ B) (A \ B) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2
    have hdisj2 : Disjoint (B ∩ A) (B \ A) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 => (Finset.mem_sdiff.mp hz2).2 (Finset.mem_inter.mp hz1).2
    have hA : ssum g A = ssum g (A ∩ B) + ssum g (A \ B) := by
      unfold ssum
      rw [← Finset.sum_union hdisj1, show (A ∩ B) ∪ (A \ B) = A by ext z; simp]
    have hB : ssum g B = ssum g (A ∩ B) + ssum g (B \ A) := by
      unfold ssum
      rw [Finset.inter_comm, ← Finset.sum_union hdisj2,
        show (B ∩ A) ∪ (B \ A) = B by ext z; simp]
    rw [hA, hB]; abel
  rw [hdiff_set p.1 q.1, hdiff_set p.2 q.2, hx1, hy1, hy2, hx2] at hsub
  simp only [ssum, Finset.sum_singleton] at hsub
  have h2eq : 2 • (diff g x - diff g y) = 0 := by
    rw [two_nsmul]
    have h0 : (diff g x - diff g y) - (diff g y - diff g x) = 0 := sub_eq_zero.mpr hsub
    calc (diff g x - diff g y) + (diff g x - diff g y)
        = (diff g x - diff g y) - (diff g y - diff g x) := by abel
      _ = 0 := h0
  have hxy : x ≠ y := by
    intro hxy
    subst hxy
    have hxp1 : x ∈ p.1 := (Finset.mem_sdiff.mp (hx1.symm ▸ Finset.mem_singleton_self x)).1
    have hxp2 : x ∈ p.2 := (Finset.mem_sdiff.mp (hy2.symm ▸ Finset.mem_singleton_self x)).1
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hp).2.1 hxp1 hxp2
  have hdiff_eq : diff g x - diff g y = g x.succ - g y.succ := by
    unfold diff; abel
  rw [hdiff_eq] at h2eq
  exact hno2 x.succ y.succ (Fin.succ_injective _ |>.ne hxy) h2eq

/-- Clean 9-entry upper bound on `512 * C(2a - ra - rb, a - ra) / 2^(2a - ra - rb)`
for `1 ≤ ra`, `1 ≤ rb`, `ra + rb ≤ 6`, `max(3, ra, rb) ≤ a`. -/
def rate512UB (ra rb : ℕ) : ℕ :=
  if ra = 3 ∧ rb = 3 then 512
  else if (ra = 2 ∧ rb = 2) ∨ (ra = 3 ∧ rb = 2) ∨ (ra = 2 ∧ rb = 3) then 256
  else if (ra = 1 ∧ rb = 1) ∨ (ra = 2 ∧ rb = 1) ∨ (ra = 1 ∧ rb = 2) then 192
  else if (ra = 3 ∧ rb = 1) ∨ (ra = 1 ∧ rb = 3) ∨ (ra = 4 ∧ rb = 2) ∨ (ra = 2 ∧ rb = 4) then 128
  else if (ra = 4 ∧ rb = 1) ∨ (ra = 1 ∧ rb = 4) then 84
  else 64

private lemma choose_diff_four_le_eighth :
    ∀ r : ℕ, 8 * Nat.choose (2 * r + 4) r ≤ 2 ^ (2 * r + 4) := by
  intro r
  induction r with
  | zero => decide
  | succ k ih =>
    by_cases hk : k ≤ 4
    · interval_cases k <;> decide
    · have h1 : (k + 1) * (k + 5) * Nat.choose (2 * k + 6) (k + 1) =
          (2 * k + 6) * (2 * k + 5) * Nat.choose (2 * k + 4) k := by
        have hc : Nat.choose (2 * k + 5) (k + 1) * (k + 1) = (2 * k + 5) * Nat.choose (2 * k + 4) k := by
          have := Nat.add_one_mul_choose_eq (2 * k + 4) k; linarith
        have hd : Nat.choose (2 * k + 6) (k + 1) * (k + 5) = (2 * k + 6) * Nat.choose (2 * k + 5) (k + 1) := by
          have hsym : Nat.choose (2 * k + 6) (k + 1) = Nat.choose (2 * k + 6) (k + 5) := by
            rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 6)]; congr 1; omega
          have hsym2 : Nat.choose (2 * k + 5) (k + 1) = Nat.choose (2 * k + 5) (k + 4) := by
            rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 5)]; congr 1; omega
          rw [hsym, hsym2]
          have := Nat.add_one_mul_choose_eq (2 * k + 5) (k + 4)
          linarith
        nlinarith
      have h2 : (2 * k + 6) * (2 * k + 5) ≤ 4 * ((k + 1) * (k + 5)) := by nlinarith
      have hpow : 2 ^ (2 * (k + 1) + 4) = 4 * 2 ^ (2 * k + 4) := by
        rw [show 2 * (k + 1) + 4 = (2 * k + 4) + 2 by omega, pow_add]; ring
      rw [hpow]
      have hmul : (k + 1) * (k + 5) * (8 * Nat.choose (2 * (k + 1) + 4) (k + 1)) ≤
          (k + 1) * (k + 5) * (4 * 2 ^ (2 * k + 4)) := by
        calc (k + 1) * (k + 5) * (8 * Nat.choose (2 * (k + 1) + 4) (k + 1))
            = 8 * ((k + 1) * (k + 5) * Nat.choose (2 * k + 6) (k + 1)) := by ring
          _ = (2 * k + 6) * (2 * k + 5) * (8 * Nat.choose (2 * k + 4) k) := by rw [h1]; ring
          _ ≤ (2 * k + 6) * (2 * k + 5) * 2 ^ (2 * k + 4) := Nat.mul_le_mul_left _ ih
          _ ≤ (4 * ((k + 1) * (k + 5))) * 2 ^ (2 * k + 4) := Nat.mul_le_mul_right _ h2
          _ = (k + 1) * (k + 5) * (4 * 2 ^ (2 * k + 4)) := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma choose_ge3_le_three_eighths (n k : ℕ) (hn : 3 ≤ n) :
    8 * Nat.choose n k ≤ 3 * 2 ^ n := by
  by_cases hkn : k ≤ n
  · have h := choose_le_three_eighths_pow k (n - k) (by omega)
    rw [show k + (n - k) = n by omega] at h; exact h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega

lemma choose_rate_512_le (ra rb a : ℕ)
    (hra : 1 ≤ ra) (hrb : 1 ≤ rb) (hsum : ra + rb ≤ 6)
    (ha3 : 3 ≤ a) (hara : ra ≤ a) (harb : rb ≤ a) :
    512 * Nat.choose (2 * a - ra - rb) (a - ra) ≤ rate512UB ra rb * 2 ^ (2 * a - ra - rb) := by
  have h16 : ra ≤ 5 := by omega
  have h26 : rb ≤ 5 := by omega
  interval_cases ra <;> interval_cases rb <;> simp [rate512UB] <;> try omega
  · -- (1, 1): 2a - 2 >= 4 >= 3
    have h := choose_ge3_le_three_eighths (2 * a - 1 - 1) (a - 1) (by omega)
    omega
  · -- (1, 2): 2a - 3 >= 3
    have h := choose_ge3_le_three_eighths (2 * a - 1 - 2) (a - 1) (by omega)
    omega
  · -- (1, 3): diff = 2
    have h := choose_abs_diff_two_le_quarter (a - 1) (a - 3) (Or.inl (by omega))
    rw [show (a - 1) + (a - 3) = 2 * a - 1 - 3 by omega] at h; omega
  · -- (1, 4): diff = 3
    have h := choose_abs_diff_three_le_21_128 (a - 1) (a - 4) (Or.inl (by omega))
    rw [show (a - 1) + (a - 4) = 2 * a - 1 - 4 by omega] at h; omega
  · -- (1, 5): diff = 4
    have h := choose_diff_four_le_eighth (a - 5)
    have hsym : Nat.choose (2 * a - 1 - 5) (a - 1) = Nat.choose (2 * (a - 5) + 4) (a - 5) := by
      rw [show 2 * a - 1 - 5 = 2 * (a - 5) + 4 by omega,
        ← Nat.choose_symm (by omega : a - 1 ≤ 2 * (a - 5) + 4)]
      congr 1; omega
    rw [hsym, show 2 * a - 1 - 5 = 2 * (a - 5) + 4 by omega]; omega
  · -- (2, 1): 2a - 3 >= 3
    have h := choose_ge3_le_three_eighths (2 * a - 2 - 1) (a - 2) (by omega)
    omega
  · -- (2, 2): 2a - 4 >= 2 >= 1
    have h := choose_le_half_pow (a - 2) (a - 2) (by omega)
    rw [show (a - 2) + (a - 2) = 2 * a - 2 - 2 by omega] at h; omega
  · -- (2, 3): 2a - 5 >= 1
    have h := choose_le_half_pow (a - 2) (a - 3) (by omega)
    rw [show (a - 2) + (a - 3) = 2 * a - 2 - 3 by omega] at h; omega
  · -- (2, 4): diff = 2
    have h := choose_abs_diff_two_le_quarter (a - 2) (a - 4) (Or.inl (by omega))
    rw [show (a - 2) + (a - 4) = 2 * a - 2 - 4 by omega] at h; omega
  · -- (3, 1): diff = 2
    have h := choose_abs_diff_two_le_quarter (a - 3) (a - 1) (Or.inr (by omega))
    rw [show (a - 3) + (a - 1) = 2 * a - 3 - 1 by omega] at h; omega
  · -- (3, 2): 2a - 5 >= 1
    have h := choose_le_half_pow (a - 3) (a - 2) (by omega)
    rw [show (a - 3) + (a - 2) = 2 * a - 3 - 2 by omega] at h; omega
  · -- (3, 3): C(n, k) <= 2^n
    have h := Nat.choose_le_two_pow (2 * a - 3 - 3) (a - 3)
    omega
  · -- (4, 1): diff = 3
    have h := choose_abs_diff_three_le_21_128 (a - 4) (a - 1) (Or.inr (by omega))
    rw [show (a - 4) + (a - 1) = 2 * a - 4 - 1 by omega] at h; omega
  · -- (4, 2): diff = 2
    have h := choose_abs_diff_two_le_quarter (a - 4) (a - 2) (Or.inr (by omega))
    rw [show (a - 4) + (a - 2) = 2 * a - 4 - 2 by omega] at h; omega
  · -- (5, 1): diff = 4
    have h := choose_diff_four_le_eighth (a - 5)
    rw [show 2 * a - 5 - 1 = 2 * (a - 5) + 4 by omega]; omega

/-- 5-rule integer lower bound on `C(a + b, a) / C(a - ra + (b - rb), a - ra)`.
`diff` is `0` for `(1, 1)`, `1` for `(0, 1)` (`a = b + 1`), `-1` for `(1, 0)` (`b = a + 1`). -/
def fiveRuleLB (diff : ℤ) (ra rb : ℕ) (no21 : Bool) : ℕ :=
  if ra = 1 ∧ rb = 1 then 3
  else if ra = 2 ∧ rb = 1 then
    if diff = 1 then (if no21 then 5 else 3) else if diff = -1 then 8 else 6
  else if ra = 1 ∧ rb = 2 then
    if diff = -1 then (if no21 then 5 else 3) else if diff = 1 then 8 else 6
  else if diff = 0 then
    if ra + rb = 4 then 6 else 20
  else if ra + rb = 6 then 35
  else if ra + rb = 5 then
    if (ra = 3 ∧ rb = 2 ∧ diff = 1) ∨ (ra = 2 ∧ rb = 3 ∧ diff = -1) then 10 else 30
  else 10

private lemma choose_step_a (x y : ℕ) :
    (x + 1) * Nat.choose (x + y + 1) (x + 1) = (x + y + 1) * Nat.choose (x + y) x := by
  have h := Nat.add_one_mul_choose_eq (x + y) x
  linarith

private lemma choose_step_b (x y : ℕ) :
    (y + 1) * Nat.choose (x + y + 1) x = (x + y + 1) * Nat.choose (x + y) x := by
  have hsym1 : Nat.choose (x + y + 1) x = Nat.choose (x + y + 1) (y + 1) := by
    rw [← Nat.choose_symm (by omega : x ≤ x + y + 1)]; congr 1; omega
  have hsym2 : Nat.choose (x + y) x = Nat.choose (x + y) y := by
    rw [← Nat.choose_symm (by omega : x ≤ x + y)]; congr 1; omega
  rw [hsym1, hsym2]
  have h := Nat.add_one_mul_choose_eq (x + y) y
  linarith

/-- Helper for chaining rising-factorial identities without `nlinarith`. -/
private lemma mul_choose_chain {D₁ N₁ d₂ n₂ C₀ C₁ C₂ : ℕ}
    (h1 : D₁ * C₁ = N₁ * C₀) (h2 : d₂ * C₂ = n₂ * C₁) :
    (D₁ * d₂) * C₂ = (N₁ * n₂) * C₀ := by
  calc (D₁ * d₂) * C₂ = D₁ * (d₂ * C₂) := by ring
    _ = D₁ * (n₂ * C₁) := by rw [h2]
    _ = n₂ * (D₁ * C₁) := by ring
    _ = n₂ * (N₁ * C₀) := by rw [h1]
    _ = (N₁ * n₂) * C₀ := by ring

/-- Rising-factorial identity for stepping `(x, y) ↦ (x + ra, y + rb)`. -/
private lemma choose_step_11 (x y : ℕ) :
    (x + 1) * (y + 1) * Nat.choose (x + y + 2) (x + 1) =
      (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have ha := choose_step_a x y
  have hb := choose_step_b (x + 1) y
  rw [show x + 1 + y + 1 = x + y + 2 by omega, show x + 1 + y = x + y + 1 by omega] at hb
  have hc := mul_choose_chain ha hb
  linarith [hc]

private lemma choose_step_21 (x y : ℕ) :
    (x + 1) * (x + 2) * (y + 1) * Nat.choose (x + y + 3) (x + 2) =
      (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_11 x y
  have h2 := choose_step_a (x + 1) (y + 1)
  rw [show x + 1 + (y + 1) + 1 = x + y + 3 by omega,
    show x + 1 + (y + 1) = x + y + 2 by omega, show x + 1 + 1 = x + 2 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (y + 1) * Nat.choose (x + y + 3) (x + 2)
      = ((x + 1) * (y + 1) * (x + 2)) * Nat.choose (x + y + 3) (x + 2) := by ring
    _ = ((x + y + 2) * (x + y + 1) * (x + y + 3)) * Nat.choose (x + y) x := hc
    _ = (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_12 (x y : ℕ) :
    (x + 1) * (y + 1) * (y + 2) * Nat.choose (x + y + 3) (x + 1) =
      (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_11 x y
  have h2 := choose_step_b (x + 1) (y + 1)
  rw [show x + 1 + (y + 1) + 1 = x + y + 3 by omega,
    show x + 1 + (y + 1) = x + y + 2 by omega, show y + 1 + 1 = y + 2 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (y + 1) * (y + 2) * Nat.choose (x + y + 3) (x + 1)
      = ((x + 1) * (y + 1) * (y + 2)) * Nat.choose (x + y + 3) (x + 1) := by ring
    _ = ((x + y + 2) * (x + y + 1) * (x + y + 3)) * Nat.choose (x + y) x := hc
    _ = (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_22 (x y : ℕ) :
    (x + 1) * (x + 2) * (y + 1) * (y + 2) * Nat.choose (x + y + 4) (x + 2) =
      (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_21 x y
  have h2 := choose_step_b (x + 2) (y + 1)
  rw [show x + 2 + (y + 1) + 1 = x + y + 4 by omega,
    show x + 2 + (y + 1) = x + y + 3 by omega, show y + 1 + 1 = y + 2 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (y + 1) * (y + 2) * Nat.choose (x + y + 4) (x + 2)
      = ((x + 1) * (x + 2) * (y + 1) * (y + 2)) * Nat.choose (x + y + 4) (x + 2) := by ring
    _ = ((x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 4)) * Nat.choose (x + y) x := hc
    _ = (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_31 (x y : ℕ) :
    (x + 1) * (x + 2) * (x + 3) * (y + 1) * Nat.choose (x + y + 4) (x + 3) =
      (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_21 x y
  have h2 := choose_step_a (x + 2) (y + 1)
  rw [show x + 2 + (y + 1) + 1 = x + y + 4 by omega,
    show x + 2 + (y + 1) = x + y + 3 by omega, show x + 2 + 1 = x + 3 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (x + 3) * (y + 1) * Nat.choose (x + y + 4) (x + 3)
      = ((x + 1) * (x + 2) * (y + 1) * (x + 3)) * Nat.choose (x + y + 4) (x + 3) := by ring
    _ = ((x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 4)) * Nat.choose (x + y) x := hc
    _ = (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_13 (x y : ℕ) :
    (x + 1) * (y + 1) * (y + 2) * (y + 3) * Nat.choose (x + y + 4) (x + 1) =
      (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_12 x y
  have h2 := choose_step_b (x + 1) (y + 2)
  rw [show x + 1 + (y + 2) + 1 = x + y + 4 by omega,
    show x + 1 + (y + 2) = x + y + 3 by omega, show y + 2 + 1 = y + 3 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (y + 1) * (y + 2) * (y + 3) * Nat.choose (x + y + 4) (x + 1)
      = ((x + 1) * (y + 1) * (y + 2) * (y + 3)) * Nat.choose (x + y + 4) (x + 1) := by ring
    _ = ((x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 4)) * Nat.choose (x + y) x := hc
    _ = (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_32 (x y : ℕ) :
    (x + 1) * (x + 2) * (x + 3) * (y + 1) * (y + 2) * Nat.choose (x + y + 5) (x + 3) =
      (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_22 x y
  have h2 := choose_step_a (x + 2) (y + 2)
  rw [show x + 2 + (y + 2) + 1 = x + y + 5 by omega,
    show x + 2 + (y + 2) = x + y + 4 by omega, show x + 2 + 1 = x + 3 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (x + 3) * (y + 1) * (y + 2) * Nat.choose (x + y + 5) (x + 3)
      = ((x + 1) * (x + 2) * (y + 1) * (y + 2) * (x + 3)) * Nat.choose (x + y + 5) (x + 3) := by ring
    _ = ((x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 5)) * Nat.choose (x + y) x := hc
    _ = (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_23 (x y : ℕ) :
    (x + 1) * (x + 2) * (y + 1) * (y + 2) * (y + 3) * Nat.choose (x + y + 5) (x + 2) =
      (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_22 x y
  have h2 := choose_step_b (x + 2) (y + 2)
  rw [show x + 2 + (y + 2) + 1 = x + y + 5 by omega,
    show x + 2 + (y + 2) = x + y + 4 by omega, show y + 2 + 1 = y + 3 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (y + 1) * (y + 2) * (y + 3) * Nat.choose (x + y + 5) (x + 2)
      = ((x + 1) * (x + 2) * (y + 1) * (y + 2) * (y + 3)) * Nat.choose (x + y + 5) (x + 2) := by ring
    _ = ((x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 5)) * Nat.choose (x + y) x := hc
    _ = (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_41 (x y : ℕ) :
    (x + 1) * (x + 2) * (x + 3) * (x + 4) * (y + 1) * Nat.choose (x + y + 5) (x + 4) =
      (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_31 x y
  have h2 := choose_step_a (x + 3) (y + 1)
  rw [show x + 3 + (y + 1) + 1 = x + y + 5 by omega,
    show x + 3 + (y + 1) = x + y + 4 by omega, show x + 3 + 1 = x + 4 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (x + 3) * (x + 4) * (y + 1) * Nat.choose (x + y + 5) (x + 4)
      = ((x + 1) * (x + 2) * (x + 3) * (y + 1) * (x + 4)) * Nat.choose (x + y + 5) (x + 4) := by ring
    _ = ((x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 5)) * Nat.choose (x + y) x := hc
    _ = (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_14 (x y : ℕ) :
    (x + 1) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * Nat.choose (x + y + 5) (x + 1) =
      (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by
  have h1 := choose_step_13 x y
  have h2 := choose_step_b (x + 1) (y + 3)
  rw [show x + 1 + (y + 3) + 1 = x + y + 5 by omega,
    show x + 1 + (y + 3) = x + y + 4 by omega, show y + 3 + 1 = y + 4 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * Nat.choose (x + y + 5) (x + 1)
      = ((x + 1) * (y + 1) * (y + 2) * (y + 3) * (y + 4)) * Nat.choose (x + y + 5) (x + 1) := by ring
    _ = ((x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 5)) * Nat.choose (x + y) x := hc
    _ = (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * Nat.choose (x + y) x := by ring

private lemma choose_step_33 (x y : ℕ) :
    (x + 1) * (x + 2) * (x + 3) * (y + 1) * (y + 2) * (y + 3) * Nat.choose (x + y + 6) (x + 3) =
      (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
        Nat.choose (x + y) x := by
  have h1 := choose_step_32 x y
  have h2 := choose_step_b (x + 3) (y + 2)
  rw [show x + 3 + (y + 2) + 1 = x + y + 6 by omega,
    show x + 3 + (y + 2) = x + y + 5 by omega, show y + 2 + 1 = y + 3 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (x + 3) * (y + 1) * (y + 2) * (y + 3) * Nat.choose (x + y + 6) (x + 3)
      = ((x + 1) * (x + 2) * (x + 3) * (y + 1) * (y + 2) * (y + 3)) * Nat.choose (x + y + 6) (x + 3) := by ring
    _ = ((x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 6)) *
          Nat.choose (x + y) x := hc
    _ = (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
          Nat.choose (x + y) x := by ring

private lemma choose_step_42 (x y : ℕ) :
    (x + 1) * (x + 2) * (x + 3) * (x + 4) * (y + 1) * (y + 2) * Nat.choose (x + y + 6) (x + 4) =
      (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
        Nat.choose (x + y) x := by
  have h1 := choose_step_32 x y
  have h2 := choose_step_a (x + 3) (y + 2)
  rw [show x + 3 + (y + 2) + 1 = x + y + 6 by omega,
    show x + 3 + (y + 2) = x + y + 5 by omega, show x + 3 + 1 = x + 4 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (x + 3) * (x + 4) * (y + 1) * (y + 2) * Nat.choose (x + y + 6) (x + 4)
      = ((x + 1) * (x + 2) * (x + 3) * (y + 1) * (y + 2) * (x + 4)) * Nat.choose (x + y + 6) (x + 4) := by ring
    _ = ((x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 6)) *
          Nat.choose (x + y) x := hc
    _ = (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
          Nat.choose (x + y) x := by ring

private lemma choose_step_24 (x y : ℕ) :
    (x + 1) * (x + 2) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * Nat.choose (x + y + 6) (x + 2) =
      (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
        Nat.choose (x + y) x := by
  have h1 := choose_step_23 x y
  have h2 := choose_step_b (x + 2) (y + 3)
  rw [show x + 2 + (y + 3) + 1 = x + y + 6 by omega,
    show x + 2 + (y + 3) = x + y + 5 by omega, show y + 3 + 1 = y + 4 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * Nat.choose (x + y + 6) (x + 2)
      = ((x + 1) * (x + 2) * (y + 1) * (y + 2) * (y + 3) * (y + 4)) * Nat.choose (x + y + 6) (x + 2) := by ring
    _ = ((x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 6)) *
          Nat.choose (x + y) x := hc
    _ = (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
          Nat.choose (x + y) x := by ring

private lemma choose_step_51 (x y : ℕ) :
    (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (y + 1) * Nat.choose (x + y + 6) (x + 5) =
      (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
        Nat.choose (x + y) x := by
  have h1 := choose_step_41 x y
  have h2 := choose_step_a (x + 4) (y + 1)
  rw [show x + 4 + (y + 1) + 1 = x + y + 6 by omega,
    show x + 4 + (y + 1) = x + y + 5 by omega, show x + 4 + 1 = x + 5 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (x + 2) * (x + 3) * (x + 4) * (x + 5) * (y + 1) * Nat.choose (x + y + 6) (x + 5)
      = ((x + 1) * (x + 2) * (x + 3) * (x + 4) * (y + 1) * (x + 5)) * Nat.choose (x + y + 6) (x + 5) := by ring
    _ = ((x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 6)) *
          Nat.choose (x + y) x := hc
    _ = (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
          Nat.choose (x + y) x := by ring

private lemma choose_step_15 (x y : ℕ) :
    (x + 1) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * (y + 5) * Nat.choose (x + y + 6) (x + 1) =
      (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
        Nat.choose (x + y) x := by
  have h1 := choose_step_14 x y
  have h2 := choose_step_b (x + 1) (y + 4)
  rw [show x + 1 + (y + 4) + 1 = x + y + 6 by omega,
    show x + 1 + (y + 4) = x + y + 5 by omega, show y + 4 + 1 = y + 5 by omega] at h2
  have hc := mul_choose_chain h1 h2
  calc (x + 1) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * (y + 5) * Nat.choose (x + y + 6) (x + 1)
      = ((x + 1) * (y + 1) * (y + 2) * (y + 3) * (y + 4) * (y + 5)) * Nat.choose (x + y + 6) (x + 1) := by ring
    _ = ((x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) * (x + y + 6)) *
          Nat.choose (x + y) x := hc
    _ = (x + y + 6) * (x + y + 5) * (x + y + 4) * (x + y + 3) * (x + y + 2) * (x + y + 1) *
          Nat.choose (x + y) x := by ring

/-- Helper: from `D * C_big = N * C_small` and `L * D ≤ N` (with `D > 0`), deduce `L * C_small ≤ C_big`. -/
private lemma le_of_mul_choose_eq {D N L Cs Cb : ℕ}
    (hD : 0 < D) (heq : D * Cb = N * Cs) (hineq : L * D ≤ N) :
    L * Cs ≤ Cb := by
  have h1 : D * (L * Cs) ≤ D * Cb := by
    calc D * (L * Cs) = (L * D) * Cs := by ring
      _ ≤ N * Cs := Nat.mul_le_mul_right Cs hineq
      _ = D * Cb := heq.symm
  exact Nat.le_of_mul_le_mul_left h1 hD

/-- Proves `fiveRuleLB diff ra rb no21 * C(a_r + b_r, a_r) ≤ C(a + b, a)` for all valid
`(diff, ra, rb, no21)` and all `a, b` with `a - b = diff`. -/
lemma choose_ratio_ge_fiveRuleLB (diff : ℤ) (hdiff : diff = 1 ∨ diff = -1 ∨ diff = 0)
    (ra rb a b : ℕ) (no21 : Bool)
    (hra : 1 ≤ ra) (hrb : 1 ≤ rb) (hsum : ra + rb ≤ 6)
    (hara : ra ≤ a) (hbrb : rb ≤ b)
    (hab : (a : ℤ) - (b : ℤ) = diff)
    (hmin : 3 ≤ a + b)
    (hmin0 : diff = 0 → 4 ≤ a + b)
    (hno21_1 : no21 = true → diff = 1 → ra = 2 → rb = 1 → 5 ≤ a + b)
    (hno21_m1 : no21 = true → diff = -1 → ra = 1 → rb = 2 → 5 ≤ a + b) :
    fiveRuleLB diff ra rb no21 * Nat.choose ((a - ra) + (b - rb)) (a - ra) ≤
      Nat.choose (a + b) a := by
  obtain ⟨x, hax⟩ : ∃ x, a = x + ra := ⟨a - ra, by omega⟩
  obtain ⟨y, hby⟩ : ∃ y, b = y + rb := ⟨b - rb, by omega⟩
  rw [hax, hby, Nat.add_sub_cancel, Nat.add_sub_cancel,
    show x + ra + (y + rb) = x + y + (ra + rb) by omega]
  have hra5 : ra ≤ 5 := by omega
  have hrb5 : rb ≤ 5 := by omega
  rcases hdiff with rfl | rfl | rfl
  · -- diff = 1: x + ra = y + rb + 1
    interval_cases ra <;> interval_cases rb <;> try omega
    · -- (1, 1): x = y + 1, y >= 0, lb = 3
      have hy : x = y + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_11 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 2): x = y + 2, lb = 8
      have hx : x = y + 2 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_12 (y + 2) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 3): x = y + 3, lb = 10
      have hx : x = y + 3 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_13 (y + 3) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 4): x = y + 4, lb = 30
      have hx : x = y + 4 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_14 (y + 4) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 5): x = y + 5, lb = 35
      have hx : x = y + 5 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_15 (y + 5) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 1): x = y, lb = 5 (if no21, so y >= 1) or 3 (if !no21, y >= 0)
      have hx : x = y := by omega
      rw [hx]
      cases no21
      · exact le_of_mul_choose_eq (by positivity) (choose_step_21 y y)
          (by simp [fiveRuleLB]; ring_nf; omega)
      · obtain ⟨t, rfl⟩ : ∃ t, y = t + 1 := ⟨y - 1, by have := hno21_1 rfl rfl rfl rfl; omega⟩
        exact le_of_mul_choose_eq (by positivity) (choose_step_21 (t + 1) (t + 1))
          (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 2): x = y + 1, lb = 10
      have hx : x = y + 1 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_22 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 3): x = y + 2, lb = 30
      have hx : x = y + 2 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_23 (y + 2) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 4): x = y + 3, lb = 35
      have hx : x = y + 3 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_24 (y + 3) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 1): y = x + 1, lb = 10
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_31 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 2): x = y, lb = 10
      have hx : x = y := by omega
      rw [hx]
      exact le_of_mul_choose_eq (by positivity) (choose_step_32 y y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 3): x = y + 1, lb = 35
      have hx : x = y + 1 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_33 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (4, 1): y = x + 2, lb = 30
      have hy : y = x + 2 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_41 x (x + 2))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (4, 2): y = x + 1, lb = 35
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_42 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (5, 1): y = x + 3, lb = 35
      have hy : y = x + 3 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_51 x (x + 3))
        (by simp [fiveRuleLB]; ring_nf; omega)
  · -- diff = -1: y + rb = x + ra + 1
    interval_cases ra <;> interval_cases rb <;> try omega
    · -- (1, 1): y = x + 1, lb = 3
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_11 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 2): y = x, lb = 5 (if no21, x >= 1) or 3 (if !no21)
      have hy : y = x := by omega
      rw [hy]
      cases no21
      · exact le_of_mul_choose_eq (by positivity) (choose_step_12 x x)
          (by simp [fiveRuleLB]; ring_nf; omega)
      · obtain ⟨t, rfl⟩ : ∃ t, x = t + 1 := ⟨x - 1, by have := hno21_m1 rfl rfl rfl rfl; omega⟩
        exact le_of_mul_choose_eq (by positivity) (choose_step_12 (t + 1) (t + 1))
          (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 3): x = y + 1, lb = 10
      have hx : x = y + 1 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_13 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 4): x = y + 2, lb = 30
      have hx : x = y + 2 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_14 (y + 2) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 5): x = y + 3, lb = 35
      have hx : x = y + 3 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_15 (y + 3) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 1): y = x + 2, lb = 8
      have hy : y = x + 2 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_21 x (x + 2))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 2): y = x + 1, lb = 10
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_22 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 3): y = x, lb = 10
      have hy : y = x := by omega
      rw [hy]
      exact le_of_mul_choose_eq (by positivity) (choose_step_23 x x)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 4): x = y + 1, lb = 35
      have hx : x = y + 1 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_24 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 1): y = x + 3, lb = 10
      have hy : y = x + 3 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_31 x (x + 3))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 2): y = x + 2, lb = 30
      have hy : y = x + 2 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_32 x (x + 2))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 3): y = x + 1, lb = 35
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_33 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (4, 1): y = x + 4, lb = 30
      have hy : y = x + 4 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_41 x (x + 4))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (4, 2): y = x + 3, lb = 35
      have hy : y = x + 3 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_42 x (x + 3))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (5, 1): y = x + 5, lb = 35
      have hy : y = x + 5 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_51 x (x + 5))
        (by simp [fiveRuleLB]; ring_nf; omega)
  · -- diff = 0: x + ra = y + rb, a + b >= 4
    have h4 : 4 ≤ x + ra + (y + rb) := by have := hmin0 rfl; omega
    interval_cases ra <;> interval_cases rb <;> try omega
    · -- (1, 1): x = y >= 1, lb = 3
      have hxy : x = y := by omega
      obtain ⟨t, rfl⟩ : ∃ t, y = t + 1 := ⟨y - 1, by omega⟩
      subst hxy
      exact le_of_mul_choose_eq (by positivity) (choose_step_11 (t + 1) (t + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 2): x = y + 1, lb = 6
      have hx : x = y + 1 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_12 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 3): x = y + 2, lb = 6
      have hx : x = y + 2 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_13 (y + 2) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 4): x = y + 3, lb = 20
      have hx : x = y + 3 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_14 (y + 3) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (1, 5): x = y + 4, lb = 20
      have hx : x = y + 4 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_15 (y + 4) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 1): y = x + 1, lb = 6
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_21 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 2): x = y, lb = 6
      have hx : x = y := by omega
      rw [hx]
      exact le_of_mul_choose_eq (by positivity) (choose_step_22 y y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 3): x = y + 1, lb = 20
      have hx : x = y + 1 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_23 (y + 1) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (2, 4): x = y + 2, lb = 20
      have hx : x = y + 2 := by omega
      subst hx
      exact le_of_mul_choose_eq (by positivity) (choose_step_24 (y + 2) y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 1): y = x + 2, lb = 6
      have hy : y = x + 2 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_31 x (x + 2))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 2): y = x + 1, lb = 20
      have hy : y = x + 1 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_32 x (x + 1))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (3, 3): x = y, lb = 20
      have hxy : x = y := by omega
      rw [hxy]
      exact le_of_mul_choose_eq (by positivity) (choose_step_33 y y)
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (4, 1): y = x + 3, lb = 20
      have hy : y = x + 3 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_41 x (x + 3))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (4, 2): y = x + 2, lb = 20
      have hy : y = x + 2 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_42 x (x + 2))
        (by simp [fiveRuleLB]; ring_nf; omega)
    · -- (5, 1): y = x + 4, lb = 20
      have hy : y = x + 4 := by omega
      subst hy
      exact le_of_mul_choose_eq (by positivity) (choose_step_51 x (x + 4))
        (by simp [fiveRuleLB]; ring_nf; omega)

end NoSwapAndBinom

section FinCerts

/-- Popcount of a 6-bit mask. -/
def popc6 (x : ℕ) : ℕ :=
  (x &&& 1) + ((x >>> 1) &&& 1) + ((x >>> 2) &&& 1) +
  ((x >>> 3) &&& 1) + ((x >>> 4) &&& 1) + ((x >>> 5) &&& 1)

def submask (a x : ℕ) : Bool := (a &&& x) == a
def disjmask (a b : ℕ) : Bool := (a &&& b) == 0
def interNE (a b : ℕ) : Bool := (a &&& b) != 0

def crossMask (p q : ℕ × ℕ) : Bool := interNE p.1 q.2 && interNE q.1 p.2

/-- True iff `p` and `q` do NOT differ by a single-element swap. -/
def noSwapMask (p q : ℕ × ℕ) : Bool :=
  let a1 := p.1 &&& (63 - q.1)
  let b2 := q.2 &&& (63 - p.2)
  let a2 := q.1 &&& (63 - p.1)
  let b1 := p.2 &&& (63 - q.2)
  !(popc6 a1 == 1 && a1 == b2 && popc6 a2 == 1 && a2 == b1)

/-- Minimum hitting-set size (`1, 2, 3`) of a list of at most 3 nonempty masks inside `avail`. -/
def minHitSize (ms : List ℕ) (avail : ℕ) : ℕ :=
  match ms with
  | [] => 1
  | [m1] => if interNE m1 avail then 1 else 7
  | [m1, m2] =>
    let a1 := m1 &&& avail; let a2 := m2 &&& avail
    if a1 == 0 || a2 == 0 then 7
    else if (a1 &&& a2) != 0 then 1 else 2
  | [m1, m2, m3] =>
    let a1 := m1 &&& avail; let a2 := m2 &&& avail; let a3 := m3 &&& avail
    if a1 == 0 || a2 == 0 || a3 == 0 then 7
    else if (a1 &&& a2 &&& a3) != 0 then 1
    else if (a1 &&& a2) != 0 || (a1 &&& a3) != 0 || (a2 &&& a3) != 0 then 2
    else 3
  | _ => 7

/-- Fast exact `R(x)` for a state mask `x < 2^u` conditioned on `P0` (`|P0| ≤ 3`). -/
def stateRMask (u : ℕ) (P0 : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  let full := (1 <<< u) - 1
  let z := full - x
  if P0.any (fun p => submask p.1 x && disjmask p.2 x) then 0
  else
    let raMin := minHitSize (P0.map Prod.snd) x
    let rbMin := minHitSize (P0.map Prod.fst) z
    let o := popc6 x
    let zc := u - o
    if raMin > o || rbMin > zc then 0
    else
      (List.range (o + 1)).foldl (fun acc ra =>
        if ra < raMin then acc
        else (List.range (zc + 1)).foldl (fun acc2 rb =>
          if rb < rbMin then acc2 else max acc2 (rate512UB ra rb)) acc) 0

/-- Exact `R(x)` for `k = 1` Subcase 1b (uniform `480` on surviving states). -/
def stateRMaskUnif (u : ℕ) (P0 : List (ℕ × ℕ)) (val : ℕ) (x : ℕ) : ℕ :=
  let full := (1 <<< u) - 1
  let z := full - x
  if P0.any (fun p => submask p.1 x && disjmask p.2 x) then 0
  else if P0.any (fun p => disjmask p.1 z || disjmask p.2 x) then 0
  else val

/-- Precomputed `R` values as a list of `(x, R(x))` pairs for all `x < 2^u` with `R(x) > 0`. -/
def buildRTable (u : ℕ) (Rfn : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range (1 <<< u)).filterMap fun x =>
    let v := Rfn x
    if v == 0 then none else some (x, v)

/-- Sum of `R(x)` over all states `x` in `Rtab` consistent with `(a_in, b_in)`. -/
def sumHitRTab (Rtab : List (ℕ × ℕ)) (a_in b_in : ℕ) : ℕ :=
  Rtab.foldl (fun acc xr =>
    if submask a_in xr.1 && disjmask b_in xr.1 then acc + xr.2 else acc) 0

/-- Check all valid `(a_in, b_in)` cross-intersecting `P0` on `u` bits against `(c01Req, c10Req, c11Req)`. -/
def checkAllInPairsTab (u : ℕ) (P0 : List (ℕ × ℕ)) (Rtab : List (ℕ × ℕ)) (no21 : Bool)
    (c01Req c10Req c11Req : ℕ) : Bool :=
  let lim := 1 <<< u
  let validA := (List.range lim).filter fun a_in =>
    a_in != 0 && P0.all (fun p => interNE p.2 a_in)
  let validB := (List.range lim).filter fun b_in =>
    b_in != 0 && P0.all (fun p => interNE p.1 b_in)
  validA.all fun a_in =>
    let ra := popc6 a_in
    validB.all fun b_in =>
      if !disjmask a_in b_in then true
      else
        let rb := popc6 b_in
        let sR := sumHitRTab Rtab a_in b_in
        fiveRuleLB 1 ra rb no21 * sR >= c01Req &&
        fiveRuleLB (-1) ra rb no21 * sR >= c10Req &&
        fiveRuleLB 0 ra rb false * sR >= c11Req

/-- All `(2, 2)` masks on `u` bits. -/
def all22Masks (u : ℕ) : List (ℕ × ℕ) :=
  let lim := 1 <<< u
  (List.range lim).flatMap fun a =>
    if popc6 a != 2 then []
    else (List.range lim).filterMap fun b =>
      if popc6 b == 2 && disjmask a b then some (a, b) else none

/-- Standard first `(2, 2)` pair: `A_1 = {0, 1}` (mask 3), `B_1 = {2, 3}` (mask 12). -/
def p1Mask : ℕ × ℕ := (3, 12)

/-- Certificate for `k = 1`, Subcase 1a (no `(2,1)` in `(0,1)` and no `(1,2)` in `(1,0)` inside `U`). -/
def certK1a : Bool :=
  let Rtab := buildRTable 4 (stateRMask 4 [p1Mask])
  let totR := Rtab.foldl (fun acc xr => acc + xr.2) 0
  512 + totR <= 160 * 16 &&
  checkAllInPairsTab 4 [p1Mask] Rtab true (101 * 16) (101 * 16) (10 * 16)

/-- Certificate for `k = 1`, Subcase 1b: any `(2, 1)` or `(1, 2)` pair `q` inside `U = {0,1,2,3}`
cross-intersecting `p1Mask`. -/
def certK1b : Bool :=
  (List.range 16).all fun a =>
    (List.range 16).all fun b =>
      if !disjmask a b || !((popc6 a == 2 && popc6 b == 1) || (popc6 a == 1 && popc6 b == 2))
        || !crossMask p1Mask (a, b) then true
      else
        let Rtab := buildRTable 4 (stateRMaskUnif 4 [p1Mask, (a, b)] 480)
        let totR := Rtab.foldl (fun acc xr => acc + xr.2) 0
        3 * (512 + totR) + 101 * 16 <= 3 * 160 * 16 &&
        checkAllInPairsTab 4 [p1Mask, (a, b)] Rtab false (101 * 16) (101 * 16) (10 * 16)

/-- Certificate for `k = 2` on exact union size `u ∈ {4, 5, 6}`:
every No-Swap cross-intersecting `(2, 2)` pair `p2` with union `= {0..u-1}` passes either
directly or via `1/2` per-state + `1/2` global blend. -/
def certK2For (u : ℕ) : Bool :=
  let full := (1 <<< u) - 1
  let lim := 1 <<< u
  let covContrib := 512 * 2 * (1 <<< (u - 4))
  (all22Masks u).all fun p2 =>
    if p2 == p1Mask || (15 ||| p2.1 ||| p2.2) != full
      || !crossMask p1Mask p2 || !noSwapMask p1Mask p2 then true
    else
      let Rtab := buildRTable u (stateRMask u [p1Mask, p2])
      let totR := Rtab.foldl (fun acc xr => acc + xr.2) 0
      let rhs := covContrib + totR
      (rhs <= 160 * lim && checkAllInPairsTab u [p1Mask, p2] Rtab false (101 * lim) (101 * lim) (10 * lim)) ||
      (3 * rhs <= 448 * lim && checkAllInPairsTab u [p1Mask, p2] Rtab false (42 * lim) (42 * lim) 0)

def certK2 : Bool := certK2For 4 && certK2For 5 && certK2For 6

/-- Certificate for `k = 3` on exact union size `u ∈ {4, 5, 6}`:
every No-Swap cross-intersecting `(2, 2)` triple `(p1, p2, p3)` with union `= {0..u-1}`
passes directly (zero blend needed). -/
def certK3For (u : ℕ) : Bool :=
  let full := (1 <<< u) - 1
  let lim := 1 <<< u
  let covContrib := 512 * 3 * (1 <<< (u - 4))
  let cands := (all22Masks u).filter fun p => p != p1Mask && crossMask p1Mask p && noSwapMask p1Mask p
  cands.all fun p2 =>
    cands.all fun p3 =>
      if p2.1 > p3.1 || (p2.1 == p3.1 && p2.2 >= p3.2) then true
      else if (15 ||| p2.1 ||| p2.2 ||| p3.1 ||| p3.2) != full then true
      else if !crossMask p2 p3 || !noSwapMask p2 p3 then true
      else
        let Rtab := buildRTable u (stateRMask u [p1Mask, p2, p3])
        let totR := Rtab.foldl (fun acc xr => acc + xr.2) 0
        let rhs := covContrib + totR
        (rhs <= 160 * lim &&
          checkAllInPairsTab u [p1Mask, p2, p3] Rtab false (101 * lim) (101 * lim) (10 * lim)) ||
        (rhs <= 144 * lim &&
          checkAllInPairsTab u [p1Mask, p2, p3] Rtab false (42 * lim) (42 * lim) 0)

def certK3 : Bool := certK3For 4 && certK3For 5 && certK3For 6

theorem certK1a_true : certK1a = true := by decide
theorem certK1b_true : certK1b = true := by decide
theorem certK2_true : certK2 = true := by decide
theorem certK3_true : certK3 = true := by decide

end FinCerts

section BitmaskBridge

/-- Bitmask of `S ∩ (univ.map f)` via `f : Fin u ↪ Fin m`. -/
def maskOf {u m : ℕ} (f : Fin u ↪ Fin m) (S : Finset (Fin m)) : ℕ :=
  ∑ k : Fin u, if f k ∈ S then 2 ^ (k : ℕ) else 0

/-- Subset of `univ.map f` corresponding to bitmask `x`. -/
def setOfMask {u m : ℕ} (f : Fin u ↪ Fin m) (x : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun k : Fin u => ((x >>> (k : ℕ)) &&& 1) = 1).map f

private lemma sum_two_pow_fin (n : ℕ) : ∑ k : Fin n, 2 ^ (k : ℕ) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ r ihr =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ihr, pow_succ]
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    omega

private lemma testBit_add_two_pow_of_lt {a n j : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit j = if j = n then true else a.testBit j := by
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hjn : j = n
  · subst hjn
    simp only [↓reduceIte, decide_eq_true_eq]
    rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha]
  · simp only [hjn, ↓reduceIte]
    by_cases hlt : j < n
    · have hpow : 2 ^ n = 2 ^ j * (2 * 2 ^ (n - j - 1)) := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      have hdiv : (a + 2 ^ n) / 2 ^ j = a / 2 ^ j + 2 * 2 ^ (n - j - 1) := by
        rw [hpow, mul_comm (2 ^ j), Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
      rw [hdiv, Nat.add_mul_mod_self_left]
    · have hgt : n + 1 ≤ j := by omega
      have h2j : 2 ^ (n + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hgt
      have hlt1 : a + 2 ^ n < 2 ^ j := by rw [pow_succ] at h2j; omega
      have hlt2 : a < 2 ^ j := by omega
      rw [Nat.div_eq_of_lt hlt1, Nat.div_eq_of_lt hlt2]

private lemma testBit_maskOf {u m : ℕ} (f : Fin u ↪ Fin m) (S : Finset (Fin m)) (j : ℕ) :
    (maskOf f S).testBit j = if h : j < u then decide (f ⟨j, h⟩ ∈ S) else false := by
  unfold maskOf
  induction u with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hlt : ∑ k : Fin n, (if f k.castSucc ∈ S then 2 ^ (k : ℕ) else 0) < 2 ^ n := by
      calc ∑ k : Fin n, (if f k.castSucc ∈ S then 2 ^ (k : ℕ) else 0)
          ≤ ∑ k : Fin n, 2 ^ (k : ℕ) :=
            Finset.sum_le_sum fun k _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
        _ = 2 ^ n - 1 := sum_two_pow_fin n
        _ < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) (by decide)
    let f' : Fin n ↪ Fin m := ⟨fun k => f k.castSucc, f.injective.comp (Fin.castSucc_injective n)⟩
    by_cases hmem : f (Fin.last n) ∈ S
    · simp only [hmem, ↓reduceIte, testBit_add_two_pow_of_lt hlt]
      by_cases hjn : j = n
      · subst hjn
        simp only [↓reduceIte, Nat.lt_add_one, ↓reduceDIte]
        exact (decide_eq_true hmem).symm
      · simp only [hjn, ↓reduceIte]
        have ih' := ih f'
        change (∑ k : Fin n, if f k.castSucc ∈ S then 2 ^ (k : ℕ) else 0).testBit j = _ at ih'
        rw [ih']
        by_cases hltj : j < n
        · have hlt2 : j < n + 1 := by omega
          simp [hltj, hlt2, f']
        · have hnot : ¬ (j < n + 1) := by omega
          simp [hltj, hnot]
    · simp only [hmem, ↓reduceIte, add_zero]
      have ih' := ih f'
      change (∑ k : Fin n, if f k.castSucc ∈ S then 2 ^ (k : ℕ) else 0).testBit j = _ at ih'
      rw [ih']
      by_cases hjn : j = n
      · subst hjn
        simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.lt_add_one]
        exact (decide_eq_false hmem).symm
      · by_cases hltj : j < n
        · have hlt2 : j < n + 1 := by omega
          simp [hltj, hlt2, f']
        · have hnot : ¬ (j < n + 1) := by omega
          simp [hltj, hnot]

private lemma maskOf_lt_two_pow {u m : ℕ} (f : Fin u ↪ Fin m) (S : Finset (Fin m)) :
    maskOf f S < 2 ^ u := by
  unfold maskOf
  calc ∑ k : Fin u, (if f k ∈ S then 2 ^ (k : ℕ) else 0)
      ≤ ∑ k : Fin u, 2 ^ (k : ℕ) :=
        Finset.sum_le_sum fun k _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
    _ = 2 ^ u - 1 := sum_two_pow_fin u
    _ < 2 ^ u := Nat.sub_lt (Nat.two_pow_pos u) (by decide)

private lemma maskOf_setOfMask {u m : ℕ} (f : Fin u ↪ Fin m) {x : ℕ} (hx : x < 2 ^ u) :
    maskOf f (setOfMask f x) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_maskOf]
  by_cases hj : j < u
  · simp only [hj, ↓reduceDIte, setOfMask, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
      true_and]
    have hiff : (∃ a : Fin u, ((x >>> (a : ℕ)) &&& 1) = 1 ∧ f a = f ⟨j, hj⟩) ↔
        x.testBit j = true := by
      constructor
      · rintro ⟨a, ha, hfa⟩
        have hEq : a = ⟨j, hj⟩ := f.injective hfa
        subst hEq
        simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using ha
      · intro ht
        refine ⟨⟨j, hj⟩, ?_, rfl⟩
        simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using ht
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact hiff
  · simp only [hj, ↓reduceDIte]
    exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private lemma setOfMask_maskOf {u m : ℕ} (f : Fin u ↪ Fin m) {S : Finset (Fin m)}
    (hS : S ⊆ Finset.univ.map f) :
    setOfMask f (maskOf f S) = S := by
  ext z
  simp only [setOfMask, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have htb : (maskOf f S).testBit k = true := by
      simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using hk
    rw [testBit_maskOf] at htb
    simpa [k.isLt] using htb
  · intro hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp (hS hz)
    refine ⟨k, ?_, rfl⟩
    have htb : (maskOf f S).testBit k = true := by
      rw [testBit_maskOf]; simpa [k.isLt] using hz
    simpa [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using htb

private lemma setOfMask_mem_powerset {u m : ℕ} (f : Fin u ↪ Fin m) (x : ℕ) :
    setOfMask f x ∈ (Finset.univ.map f).powerset := by
  rw [Finset.mem_powerset]
  intro z hz
  obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩

private lemma popc6_maskOf {u m : ℕ} (hu : u ≤ 6) (f : Fin u ↪ Fin m) (S : Finset (Fin m)) :
    popc6 (maskOf f S) = (S ∩ Finset.univ.map f).card := by
  have hbit : ∀ j < 6, ((maskOf f S >>> j) &&& 1) = if h : j < u then (if f ⟨j, h⟩ ∈ S then 1 else 0) else 0 := by
    intro j _
    have htb := testBit_maskOf f S j
    have hmod : ((maskOf f S >>> j) &&& 1) = if (maskOf f S).testBit j then 1 else 0 := by
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
      split_ifs <;> omega
    rw [hmod, htb]
    split_ifs <;> simp_all
  have hpop : popc6 (maskOf f S) = ∑ k : Fin u, if f k ∈ S then 1 else 0 := by
    unfold popc6
    have h0 := hbit 0 (by omega)
    simp only [Nat.shiftRight_zero] at h0
    rw [h0, hbit 1 (by omega), hbit 2 (by omega),
        hbit 3 (by omega), hbit 4 (by omega), hbit 5 (by omega)]
    have hsum6 : ∀ u' (hu' : u' ≤ 6) (P : Fin u' → Prop) [DecidablePred P],
        ((if h : 0 < u' then if P ⟨0, h⟩ then 1 else 0 else 0) +
         (if h : 1 < u' then if P ⟨1, h⟩ then 1 else 0 else 0) +
         (if h : 2 < u' then if P ⟨2, h⟩ then 1 else 0 else 0) +
         (if h : 3 < u' then if P ⟨3, h⟩ then 1 else 0 else 0) +
         (if h : 4 < u' then if P ⟨4, h⟩ then 1 else 0 else 0) +
         (if h : 5 < u' then if P ⟨5, h⟩ then 1 else 0 else 0)) =
        ∑ k : Fin u', if P k then 1 else 0 := by
      intro u' hu' P _
      interval_cases u' <;>
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue] <;>
        norm_num <;> omega
    exact hsum6 u hu (fun k => f k ∈ S)
  rw [hpop]
  have hcard : (S ∩ Finset.univ.map f).card = (Finset.univ.filter fun k : Fin u => f k ∈ S).card := by
    refine Finset.card_bij (fun z _ => (Finset.mem_map.mp (Finset.mem_inter.mp ‹_›).2).choose) ?_ ?_ ?_
    · intro z hz
      have hspec := (Finset.mem_map.mp (Finset.mem_inter.mp hz).2).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ (Finset.mem_inter.mp hz).1⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := (Finset.mem_map.mp (Finset.mem_inter.mp hz₁).2).choose_spec.2
      have h2 := (Finset.mem_map.mp (Finset.mem_inter.mp hz₂).2).choose_spec.2
      rw [← h1, ← h2, heq]
    · intro k hk
      refine ⟨f k, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2,
        Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩, ?_⟩
      apply f.injective
      exact (Finset.mem_map.mp (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hk).2,
        Finset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩⟩ |> Finset.mem_inter.mp |>.2)).choose_spec.2
  rw [hcard, Finset.card_filter]

private lemma submask_maskOf_iff {u m : ℕ} (f : Fin u ↪ Fin m) (A B : Finset (Fin m)) :
    submask (maskOf f A) (maskOf f B) = true ↔ A ∩ Finset.univ.map f ⊆ B ∩ Finset.univ.map f := by
  unfold submask
  rw [beq_iff_eq]
  constructor
  · intro heq z hz
    obtain ⟨hzA, hzU⟩ := Finset.mem_inter.mp hz
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hzU
    have htb := congrArg (fun n => n.testBit k) heq
    rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf] at htb
    simp only [k.isLt, ↓reduceDIte, hzA, decide_true] at htb
    exact Finset.mem_inter.mpr ⟨of_decide_eq_true htb, hzU⟩
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf]
    by_cases hj : j < u
    · simp only [hj, ↓reduceDIte]
      by_cases hA : f ⟨j, hj⟩ ∈ A
      · have hB : f ⟨j, hj⟩ ∈ B := (Finset.mem_inter.mp (hsub (Finset.mem_inter.mpr
          ⟨hA, Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩⟩))).1
        simp [hA, hB]
      · simp [hA]
    · simp [hj]

private lemma disjmask_maskOf_iff {u m : ℕ} (f : Fin u ↪ Fin m) (A B : Finset (Fin m)) :
    disjmask (maskOf f A) (maskOf f B) = true ↔ Disjoint (A ∩ Finset.univ.map f) (B ∩ Finset.univ.map f) := by
  unfold disjmask
  rw [beq_iff_eq, Finset.disjoint_left]
  constructor
  · intro heq z hzA hzB
    obtain ⟨hA, hzU⟩ := Finset.mem_inter.mp hzA
    have hB := (Finset.mem_inter.mp hzB).1
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hzU
    have htb := congrArg (fun n => n.testBit k) heq
    rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, Nat.zero_testBit] at htb
    simp [k.isLt, hA, hB] at htb
  · intro hdisj
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf, Nat.zero_testBit]
    by_cases hj : j < u
    · simp only [hj, ↓reduceDIte]
      by_cases hA : f ⟨j, hj⟩ ∈ A
      · have hB : f ⟨j, hj⟩ ∉ B := fun hB =>
          hdisj (Finset.mem_inter.mpr ⟨hA, Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩⟩)
                (Finset.mem_inter.mpr ⟨hB, Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩⟩)
        simp [hA, hB]
      · simp [hA]
    · simp [hj]

private lemma interNE_maskOf_iff {u m : ℕ} (f : Fin u ↪ Fin m) (A B : Finset (Fin m)) :
    interNE (maskOf f A) (maskOf f B) = true ↔
      ((A ∩ Finset.univ.map f) ∩ (B ∩ Finset.univ.map f)).Nonempty := by
  unfold interNE
  have h1 : ((maskOf f A &&& maskOf f B) != 0) = true ↔ ¬ (disjmask (maskOf f A) (maskOf f B) = true) := by
    simp [disjmask]
  rw [h1, disjmask_maskOf_iff, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨z, hz1, hz2⟩; exact ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
  · rintro ⟨z, hz⟩; exact ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩

private lemma list_map_range_sum (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ x ∈ Finset.range n, g x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma foldl_sumHitRTab_eq {u : ℕ} (Rfn : ℕ → ℕ) (a_in b_in : ℕ) :
    sumHitRTab (buildRTable u Rfn) a_in b_in =
      ∑ x ∈ (Finset.range (1 <<< u)).filter (fun x => submask a_in x && disjmask b_in x), Rfn x := by
  unfold sumHitRTab buildRTable
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (l.filterMap fun x => let v := Rfn x; if v == 0 then none else some (x, v)).foldl
        (fun a xr => if submask a_in xr.1 && disjmask b_in xr.1 then a + xr.2 else a) acc =
      acc + (l.map fun x => if submask a_in x && disjmask b_in x then Rfn x else 0).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hv : Rfn x = 0
      · simp only [hv, beq_self_eq_true, ↓reduceIte, ih]; split_ifs <;> omega
      · have hbeq : (Rfn x == 0) = false := beq_false_of_ne hv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, ih]
        split_ifs <;> omega
  rw [hgen (List.range (1 <<< u)) 0, zero_add, Finset.sum_filter, list_map_range_sum]

private lemma foldl_totR_eq {u : ℕ} (Rfn : ℕ → ℕ) :
    (buildRTable u Rfn).foldl (fun acc xr => acc + xr.2) 0 =
      ∑ x ∈ Finset.range (1 <<< u), Rfn x := by
  unfold buildRTable
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (l.filterMap fun x => let v := Rfn x; if v == 0 then none else some (x, v)).foldl
        (fun a xr => a + xr.2) acc =
      acc + (l.map Rfn).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
      by_cases hv : Rfn x = 0
      · simp only [hv, beq_self_eq_true, ↓reduceIte, ih]; omega
      · have hbeq : (Rfn x == 0) = false := beq_false_of_ne hv
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, ih]; omega
  rw [hgen (List.range (1 <<< u)) 0, zero_add, list_map_range_sum]

private lemma sum_powerset_R_eq_range {u m : ℕ} (f : Fin u ↪ Fin m) (Rfn : ℕ → ℕ)
    (A B : Finset (Fin m)) :
    ∑ S_U ∈ (Finset.univ.map f).powerset.filter
        (fun S_U => A ∩ Finset.univ.map f ⊆ S_U ∧ Disjoint (B ∩ Finset.univ.map f) S_U),
      (Rfn (maskOf f S_U) : ℝ) =
    (∑ x ∈ (Finset.range (1 <<< u)).filter
        (fun x => submask (maskOf f A) x && disjmask (maskOf f B) x), Rfn x : ℕ) := by
  push_cast
  refine Finset.sum_bij (fun S_U _ => maskOf f S_U) ?_ ?_ ?_ ?_
  · intro S_U hS
    have hS' := Finset.mem_filter.mp hS
    have hSU : S_U ⊆ Finset.univ.map f := Finset.mem_powerset.mp hS'.1
    have hSinter : S_U ∩ Finset.univ.map f = S_U := Finset.inter_eq_left.mpr hSU
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f S_U), ?_⟩
    rw [Bool.and_eq_true, submask_maskOf_iff, disjmask_maskOf_iff, hSinter]
    exact hS'.2
  · intro S₁ hS₁ S₂ hS₂ heq
    have h1 := setOfMask_maskOf f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1)
    have h2 := setOfMask_maskOf f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1)
    rw [← h1, ← h2, heq]
  · intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hxlt : x < 2 ^ u := by simpa [Nat.shiftLeft_eq] using Finset.mem_range.mp hx'.1
    have hmx : maskOf f (setOfMask f x) = x := maskOf_setOfMask f hxlt
    have hSinter : setOfMask f x ∩ Finset.univ.map f = setOfMask f x :=
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (setOfMask_mem_powerset f x))
    refine ⟨setOfMask f x, Finset.mem_filter.mpr ⟨setOfMask_mem_powerset f x, ?_⟩, hmx⟩
    have hcond := hx'.2
    rw [← hmx, Bool.and_eq_true, submask_maskOf_iff, disjmask_maskOf_iff, hSinter] at hcond
    exact hcond
  · intro _ _; rfl

private lemma sum_powerset_R_all_eq_range {u m : ℕ} (f : Fin u ↪ Fin m) (Rfn : ℕ → ℕ) :
    ∑ S_U ∈ (Finset.univ.map f).powerset, (Rfn (maskOf f S_U) : ℝ) =
      (∑ x ∈ Finset.range (1 <<< u), Rfn x : ℕ) := by
  push_cast
  refine Finset.sum_bij (fun S_U _ => maskOf f S_U) ?_ ?_ ?_ ?_
  · intro S_U _
    exact Finset.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f S_U)
  · intro S₁ hS₁ S₂ hS₂ heq
    rw [← setOfMask_maskOf f (Finset.mem_powerset.mp hS₁),
        ← setOfMask_maskOf f (Finset.mem_powerset.mp hS₂), heq]
  · intro x hx
    have hxlt : x < 2 ^ u := by simpa [Nat.shiftLeft_eq] using Finset.mem_range.mp hx
    exact ⟨setOfMask f x, setOfMask_mem_powerset f x, maskOf_setOfMask f hxlt⟩
  · intro _ _; rfl

end BitmaskBridge

section BridgeAndB00

/-- Every 2-pair No-Swap cross-intersecting `(2, 2)` family has union `≤ 6`, and every 3-pair
No-Swap cross-intersecting `(2, 2)` family ALSO has union `≤ 6`! -/
private lemma two_22_union_le_six {α : Type*} [DecidableEq α]
    {A₁ B₁ A₂ B₂ : Finset α}
    (hA₁ : A₁.card = 2) (hB₁ : B₁.card = 2) (hA₂ : A₂.card = 2) (hB₂ : B₂.card = 2)
    (hD₁ : Disjoint A₁ B₁) (hD₂ : Disjoint A₂ B₂)
    (h12 : (A₁ ∩ B₂).Nonempty) (h21 : (A₂ ∩ B₁).Nonempty) :
    (A₁ ∪ B₁ ∪ (A₂ ∪ B₂)).card ≤ 6 := by
  have hdisj_inter : Disjoint (A₁ ∩ B₂) (A₂ ∩ B₁) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 =>
      Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp hz1).1 (Finset.mem_inter.mp hz2).2
  have hsub : (A₁ ∩ B₂) ∪ (A₂ ∩ B₁) ⊆ (A₁ ∪ B₁) ∩ (A₂ ∪ B₂) := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h).1,
        Finset.mem_union_right _ (Finset.mem_inter.mp h).2⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h).2,
        Finset.mem_union_left _ (Finset.mem_inter.mp h).1⟩
  have hinter_ge2 : 2 ≤ ((A₁ ∪ B₁) ∩ (A₂ ∪ B₂)).card := by
    have h1 : 1 ≤ (A₁ ∩ B₂).card := Finset.card_pos.mpr h12
    have h2 : 1 ≤ (A₂ ∩ B₁).card := Finset.card_pos.mpr h21
    calc 2 ≤ (A₁ ∩ B₂).card + (A₂ ∩ B₁).card := by omega
      _ = ((A₁ ∩ B₂) ∪ (A₂ ∩ B₁)).card := (Finset.card_union_of_disjoint hdisj_inter).symm
      _ ≤ ((A₁ ∪ B₁) ∩ (A₂ ∪ B₂)).card := Finset.card_le_card hsub
  have hu1 : (A₁ ∪ B₁).card = 4 := by rw [Finset.card_union_of_disjoint hD₁, hA₁, hB₁]
  have hu2 : (A₂ ∪ B₂).card = 4 := by rw [Finset.card_union_of_disjoint hD₂, hA₂, hB₂]
  have hcard := Finset.card_union_add_card_inter (A₁ ∪ B₁) (A₂ ∪ B₂)
  omega

private lemma three_noswap_22_union_le_six {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (g : Fin (m + 1) → G)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) (i : Fin m)
    {p₁ p₂ p₃ : Finset (Fin m) × Finset (Fin m)}
    (hp₁ : p₁ ∈ GridPairs g i 0 0) (hp₂ : p₂ ∈ GridPairs g i 0 0) (hp₃ : p₃ ∈ GridPairs g i 0 0)
    (hc1 : p₁.1.card = 2 ∧ p₁.2.card = 2) (hc2 : p₂.1.card = 2 ∧ p₂.2.card = 2)
    (hc3 : p₃.1.card = 2 ∧ p₃.2.card = 2)
    (h12 : (p₁.1 ∩ p₂.2).Nonempty) (h21 : (p₂.1 ∩ p₁.2).Nonempty)
    (h13 : (p₁.1 ∩ p₃.2).Nonempty) (h31 : (p₃.1 ∩ p₁.2).Nonempty)
    (h23 : (p₂.1 ∩ p₃.2).Nonempty) (h32 : (p₃.1 ∩ p₂.2).Nonempty) :
    ((p₁.1 ∪ p₁.2) ∪ (p₂.1 ∪ p₂.2) ∪ (p₃.1 ∪ p₃.2)).card ≤ 6 := by
  have hD₁ := (Finset.mem_filter.mp hp₁).2.1
  have hD₂ := (Finset.mem_filter.mp hp₂).2.1
  have hD₃ := (Finset.mem_filter.mp hp₃).2.1
  set U₁ := p₁.1 ∪ p₁.2
  set U₂ := p₂.1 ∪ p₂.2
  set U₃ := p₃.1 ∪ p₃.2
  set U₁₂ := U₁ ∪ U₂
  have hU₁₂_le6 : U₁₂.card ≤ 6 := two_22_union_le_six hc1.1 hc1.2 hc2.1 hc2.2 hD₁ hD₂ h12 h21
  have hU₃_card : U₃.card = 4 := by rw [Finset.card_union_of_disjoint hD₃, hc3.1, hc3.2]
  have hU₁_card : U₁.card = 4 := by rw [Finset.card_union_of_disjoint hD₁, hc1.1, hc1.2]
  have hU₂_card : U₂.card = 4 := by rw [Finset.card_union_of_disjoint hD₂, hc2.1, hc2.2]
  have hcard123 : (U₁₂ ∪ U₃).card = U₁₂.card + (U₃ \ U₁₂).card := by
    have hd : Disjoint U₁₂ (U₃ \ U₁₂) := Finset.disjoint_sdiff
    rw [← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint hd]
  have hA3_hit : 1 ≤ (p₃.1 ∩ U₁₂).card := by
    obtain ⟨z, hz⟩ := h31
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hz).2)⟩⟩
  have hB3_hit : 1 ≤ (p₃.2 ∩ U₁₂).card := by
    obtain ⟨z, hz⟩ := h13
    exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1)⟩⟩
  have hU3_inter : (U₃ ∩ U₁₂).card = (p₃.1 ∩ U₁₂).card + (p₃.2 ∩ U₁₂).card := by
    rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint
      (hD₃.mono Finset.inter_subset_left Finset.inter_subset_left)]
  have hU3_sdiff : (U₃ \ U₁₂).card + (U₃ ∩ U₁₂).card = 4 := by
    rw [Finset.card_sdiff_add_card_inter, hU₃_card]
  have hA3_le2 : (p₃.1 ∩ U₁₂).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_left) hc3.1.le
  have hB3_le2 : (p₃.2 ∩ U₁₂).card ≤ 2 := le_trans (Finset.card_le_card Finset.inter_subset_left) hc3.2.le
  -- Helper: if (p₃.1 ∩ U₁₂).card = 1, then (p₁.2 ∩ p₂.2).Nonempty
  have hA3_one : (p₃.1 ∩ U₁₂).card = 1 → (p₁.2 ∩ p₂.2).Nonempty := by
    intro h1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    obtain ⟨z1, hz1⟩ := h31
    obtain ⟨z2, hz2⟩ := h32
    have hmem1 : z1 ∈ p₃.1 ∩ U₁₂ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1,
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mp hz1).2)⟩
    have hmem2 : z2 ∈ p₃.1 ∩ U₁₂ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz2).1,
      Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mp hz2).2)⟩
    rw [hz, Finset.mem_singleton] at hmem1 hmem2
    exact ⟨z, Finset.mem_inter.mpr ⟨hmem1 ▸ (Finset.mem_inter.mp hz1).2, hmem2 ▸ (Finset.mem_inter.mp hz2).2⟩⟩
  have hB3_one : (p₃.2 ∩ U₁₂).card = 1 → (p₁.1 ∩ p₂.1).Nonempty := by
    intro h1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    obtain ⟨z1, hz1⟩ := h13
    obtain ⟨z2, hz2⟩ := h23
    have hmem1 : z1 ∈ p₃.2 ∩ U₁₂ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).2,
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hz1).1)⟩
    have hmem2 : z2 ∈ p₃.2 ∩ U₁₂ := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz2).2,
      Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mp hz2).1)⟩
    rw [hz, Finset.mem_singleton] at hmem1 hmem2
    exact ⟨z, Finset.mem_inter.mpr ⟨hmem1 ▸ (Finset.mem_inter.mp hz1).1, hmem2 ▸ (Finset.mem_inter.mp hz2).1⟩⟩
  by_cases hs0 : (U₃ \ U₁₂).card = 0
  · omega
  by_cases hs1 : (U₃ \ U₁₂).card = 1
  · -- Either (p₃.1 ∩ U₁₂).card = 1 or (p₃.2 ∩ U₁₂).card = 1, giving a 3rd disjoint intersection in U₁ ∩ U₂!
    have hU12_le5 : U₁₂.card ≤ 5 := by
      have hcard12 := Finset.card_union_add_card_inter U₁ U₂
      rw [hU₁_card, hU₂_card] at hcard12
      suffices hge3 : 3 ≤ (U₁ ∩ U₂).card by
        change U₁₂.card + (U₁ ∩ U₂).card = 4 + 4 at hcard12; omega
      have hdisj_ab : Disjoint (p₁.1 ∩ p₂.2) (p₂.1 ∩ p₁.2) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp hz1).1 (Finset.mem_inter.mp hz2).2
      rcases (by omega : (p₃.1 ∩ U₁₂).card = 1 ∨ (p₃.2 ∩ U₁₂).card = 1) with h1 | h1
      · obtain ⟨w, hw⟩ := hA3_one h1
        have hdisj_w : Disjoint ((p₁.1 ∩ p₂.2) ∪ (p₂.1 ∩ p₁.2)) (p₁.2 ∩ p₂.2) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_left.mpr fun z hz1 hz2 =>
              Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp hz1).1 (Finset.mem_inter.mp hz2).1,
            Finset.disjoint_left.mpr fun z hz1 hz2 =>
              Finset.disjoint_left.mp hD₂ (Finset.mem_inter.mp hz1).1 (Finset.mem_inter.mp hz2).2⟩
        have hsub : ((p₁.1 ∩ p₂.2) ∪ (p₂.1 ∩ p₁.2)) ∪ (p₁.2 ∩ p₂.2) ⊆ U₁ ∩ U₂ := by
          intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h).1,
                Finset.mem_union_right _ (Finset.mem_inter.mp h).2⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h).2,
                Finset.mem_union_left _ (Finset.mem_inter.mp h).1⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h).1,
              Finset.mem_union_right _ (Finset.mem_inter.mp h).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_ab] at hc
        have := Finset.card_pos.mpr h12; have := Finset.card_pos.mpr h21
        have := Finset.card_pos.mpr ⟨w, hw⟩; omega
      · obtain ⟨w, hw⟩ := hB3_one h1
        have hdisj_w : Disjoint ((p₁.1 ∩ p₂.2) ∪ (p₂.1 ∩ p₁.2)) (p₁.1 ∩ p₂.1) := by
          rw [Finset.disjoint_union_left]
          exact ⟨Finset.disjoint_left.mpr fun z hz1 hz2 =>
              Finset.disjoint_left.mp hD₂ (Finset.mem_inter.mp hz2).2 (Finset.mem_inter.mp hz1).2,
            Finset.disjoint_left.mpr fun z hz1 hz2 =>
              Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp hz2).1 (Finset.mem_inter.mp hz1).2⟩
        have hsub : ((p₁.1 ∩ p₂.2) ∪ (p₂.1 ∩ p₁.2)) ∪ (p₁.1 ∩ p₂.1) ⊆ U₁ ∩ U₂ := by
          intro z hz
          rcases Finset.mem_union.mp hz with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h).1,
                Finset.mem_union_right _ (Finset.mem_inter.mp h).2⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp h).2,
                Finset.mem_union_left _ (Finset.mem_inter.mp h).1⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp h).1,
              Finset.mem_union_left _ (Finset.mem_inter.mp h).2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_w, Finset.card_union_of_disjoint hdisj_ab] at hc
        have := Finset.card_pos.mpr h12; have := Finset.card_pos.mpr h21
        have := Finset.card_pos.mpr ⟨w, hw⟩; omega
    omega
  · -- (U₃ \ U₁₂).card = 2 => BOTH (p₁.1 ∩ p₂.1).Nonempty AND (p₁.2 ∩ p₂.2).Nonempty => SWAP!
    exfalso
    have hA1 : (p₃.1 ∩ U₁₂).card = 1 := by omega
    have hB1 : (p₃.2 ∩ U₁₂).card = 1 := by omega
    obtain ⟨a, ha⟩ := hB3_one hB1
    obtain ⟨b, hb⟩ := hA3_one hA1
    obtain ⟨x, hx⟩ := h12
    obtain ⟨y, hy⟩ := h21
    have hax : a ≠ x := fun h => by
      subst h; exact Finset.disjoint_left.mp hD₂ (Finset.mem_inter.mp ha).2 (Finset.mem_inter.mp hx).2
    have hay : a ≠ y := fun h => by
      subst h; exact Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hy).2
    have hbx : b ≠ x := fun h => by
      subst h; exact Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hb).1
    have hby : b ≠ y := fun h => by
      subst h; exact Finset.disjoint_left.mp hD₂ (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hb).2
    have hp1_1 : p₁.1 = {a, x} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hax, hc1.1])).symm
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (Finset.mem_inter.mp ha).1
      · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_inter.mp hx).1
    have hp1_2 : p₁.2 = {b, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hby, hc1.2])).symm
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (Finset.mem_inter.mp hb).1
      · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_inter.mp hy).2
    have hp2_1 : p₂.1 = {a, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hay, hc2.1])).symm
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (Finset.mem_inter.mp ha).2
      · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_inter.mp hy).1
    have hp2_2 : p₂.2 = {b, x} := by
      refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hbx, hc2.2])).symm
      intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (Finset.mem_inter.mp hb).2
      · exact (Finset.mem_singleton.mp hz') ▸ (Finset.mem_inter.mp hx).2
    have hxy : x ≠ y := fun h => by
      subst h; exact Finset.disjoint_left.mp hD₁ (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).2
    exact no_swap_gridPairs g hno2 i 0 0 hp₁ hp₂ (x := x) (y := y)
      (by rw [hp1_1, hp2_1]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hax h.symm; exact hxy h⟩)
      (by rw [hp2_2, hp1_2]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hbx h.symm; exact hxy h⟩)
      (by rw [hp2_1, hp1_1]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hay h.symm; exact hxy.symm h⟩)
      (by rw [hp1_2, hp2_2]; ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hnot⟩
            · exact absurd (Or.inl rfl) hnot
            · rfl
          · rintro rfl; exact ⟨Or.inr rfl, by rintro (h | h); exact hby h.symm; exact hxy.symm h⟩)

private lemma nat_and_comm_left (a b c : ℕ) : a &&& (b &&& c) = (a &&& c) &&& b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_and]
  cases a.testBit j <;> cases b.testBit j <;> cases c.testBit j <;> rfl

private lemma popc6_pos_of_ne_zero : ∀ a : Fin 64, (a : ℕ) ≠ 0 → 1 ≤ popc6 a := by decide

private lemma popc6_one_uniq_bit :
    ∀ (a : Fin 64) (j1 j2 : Fin 6), popc6 a = 1 →
      (a : ℕ).testBit j1 = true → (a : ℕ).testBit j2 = true → (j1 : ℕ) = j2 := by decide

private lemma popc6_two_pigeonhole :
    ∀ (a : Fin 64) (j1 j2 j3 : Fin 6), popc6 a = 2 →
      (a : ℕ).testBit j1 = true → (a : ℕ).testBit j2 = true → (a : ℕ).testBit j3 = true →
      (j1 : ℕ) = j2 ∨ (j1 : ℕ) = j3 ∨ (j2 : ℕ) = j3 := by decide

private lemma submask_complement_dec :
    ∀ u ≤ 6, ∀ x < 2 ^ u, ∀ b < 2 ^ u, b &&& x = 0 → b &&& ((1 <<< u) - 1 - x) = b := by decide

private lemma testBit_exists_of_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ j, n.testBit j = true := by
  by_contra hall; push Not at hall
  exact hn (Nat.eq_of_testBit_eq fun j => by
    rw [Nat.zero_testBit]; cases h : n.testBit j; rfl; exact absurd h (hall j))

/-- `minHitSize ms x ≤ popc6 a_in` whenever `a_in ⊆ x < 64` hits every mask in `ms` (`|ms| ≤ 3`). -/
private lemma minHitSize_le_popc6 (ms : List ℕ) (hms : ms.length ≤ 3) (x a_in : ℕ)
    (hx : x < 64) (hsub : submask a_in x = true) (ha_ne : a_in ≠ 0)
    (hhit : ms.all (fun m => interNE m a_in) = true) :
    minHitSize ms x ≤ popc6 a_in := by
  have ha_lt : a_in < 64 := by
    have : a_in ≤ x := by rw [← beq_iff_eq.mp hsub]; exact Nat.and_le_right
    omega
  have hpop_pos : 1 ≤ popc6 a_in := popc6_pos_of_ne_zero ⟨a_in, ha_lt⟩ ha_ne
  have hlt_bit : ∀ j, a_in.testBit j = true → j < 6 := fun j ht => by
    by_contra hge
    have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ j)))
    rw [ht] at this; exact Bool.noConfusion this
  have hxbit : ∀ j, a_in.testBit j = true → x.testBit j = true := fun j ht => by
    have heq := congrArg (fun n => n.testBit j) (beq_iff_eq.mp hsub)
    rw [Nat.testBit_and, ht, Bool.true_and] at heq; exact heq
  have hand_sub : ∀ m, interNE m a_in = true → (m &&& x) ≠ 0 := by
    intro m hm h0
    apply (by simpa [interNE] using hm : (m &&& a_in) ≠ 0)
    calc m &&& a_in = m &&& (a_in &&& x) := by rw [beq_iff_eq.mp hsub]
      _ = (m &&& x) &&& a_in := nat_and_comm_left m a_in x
      _ = 0 := by rw [h0, Nat.zero_and]
  have hsingle_bit : ∀ m₁ m₂, popc6 a_in = 1 → interNE m₁ a_in = true → interNE m₂ a_in = true →
      ((m₁ &&& x) &&& (m₂ &&& x)) ≠ 0 := by
    intro m₁ m₂ hp1 hm1 hm2
    obtain ⟨j1, hj1⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hm1)
    obtain ⟨j2, hj2⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hm2)
    rw [Nat.testBit_and, Bool.and_eq_true] at hj1 hj2
    have hjeq := popc6_one_uniq_bit ⟨a_in, ha_lt⟩ ⟨j1, hlt_bit j1 hj1.2⟩ ⟨j2, hlt_bit j2 hj2.2⟩ hp1 hj1.2 hj2.2
    subst hjeq
    intro h0; have := congrArg (fun n => n.testBit j1) h0
    simp [Nat.testBit_and, hj1.1, hj2.1, hxbit j1 hj1.2] at this
  match ms with
  | [] => simp [minHitSize]; omega
  | [m1] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true] at hhit
    have h1 : interNE m1 x = true := by unfold interNE; exact bne_iff_ne.mpr (hand_sub m1 hhit)
    simp [minHitSize, h1]; omega
  | [m1, m2] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hhit
    simp only [minHitSize, beq_false_of_ne (hand_sub m1 hhit.1), beq_false_of_ne (hand_sub m2 hhit.2),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hp1 : popc6 a_in = 1
    · simp [bne_iff_ne.mpr (hsingle_bit m1 m2 hp1 hhit.1 hhit.2), hp1]
    · split_ifs <;> omega
  | [m1, m2, m3] =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hhit
    simp only [minHitSize, beq_false_of_ne (hand_sub m1 hhit.1),
      beq_false_of_ne (hand_sub m2 hhit.2.1), beq_false_of_ne (hand_sub m3 hhit.2.2),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    by_cases hp1 : popc6 a_in = 1
    · have h123 : ((m1 &&& x) &&& (m2 &&& x) &&& (m3 &&& x)) ≠ 0 := by
        obtain ⟨j1, hj1⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hhit.1)
        obtain ⟨j2, hj2⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hhit.2.1)
        obtain ⟨j3, hj3⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hhit.2.2)
        rw [Nat.testBit_and, Bool.and_eq_true] at hj1 hj2 hj3
        have heq12 := popc6_one_uniq_bit ⟨a_in, ha_lt⟩ ⟨j1, hlt_bit j1 hj1.2⟩ ⟨j2, hlt_bit j2 hj2.2⟩ hp1 hj1.2 hj2.2
        have heq13 := popc6_one_uniq_bit ⟨a_in, ha_lt⟩ ⟨j1, hlt_bit j1 hj1.2⟩ ⟨j3, hlt_bit j3 hj3.2⟩ hp1 hj1.2 hj3.2
        subst heq12; subst heq13
        intro h0; have := congrArg (fun n => n.testBit j1) h0
        simp [Nat.testBit_and, hj1.1, hj2.1, hj3.1, hxbit j1 hj1.2] at this
      simp [bne_iff_ne.mpr h123, hp1]
    · by_cases hp2 : popc6 a_in = 2
      · have hpig : ((m1 &&& x) &&& (m2 &&& x)) ≠ 0 ∨ ((m1 &&& x) &&& (m3 &&& x)) ≠ 0 ∨
            ((m2 &&& x) &&& (m3 &&& x)) ≠ 0 := by
          obtain ⟨j1, hj1⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hhit.1)
          obtain ⟨j2, hj2⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hhit.2.1)
          obtain ⟨j3, hj3⟩ := testBit_exists_of_ne_zero (by simpa [interNE] using hhit.2.2)
          rw [Nat.testBit_and, Bool.and_eq_true] at hj1 hj2 hj3
          rcases popc6_two_pigeonhole ⟨a_in, ha_lt⟩ ⟨j1, hlt_bit j1 hj1.2⟩ ⟨j2, hlt_bit j2 hj2.2⟩
              ⟨j3, hlt_bit j3 hj3.2⟩ hp2 hj1.2 hj2.2 hj3.2 with rfl | rfl | rfl
          · left; intro h0; have := congrArg (fun n => n.testBit j1) h0
            simp [Nat.testBit_and, hj1.1, hj2.1, hxbit j1 hj1.2] at this
          · right; left; intro h0; have := congrArg (fun n => n.testBit j1) h0
            simp [Nat.testBit_and, hj1.1, hj3.1, hxbit j1 hj1.2] at this
          · right; right; intro h0; have := congrArg (fun n => n.testBit j2) h0
            simp [Nat.testBit_and, hj2.1, hj3.1, hxbit j2 hj2.2] at this
        by_cases h123 : ((m1 &&& x) &&& (m2 &&& x) &&& (m3 &&& x)) != 0
        · simp [h123, hp2]
        · simp only [h123, Bool.false_eq_true, ↓reduceIte]
          have hor : ((((m1 &&& x) &&& (m2 &&& x)) != 0) || (((m1 &&& x) &&& (m3 &&& x)) != 0) ||
              (((m2 &&& x) &&& (m3 &&& x)) != 0)) = true := by
            rcases hpig with h | h | h <;> simp [bne_iff_ne.mpr h]
          simp [hor, hp2]
      · split_ifs <;> omega
  | _ :: _ :: _ :: _ :: _ => simp at hms; omega

private lemma stateRMask_ge_rate512UB {u m : ℕ} (hu : u ≤ 6) (f : Fin u ↪ Fin m)
    (P0 : List (ℕ × ℕ)) (hP0_len : P0.length ≤ 3)
    {x : ℕ} (hx : x < 2 ^ u)
    (A B : Finset (Fin m))
    (hA_hit : submask (maskOf f A) x = true)
    (hB_hit : disjmask (maskOf f B) x = true)
    (hA_ne : maskOf f A ≠ 0) (hB_ne : maskOf f B ≠ 0)
    (hcrossA : P0.all (fun p => interNE p.2 (maskOf f A)) = true)
    (hcrossB : P0.all (fun p => interNE p.1 (maskOf f B)) = true) :
    rate512UB (popc6 (maskOf f A)) (popc6 (maskOf f B)) ≤ stateRMask u P0 x := by
  have hx64 : x < 64 := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hu)
  have hfull : (1 <<< u) - 1 = 2 ^ u - 1 := by simp [Nat.shiftLeft_eq]
  have hnot_cov : P0.any (fun p => submask p.1 x && disjmask p.2 x) = false := by
    rw [List.any_eq_false]
    intro p hp; simp only [Bool.and_eq_true, not_and]; intro _ hd
    apply (by simpa [interNE] using (List.all_eq_true.mp hcrossA) p hp : (p.2 &&& maskOf f A) ≠ 0)
    calc p.2 &&& maskOf f A = p.2 &&& (maskOf f A &&& x) := by rw [beq_iff_eq.mp hA_hit]
      _ = (p.2 &&& x) &&& maskOf f A := nat_and_comm_left p.2 (maskOf f A) x
      _ = 0 := by rw [beq_iff_eq.mp hd, Nat.zero_and]
  set z := (1 <<< u) - 1 - x
  have h2u64 : 2 ^ u ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hu
  have hz64 : z < 64 := by dsimp only [z]; rw [hfull]; omega
  have hsubB : submask (maskOf f B) z = true := by
    unfold submask; rw [beq_iff_eq]
    exact submask_complement_dec u hu x hx (maskOf f B) (maskOf_lt_two_pow f B) (beq_iff_eq.mp hB_hit)
  have hra_le : minHitSize (P0.map Prod.snd) x ≤ popc6 (maskOf f A) :=
    minHitSize_le_popc6 (P0.map Prod.snd) (by simpa using hP0_len) x (maskOf f A) hx64 hA_hit hA_ne
      (by simpa [List.all_map] using hcrossA)
  have hrb_le : minHitSize (P0.map Prod.fst) z ≤ popc6 (maskOf f B) :=
    minHitSize_le_popc6 (P0.map Prod.fst) (by simpa using hP0_len) z (maskOf f B) hz64 hsubB hB_ne
      (by simpa [List.all_map] using hcrossB)
  have hA_le_o : popc6 (maskOf f A) ≤ popc6 x := by
    have hmx : maskOf f (setOfMask f x) = x := maskOf_setOfMask f hx
    rw [← hmx, popc6_maskOf hu, popc6_maskOf hu]
    exact Finset.card_le_card ((submask_maskOf_iff f A (setOfMask f x)).mp (by rwa [hmx]))
  have hB_le_zc : popc6 (maskOf f B) ≤ u - popc6 x := by
    have hmx : maskOf f (setOfMask f x) = x := maskOf_setOfMask f hx
    rw [← hmx, popc6_maskOf hu, popc6_maskOf hu]
    have hdisj := (disjmask_maskOf_iff f B (setOfMask f x)).mp (by rwa [hmx])
    have hcard := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right :
      (B ∩ Finset.univ.map f) ∪ (setOfMask f x ∩ Finset.univ.map f) ⊆ Finset.univ.map f)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  unfold stateRMask
  dsimp only
  rw [hnot_cov]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcond : (minHitSize (P0.map Prod.snd) x > popc6 x ||
      minHitSize (P0.map Prod.fst) z > u - popc6 x) = false := by
    rw [Bool.or_eq_false_iff]; simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt]; omega
  change (if (minHitSize (P0.map Prod.snd) x > popc6 x || minHitSize (P0.map Prod.fst) z > u - popc6 x) = true then 0 else _) ≥ _
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Extract rate512UB (popc6 (maskOf f A)) (popc6 (maskOf f B)) from the nested foldl!
  have houter : ∀ (l : List ℕ) (acc : ℕ),
      acc ≤ l.foldl (fun a ra => if ra < minHitSize (P0.map Prod.snd) x then a
        else (List.range (u - popc6 x + 1)).foldl (fun a2 rb =>
          if rb < minHitSize (P0.map Prod.fst) z then a2 else max a2 (rate512UB ra rb)) a) acc ∧
      ∀ ra ∈ l, minHitSize (P0.map Prod.snd) x ≤ ra →
        ∀ rb ∈ List.range (u - popc6 x + 1), minHitSize (P0.map Prod.fst) z ≤ rb →
          rate512UB ra rb ≤ l.foldl (fun a ra => if ra < minHitSize (P0.map Prod.snd) x then a
            else (List.range (u - popc6 x + 1)).foldl (fun a2 rb =>
              if rb < minHitSize (P0.map Prod.fst) z then a2 else max a2 (rate512UB ra rb)) a) acc := by
    have hinner : ∀ (ra : ℕ) (l2 : List ℕ) (a2 : ℕ),
        a2 ≤ l2.foldl (fun b rb => if rb < minHitSize (P0.map Prod.fst) z then b else max b (rate512UB ra rb)) a2 ∧
        ∀ rb ∈ l2, minHitSize (P0.map Prod.fst) z ≤ rb →
          rate512UB ra rb ≤ l2.foldl (fun b rb => if rb < minHitSize (P0.map Prod.fst) z then b else max b (rate512UB ra rb)) a2 := by
      intro ra l2
      induction l2 with
      | nil => intro a2; simp
      | cons hd tl ih =>
        intro a2
        simp only [List.foldl_cons]
        by_cases hlt : hd < minHitSize (P0.map Prod.fst) z
        · simp only [hlt, ↓reduceIte]
          have ⟨h1, h2⟩ := ih a2
          refine ⟨h1, fun rb hrb hge => ?_⟩
          rcases List.mem_cons.mp hrb with rfl | htl
          · omega
          · exact h2 rb htl hge
        · simp only [hlt, ↓reduceIte]
          have ⟨h1, h2⟩ := ih (max a2 (rate512UB ra hd))
          refine ⟨le_trans (le_max_left _ _) h1, fun rb hrb hge => ?_⟩
          rcases List.mem_cons.mp hrb with rfl | htl
          · exact le_trans (le_max_right _ _) h1
          · exact h2 rb htl hge
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      by_cases hlt : hd < minHitSize (P0.map Prod.snd) x
      · simp only [hlt, ↓reduceIte]
        have ⟨h1, h2⟩ := ih acc
        refine ⟨h1, fun ra hra hge rb hrb hgeb => ?_⟩
        rcases List.mem_cons.mp hra with rfl | htl
        · omega
        · exact h2 ra htl hge rb hrb hgeb
      · simp only [hlt, ↓reduceIte]
        set acc' := (List.range (u - popc6 x + 1)).foldl (fun a2 rb =>
          if rb < minHitSize (P0.map Prod.fst) z then a2 else max a2 (rate512UB hd rb)) acc
        have ⟨ha1, ha2⟩ := hinner hd (List.range (u - popc6 x + 1)) acc
        have ⟨h1, h2⟩ := ih acc'
        refine ⟨le_trans ha1 h1, fun ra hra hge rb hrb hgeb => ?_⟩
        rcases List.mem_cons.mp hra with rfl | htl
        · exact le_trans (ha2 rb hrb hgeb) h1
        · exact h2 ra htl hge rb hrb hgeb
  exact (houter (List.range (popc6 x + 1)) 0).2
    (popc6 (maskOf f A)) (List.mem_range.mpr (by omega)) hra_le
    (popc6 (maskOf f B)) (List.mem_range.mpr (by omega)) hrb_le

private lemma stateRMaskUnif_ge_rate512UB {m : ℕ} (f : Fin 4 ↪ Fin m)
    (P0 : List (ℕ × ℕ)) {x : ℕ} (hx : x < 16)
    (A B : Finset (Fin m))
    (hdisj : Disjoint A B)
    (hA_hit : submask (maskOf f A) x = true)
    (hB_hit : disjmask (maskOf f B) x = true)
    (hcrossA : P0.all (fun p => interNE p.2 (maskOf f A)) = true)
    (hcrossB : P0.all (fun p => interNE p.1 (maskOf f B)) = true) :
    rate512UB (popc6 (maskOf f A)) (popc6 (maskOf f B)) ≤ stateRMaskUnif 4 P0 480 x := by
  have hsum4 : popc6 (maskOf f A) + popc6 (maskOf f B) ≤ 4 := by
    rw [popc6_maskOf (by decide), popc6_maskOf (by decide)]
    have h1 := Finset.card_union_of_disjoint
      (hdisj.mono (Finset.inter_subset_left (s₂ := Finset.univ.map f))
        (Finset.inter_subset_left (s₂ := Finset.univ.map f)))
    have h2 : ((A ∩ Finset.univ.map f) ∪ (B ∩ Finset.univ.map f)).card ≤ (Finset.univ.map f).card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fin] at h2
    omega
  have hle480 : rate512UB (popc6 (maskOf f A)) (popc6 (maskOf f B)) ≤ 480 := by
    unfold rate512UB; split_ifs <;> omega
  have hnot_cov : P0.any (fun p => submask p.1 x && disjmask p.2 x) = false := by
    rw [List.any_eq_false]
    intro p hp; simp only [Bool.and_eq_true, not_and]; intro _ hd
    apply (by simpa [interNE] using (List.all_eq_true.mp hcrossA) p hp : (p.2 &&& maskOf f A) ≠ 0)
    calc p.2 &&& maskOf f A = p.2 &&& (maskOf f A &&& x) := by rw [beq_iff_eq.mp hA_hit]
      _ = (p.2 &&& x) &&& maskOf f A := nat_and_comm_left p.2 (maskOf f A) x
      _ = 0 := by rw [beq_iff_eq.mp hd, Nat.zero_and]
  have hnot_dead : P0.any (fun p => disjmask p.1 (15 - x) || disjmask p.2 x) = false := by
    rw [List.any_eq_false]
    intro p hp; simp only [Bool.or_eq_true, not_or]
    constructor
    · intro hd1
      apply (by simpa [interNE] using (List.all_eq_true.mp hcrossB) p hp : (p.1 &&& maskOf f B) ≠ 0)
      have hsubB : maskOf f B &&& (15 - x) = maskOf f B :=
        submask_complement_dec 4 (by decide) x hx (maskOf f B) (maskOf_lt_two_pow f B) (beq_iff_eq.mp hB_hit)
      calc p.1 &&& maskOf f B = p.1 &&& (maskOf f B &&& (15 - x)) := by rw [hsubB]
        _ = (p.1 &&& (15 - x)) &&& maskOf f B := nat_and_comm_left p.1 (maskOf f B) (15 - x)
        _ = 0 := by rw [beq_iff_eq.mp hd1, Nat.zero_and]
    · intro hd2
      apply (by simpa [interNE] using (List.all_eq_true.mp hcrossA) p hp : (p.2 &&& maskOf f A) ≠ 0)
      calc p.2 &&& maskOf f A = p.2 &&& (maskOf f A &&& x) := by rw [beq_iff_eq.mp hA_hit]
        _ = (p.2 &&& x) &&& maskOf f A := nat_and_comm_left p.2 (maskOf f A) x
        _ = 0 := by rw [beq_iff_eq.mp hd2, Nat.zero_and]
  unfold stateRMaskUnif
  simpa [hnot_cov, hnot_dead] using hle480

/-- **Unified Per-State Certificate Bridge**:
Given `P0 ⊆ GridBlock g i 0 0` supported on `U = Finset.univ.map f` (`u ≤ 6`),
if `Rfn` bounds `rate512UB` on every hitting state and `checkAllInPairsTab` passes,
then the remaining pairs `GridBlock g i 0 0 \ P0` satisfy the exact weighted bound! -/
private lemma per_state_cert_bridge {m u : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m) (h2a : 2 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ GridBlock g i 0 0, 3 ≤ p.1.card + p.2.card)
    (hu : u ≤ 6) (f : Fin u ↪ Fin m)
    (P0 : Finset (Finset (Fin m) × Finset (Fin m)))
    (hP0_ne : P0.Nonempty)
    (hP0_sub : P0 ⊆ GridBlock g i 0 0)
    (hP0_supp : ∀ p ∈ P0, p.1 ⊆ Finset.univ.map f ∧ p.2 ⊆ Finset.univ.map f)
    (hP0_22 : ∀ p ∈ GridPairs g i 0 0, p.1.card = 2 → p ∈ P0)
    (P0_masks : List (ℕ × ℕ))
    (hP0_masks : ∀ pm ∈ P0_masks, ∃ p ∈ P0, pm = (maskOf f p.1, maskOf f p.2))
    (_hP0_masks_all : ∀ p ∈ P0, (maskOf f p.1, maskOf f p.2) ∈ P0_masks)
    (Rfn : ℕ → ℕ)
    (hR_rate : ∀ (x : ℕ), x < 2 ^ u → ∀ A B : Finset (Fin m), Disjoint A B →
      submask (maskOf f A) x = true → disjmask (maskOf f B) x = true →
      maskOf f A ≠ 0 → maskOf f B ≠ 0 →
      P0_masks.all (fun pm => interNE pm.2 (maskOf f A)) = true →
      P0_masks.all (fun pm => interNE pm.1 (maskOf f B)) = true →
      rate512UB (popc6 (maskOf f A)) (popc6 (maskOf f B)) ≤ Rfn x)
    (no21 : Bool)
    (hno21_1 : no21 = true → ∀ p ∈ (GridPairs g i 0 1) \ P0,
      (p.1 ∩ Finset.univ.map f).card = 2 → (p.2 ∩ Finset.univ.map f).card = 1 →
      5 ≤ p.1.card + p.2.card)
    (hno21_m1 : no21 = true → ∀ p ∈ (GridPairs g i 1 0) \ P0,
      (p.1 ∩ Finset.univ.map f).card = 1 → (p.2 ∩ Finset.univ.map f).card = 2 →
      5 ≤ p.1.card + p.2.card)
    (c01Req c10Req c11Req : ℕ)
    (hcheck : checkAllInPairsTab u P0_masks (buildRTable u Rfn) no21 c01Req c10Req c11Req = true) :
    (512 : ℝ) * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
      ((c01Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 0 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
       (c10Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 1 0) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
       (c11Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 1 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ))) *
        (2 : ℝ) ^ (m - 1) ≤
      ((∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) * (2 : ℝ) ^ (m - 1) := by
  classical
  set U := Finset.univ.map f
  set ℱ := (GridBlock g i 0 0) \ P0
  have hbol := gridBlock_bollobas g hg i 0 0
  have hdisj_all : ∀ p ∈ GridBlock g i 0 0, Disjoint p.1 p.2 := by
    intro p hp
    simp only [GridBlock, Finset.mem_union] at hp
    rcases hp with (h | h) | (h | h) <;> exact (Finset.mem_filter.mp h).2.1
  have hcross_all : ∀ p ∈ GridBlock g i 0 0, ∀ q ∈ GridBlock g i 0 0, p ≠ q → (p.1 ∩ q.2).Nonempty := by
    intro p hp q hq hne
    have hmem_LD : ∀ {r}, r ∈ GridBlock g i 0 0 →
        ∃ L D, (L = 0 ∨ L = 1) ∧ (D = 0 ∨ D = 1) ∧ r ∈ GridPairs g i L D := by
      intro r hr
      simp only [GridBlock, Finset.mem_union] at hr
      rcases hr with (h | h) | (h | h)
      · exact ⟨0, 0, Or.inl rfl, Or.inl rfl, h⟩
      · exact ⟨0, 1, Or.inl rfl, Or.inr rfl, h⟩
      · exact ⟨1, 0, Or.inr rfl, Or.inl rfl, h⟩
      · exact ⟨1, 1, Or.inr rfl, Or.inr rfl, h⟩
    obtain ⟨L₁, D₁, hL₁, hD₁, hp'⟩ := hmem_LD hp
    obtain ⟨L₂, D₂, hL₂, hD₂, hq'⟩ := hmem_LD hq
    have hnd := gridBlock_cross_nonempty g hg i hq' hp'
      (by rcases hL₁ with rfl | rfl <;> rcases hL₂ with rfl | rfl <;> omega)
      (by rcases hD₁ with rfl | rfl <;> rcases hD₂ with rfl | rfl <;> omega)
      (Or.inr hne.symm)
    exact Finset.not_disjoint_iff.mp hnd |> fun ⟨z, h1, h2⟩ => ⟨z, Finset.mem_inter.mpr ⟨h2, h1⟩⟩
  have hdisj_F : ∀ p ∈ ℱ, Disjoint p.1 p.2 := fun p hp => hdisj_all p (Finset.mem_sdiff.mp hp).1
  have hcross_F : ∀ p ∈ ℱ, ∀ q ∈ ℱ, p ≠ q → (p.1 ∩ q.2).Nonempty := fun p hp q hq hne =>
    hcross_all p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1 hne
  have hwps := weighted_per_state_bollobas ℱ hdisj_F hcross_F U (fun S_U => (Rfn (maskOf f S_U) : ℝ))
    (fun _ _ => Nat.cast_nonneg _)
  rw [sum_powerset_R_all_eq_range] at hwps
  have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
  have h2m_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
  -- Partition ℱ into the 4 disjoint cells \ P0
  have hcells_disj :
      ∀ (L₁ D₁ L₂ D₂ : ℕ), L₁ ≤ 1 → L₂ ≤ 1 → (L₁, D₁) ≠ (L₂, D₂) →
        Disjoint ((GridPairs g i L₁ D₁) \ P0) ((GridPairs g i L₂ D₂) \ P0) := by
    intro L₁ D₁ L₂ D₂ hL₁ hL₂ hne
    have hd : Disjoint (GridPairs g i L₁ D₁) (GridPairs g i L₂ D₂) := by
      by_cases hL : L₁ = L₂
      · subst hL
        have hD : D₁ ≠ D₂ := fun h => hne (by rw [h])
        exact gridPairs_disjoint_of_ne_D g i L₁ D₁ D₂ hD
      · rcases (by omega : (L₁ = 0 ∧ L₂ = 1) ∨ (L₁ = 1 ∧ L₂ = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact gridPairs_disjoint_of_L_succ g i h2a 0 D₁ D₂
        · exact (gridPairs_disjoint_of_L_succ g i h2a 0 D₂ D₁).symm
    exact hd.mono Finset.sdiff_subset Finset.sdiff_subset
  have hF_eq : ℱ = (((GridPairs g i 0 0) \ P0) ∪ ((GridPairs g i 0 1) \ P0)) ∪
      (((GridPairs g i 1 0) \ P0) ∪ ((GridPairs g i 1 1) \ P0)) := by
    ext p
    simp only [ℱ, GridBlock, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨(h | h) | (h | h), hn⟩
      · exact Or.inl (Or.inl ⟨h, hn⟩)
      · exact Or.inl (Or.inr ⟨h, hn⟩)
      · exact Or.inr (Or.inl ⟨h, hn⟩)
      · exact Or.inr (Or.inr ⟨h, hn⟩)
    · rintro ((⟨h, hn⟩ | ⟨h, hn⟩) | (⟨h, hn⟩ | ⟨h, hn⟩))
      · exact ⟨Or.inl (Or.inl h), hn⟩
      · exact ⟨Or.inl (Or.inr h), hn⟩
      · exact ⟨Or.inr (Or.inl h), hn⟩
      · exact ⟨Or.inr (Or.inr h), hn⟩
  -- Common cross-intersection properties for any p ∈ ℱ against P0_masks
  have hF_cross : ∀ p ∈ ℱ,
      maskOf f p.1 ≠ 0 ∧ maskOf f p.2 ≠ 0 ∧
      P0_masks.all (fun pm => interNE pm.2 (maskOf f p.1)) = true ∧
      P0_masks.all (fun pm => interNE pm.1 (maskOf f p.2)) = true ∧
      1 ≤ (p.1 ∩ U).card ∧ 1 ≤ (p.2 ∩ U).card ∧
      (p.1 ∩ U).card + (p.2 ∩ U).card ≤ 6 := by
    intro p hp
    have hpB := (Finset.mem_sdiff.mp hp).1
    have hpnot : p ∉ P0 := (Finset.mem_sdiff.mp hp).2
    have hA_cross : P0_masks.all (fun pm => interNE pm.2 (maskOf f p.1)) = true := by
      rw [List.all_eq_true]
      intro pm hpm
      obtain ⟨q, hq, rfl⟩ := hP0_masks pm hpm
      have hpq : p ≠ q := fun h => hpnot (h ▸ hq)
      obtain ⟨z, hz⟩ := hcross_all p hpB q (hP0_sub hq) hpq
      rw [interNE_maskOf_iff]
      have hzU : z ∈ U := (hP0_supp q hq).2 (Finset.mem_inter.mp hz).2
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hzU⟩,
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzU⟩⟩⟩
    have hB_cross : P0_masks.all (fun pm => interNE pm.1 (maskOf f p.2)) = true := by
      rw [List.all_eq_true]
      intro pm hpm
      obtain ⟨q, hq, rfl⟩ := hP0_masks pm hpm
      have hqp : q ≠ p := fun h => hpnot (h ▸ hq)
      obtain ⟨z, hz⟩ := hcross_all q (hP0_sub hq) p hpB hqp
      rw [interNE_maskOf_iff]
      have hzU : z ∈ U := (hP0_supp q hq).1 (Finset.mem_inter.mp hz).1
      exact ⟨z, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hzU⟩,
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, hzU⟩⟩⟩
    obtain ⟨q₀, hq₀⟩ := hP0_ne
    have hq₀_ne : p ≠ q₀ := fun h => hpnot (h ▸ hq₀)
    have hA_ne_set : (p.1 ∩ U).Nonempty := by
      obtain ⟨z, hz⟩ := hcross_all p hpB q₀ (hP0_sub hq₀) hq₀_ne
      exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, (hP0_supp q₀ hq₀).2 (Finset.mem_inter.mp hz).2⟩⟩
    have hB_ne_set : (p.2 ∩ U).Nonempty := by
      obtain ⟨z, hz⟩ := hcross_all q₀ (hP0_sub hq₀) p hpB hq₀_ne.symm
      exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, (hP0_supp q₀ hq₀).1 (Finset.mem_inter.mp hz).1⟩⟩
    have hA_ne_mask : maskOf f p.1 ≠ 0 := by
      intro h0
      have hpop : popc6 (maskOf f p.1) = 0 := by rw [h0]; rfl
      rw [popc6_maskOf hu] at hpop
      exact (Finset.card_pos.mpr hA_ne_set).ne' hpop
    have hB_ne_mask : maskOf f p.2 ≠ 0 := by
      intro h0
      have hpop : popc6 (maskOf f p.2) = 0 := by rw [h0]; rfl
      rw [popc6_maskOf hu] at hpop
      exact (Finset.card_pos.mpr hB_ne_set).ne' hpop
    have hsum6 : (p.1 ∩ U).card + (p.2 ∩ U).card ≤ 6 := by
      have hd : Disjoint (p.1 ∩ U) (p.2 ∩ U) :=
        (hdisj_all p hpB).mono Finset.inter_subset_left Finset.inter_subset_left
      have hsub : (p.1 ∩ U) ∪ (p.2 ∩ U) ⊆ U :=
        Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
      omega
    exact ⟨hA_ne_mask, hB_ne_mask, hA_cross, hB_cross, Finset.card_pos.mpr hA_ne_set,
      Finset.card_pos.mpr hB_ne_set, hsum6⟩
  -- Helper: extract checkAllInPairsTab inequality for any p ∈ ℱ
  have hcheck_p : ∀ p ∈ ℱ,
      let ra := (p.1 ∩ U).card
      let rb := (p.2 ∩ U).card
      let sR := ∑ x ∈ (Finset.range (1 <<< u)).filter
        (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x
      fiveRuleLB 1 ra rb no21 * sR ≥ c01Req ∧
      fiveRuleLB (-1) ra rb no21 * sR ≥ c10Req ∧
      fiveRuleLB 0 ra rb false * sR ≥ c11Req := by
    intro p hp
    have ⟨hA_ne, hB_ne, hA_cr, hB_cr, _, _, _⟩ := hF_cross p hp
    have hA_lt : maskOf f p.1 < 1 <<< u := by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f p.1
    have hB_lt : maskOf f p.2 < 1 <<< u := by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f p.2
    have hAB_disj : disjmask (maskOf f p.1) (maskOf f p.2) = true := by
      rw [disjmask_maskOf_iff]
      exact (hdisj_F p hp).mono Finset.inter_subset_left Finset.inter_subset_left
    unfold checkAllInPairsTab at hcheck
    have h1 := List.all_eq_true.mp hcheck (maskOf f p.1) (by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hA_lt, by simp [bne_iff_ne.mpr hA_ne, hA_cr]⟩)
    have h2 := List.all_eq_true.mp h1 (maskOf f p.2) (by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hB_lt, by simp [bne_iff_ne.mpr hB_ne, hB_cr]⟩)
    simp only [hAB_disj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    rw [popc6_maskOf hu, popc6_maskOf hu, foldl_sumHitRTab_eq] at h2
    exact ⟨h2.1.1, h2.1.2, h2.2⟩
  -- Bound each of the 4 cells pointwise against the per-state weighted Bollobás summand!
  let term : Finset (Fin m) × Finset (Fin m) → ℝ := fun p =>
    ((∑ S_U ∈ U.powerset.filter (fun S_U => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U),
        (Rfn (maskOf f S_U) : ℝ)) /
      (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ)) / (2 : ℝ) ^ u *
      (2 : ℝ) ^ (m - 1)
  have hsum_term : ∑ p ∈ ℱ, term p ≤
      ((∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) * (2 : ℝ) ^ (m - 1) := by
    have h1 : ∑ p ∈ ℱ, term p =
        (∑ p ∈ ℱ, (∑ S_U ∈ U.powerset.filter (fun S_U => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U),
            (Rfn (maskOf f S_U) : ℝ)) /
          (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ)) / (2 : ℝ) ^ u *
          (2 : ℝ) ^ (m - 1) := by
      simp only [term, ← Finset.sum_mul, ← Finset.sum_div]
    rw [h1]
    have hcast : ((∑ x ∈ Finset.range (1 <<< u), Rfn x : ℕ) : ℝ) =
        ∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ) := by push_cast; rfl
    rw [← hcast]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hwps h2u_pos.le) h2m_pos
  -- Split ∑_{p ∈ ℱ} term p into the 4 cells
  have hsplit : ∑ p ∈ ℱ, term p =
      (∑ p ∈ (GridPairs g i 0 0) \ P0, term p) +
      (∑ p ∈ (GridPairs g i 0 1) \ P0, term p) +
      (∑ p ∈ (GridPairs g i 1 0) \ P0, term p) +
      (∑ p ∈ (GridPairs g i 1 1) \ P0, term p) := by
    rw [hF_eq, Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · ring
    · exact hcells_disj 1 0 1 1 (by decide) (by decide) (by decide)
    · exact hcells_disj 0 0 0 1 (by decide) (by decide) (by decide)
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨hcells_disj 0 0 1 0 (by decide) (by decide) (by decide),
              hcells_disj 0 0 1 1 (by decide) (by decide) (by decide)⟩,
        ⟨hcells_disj 0 1 1 0 (by decide) (by decide) (by decide),
         hcells_disj 0 1 1 1 (by decide) (by decide) (by decide)⟩⟩
  -- 1. Cell (0, 0) \ P0: 512 * 2^(m-1-a-b) ≤ term p
  have h00_le : ∑ p ∈ (GridPairs g i 0 0) \ P0, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) ≤
      ∑ p ∈ (GridPairs g i 0 0) \ P0, term p := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp00 := (Finset.mem_sdiff.mp hp).1
    have hpF : p ∈ ℱ := Finset.mem_sdiff.mpr ⟨by simp [GridBlock, hp00], (Finset.mem_sdiff.mp hp).2⟩
    have ⟨hA_ne, hB_ne, hA_cr, hB_cr, hra1, hrb1, hsum6⟩ := hF_cross p hpF
    have hdiff0 : (p.1.card : ℤ) - (p.2.card : ℤ) = 0 := by
      have := (Finset.mem_filter.mp hp00).2.2.1; omega
    have hab : p.1.card = p.2.card := by omega
    have hge3p : 3 ≤ p.1.card + p.2.card := hge3 p (Finset.mem_sdiff.mp hpF).1
    have ha_ne2 : p.1.card ≠ 2 := fun h2 => (Finset.mem_sdiff.mp hp).2 (hP0_22 p hp00 h2)
    have ha3 : 3 ≤ p.1.card := by omega
    set ra := (p.1 ∩ U).card
    set rb := (p.2 ∩ U).card
    have hara : ra ≤ p.1.card := Finset.card_le_card Finset.inter_subset_left
    have harb : rb ≤ p.1.card := by rw [hab]; exact Finset.card_le_card Finset.inter_subset_left
    have hsd1 : (p.1 \ U).card = p.1.card - ra := by
      have := Finset.card_sdiff_add_card_inter p.1 U; omega
    have hsd2 : (p.2 \ U).card = p.1.card - rb := by
      have := Finset.card_sdiff_add_card_inter p.2 U; omega
    -- Lower bound the sum of Rfn x over hitting states: each hitting state has Rfn x ≥ rate512UB ra rb,
    -- and there are 2^(u - ra - rb) hitting states!
    have hhit_card : ((Finset.range (1 <<< u)).filter
        (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x)).card = 2 ^ (u - ra - rb) := by
      -- Biject with U.powerset.filter (p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U), which has size 2^(u - ra - rb)
      have hcard_eq : ((Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x)).card =
          (U.powerset.filter (fun S_U => p.1 ∩ U ⊆ S_U ∧ Disjoint (p.2 ∩ U) S_U)).card := by
        symm
        refine Finset.card_bij (fun S_U _ => maskOf f S_U) ?_ ?_ ?_
        · intro S_U hS
          have hS' := Finset.mem_filter.mp hS
          have hSinter : S_U ∩ U = S_U := Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS'.1)
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f S_U), ?_⟩
          rw [Bool.and_eq_true, submask_maskOf_iff, disjmask_maskOf_iff, hSinter]
          exact hS'.2
        · intro S₁ hS₁ S₂ hS₂ heq
          rw [← setOfMask_maskOf f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1),
              ← setOfMask_maskOf f (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1), heq]
        · intro x hx
          have hx' := Finset.mem_filter.mp hx
          have hxlt : x < 2 ^ u := by simpa [Nat.shiftLeft_eq] using Finset.mem_range.mp hx'.1
          have hmx := maskOf_setOfMask f hxlt
          have hSinter : setOfMask f x ∩ U = setOfMask f x :=
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp (setOfMask_mem_powerset f x))
          refine ⟨setOfMask f x, Finset.mem_filter.mpr ⟨setOfMask_mem_powerset f x, ?_⟩, hmx⟩
          have hcond := hx'.2
          rw [← hmx, Bool.and_eq_true, submask_maskOf_iff, disjmask_maskOf_iff, hSinter] at hcond
          exact hcond
      rw [hcard_eq]
      let R_rem := U \ ((p.1 ∩ U) ∪ (p.2 ∩ U))
      have hdisj_in : Disjoint (p.1 ∩ U) (p.2 ∩ U) :=
        (hdisj_F p hpF).mono Finset.inter_subset_left Finset.inter_subset_left
      have hR_card : R_rem.card = u - ra - rb := by
        have hsub : (p.1 ∩ U) ∪ (p.2 ∩ U) ⊆ U :=
          Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj_in,
          Finset.card_map, Finset.card_univ, Fintype.card_fin]
        omega
      rw [← hR_card, ← Finset.card_powerset R_rem]
      refine Finset.card_bij (fun S_U _ => S_U \ (p.1 ∩ U)) ?_ ?_ ?_
      · intro S_U hS
        have hS' := Finset.mem_filter.mp hS
        rw [Finset.mem_powerset]
        intro z hz
        have ⟨hzS, hzA⟩ := Finset.mem_sdiff.mp hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hS'.1 hzS, ?_⟩
        rw [Finset.mem_union]; rintro (h | h)
        · exact hzA h
        · exact Finset.disjoint_left.mp hS'.2.2 h hzS
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₁).2.1,
            ← Finset.sdiff_union_of_subset (Finset.mem_filter.mp hS₂).2.1, heq]
      · intro T hT
        have hTR : T ⊆ R_rem := Finset.mem_powerset.mp hT
        refine ⟨T ∪ (p.1 ∩ U), Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
          Finset.subset_union_right, ?_⟩, ?_⟩
        · exact Finset.union_subset (hTR.trans Finset.sdiff_subset) Finset.inter_subset_right
        · refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_left.mpr fun z hzB hzT =>
            (Finset.mem_sdiff.mp (hTR hzT)).2 (Finset.mem_union_right _ hzB), hdisj_in.symm⟩
        · have hTA : Disjoint T (p.1 ∩ U) := Finset.disjoint_left.mpr fun z hzT hzA =>
            (Finset.mem_sdiff.mp (hTR hzT)).2 (Finset.mem_union_left _ hzA)
          exact Finset.union_sdiff_cancel_right hTA
    have hsumR_ge : (2 ^ (u - ra - rb) * rate512UB ra rb : ℕ) ≤
        ∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x := by
      calc 2 ^ (u - ra - rb) * rate512UB ra rb
          = ∑ _x ∈ (Finset.range (1 <<< u)).filter
              (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), rate512UB ra rb := by
            rw [Finset.sum_const, hhit_card, smul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun x hx => by
            have hx' := Finset.mem_filter.mp hx
            have hxlt : x < 2 ^ u := by simpa [Nat.shiftLeft_eq] using Finset.mem_range.mp hx'.1
            have hcond := Bool.and_eq_true _ _ |>.mp hx'.2
            have hr := hR_rate x hxlt p.1 p.2 (hdisj_F p hpF) hcond.1 hcond.2 hA_ne hB_ne hA_cr hB_cr
            rwa [popc6_maskOf hu, popc6_maskOf hu] at hr
    have hch := choose_rate_512_le ra rb p.1.card hra1 hrb1 hsum6 ha3 hara harb
    have hch_pos : (0 : ℝ) < (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    have hpm : p.1.card + p.2.card ≤ m - 1 := by
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
      have hsub : p.1 ∪ p.2 ⊆ Finset.univ.erase i :=
        Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint (hdisj_F p hpF),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    have hpow_m : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) *
        (2 : ℝ) ^ (2 * p.1.card - ra - rb) * (2 : ℝ) ^ (ra + rb) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_u : (2 : ℝ) ^ u = (2 : ℝ) ^ (u - ra - rb) * (2 : ℝ) ^ (ra + rb) := by
      rw [← pow_add]; congr 1
      have hcardU : ra + rb ≤ u := by
        have hd : Disjoint (p.1 ∩ U) (p.2 ∩ U) :=
          (hdisj_F p hpF).mono Finset.inter_subset_left Finset.inter_subset_left
        have hc := Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right : (p.1 ∩ U) ∪ (p.2 ∩ U) ⊆ U)
        rw [Finset.card_union_of_disjoint hd, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
        exact hc
      omega
    dsimp only [term]
    rw [sum_powerset_R_eq_range]
    have hsumR_R : ((2 : ℝ) ^ (u - ra - rb)) * (rate512UB ra rb : ℝ) ≤
        ((∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) := by
      exact_mod_cast hsumR_ge
    have hch_R : (512 : ℝ) * (Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ) ≤
        (rate512UB ra rb : ℝ) * (2 : ℝ) ^ (2 * p.1.card - ra - rb) := by
      exact_mod_cast hch
    have hch_eq : (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) =
        (Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ) := by
      rw [hsd1, hsd2]; congr 2; omega
    have hden_pos : (0 : ℝ) < (Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ) * (2 : ℝ) ^ u := by
      rw [← hch_eq]; positivity
    have hstep1 : (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) *
        ((Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ) * (2 : ℝ) ^ u) ≤
        ((∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) *
          (2 : ℝ) ^ (m - 1) := by
      calc (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) *
            ((Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ) * (2 : ℝ) ^ u)
          = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ u *
            ((512 : ℝ) * (Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ)) := by ring
        _ ≤ (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ u *
            ((rate512UB ra rb : ℝ) * (2 : ℝ) ^ (2 * p.1.card - ra - rb)) := by
            gcongr
        _ = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ (2 * p.1.card - ra - rb) *
            (2 : ℝ) ^ (ra + rb) * ((2 : ℝ) ^ (u - ra - rb) * (rate512UB ra rb : ℝ)) := by
            rw [hpow_u]; ring
        _ = (2 : ℝ) ^ (m - 1) * ((2 : ℝ) ^ (u - ra - rb) * (rate512UB ra rb : ℝ)) := by
            rw [← hpow_m]
        _ ≤ (2 : ℝ) ^ (m - 1) * ((∑ x ∈ (Finset.range (1 <<< u)).filter
              (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) := by
            gcongr
        _ = _ := by ring
    have hgoal_rw : ((∑ x ∈ (Finset.range (1 <<< u)).filter
        (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) /
        (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) / (2 : ℝ) ^ u *
        (2 : ℝ) ^ (m - 1) =
        ((∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) *
          (2 : ℝ) ^ (m - 1) / ((Nat.choose (2 * p.1.card - ra - rb) (p.1.card - ra) : ℝ) * (2 : ℝ) ^ u) := by
      rw [hch_eq]; ring
    rw [hgoal_rw, le_div_iff₀ hden_pos]
    exact hstep1
  -- 2-4. Cells (0, 1), (1, 0), (1, 1) \ P0:
  have hcell_other : ∀ (L D : ℕ) (diff : ℤ) (req : ℕ) (nb : Bool),
      (L = 0 ∧ D = 1 ∧ diff = 1 ∧ req = c01Req ∧ nb = no21) ∨
      (L = 1 ∧ D = 0 ∧ diff = -1 ∧ req = c10Req ∧ nb = no21) ∨
      (L = 1 ∧ D = 1 ∧ diff = 0 ∧ req = c11Req ∧ nb = false) →
      (req : ℝ) / (2 : ℝ) ^ u *
        (∑ p ∈ (GridPairs g i L D) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) *
        (2 : ℝ) ^ (m - 1) ≤
      ∑ p ∈ (GridPairs g i L D) \ P0, term p := by
    intro L D diff req nb hcase
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpLD := (Finset.mem_sdiff.mp hp).1
    have hpF : p ∈ ℱ := Finset.mem_sdiff.mpr ⟨by
      simp only [GridBlock, Finset.mem_union]
      rcases hcase with ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ | ⟨rfl, rfl, _, _, _⟩
      · exact Or.inl (Or.inr hpLD)
      · exact Or.inr (Or.inl hpLD)
      · exact Or.inr (Or.inr hpLD), (Finset.mem_sdiff.mp hp).2⟩
    have ⟨_, _, _, _, hra1, hrb1, hsum6⟩ := hF_cross p hpF
    have hchk := hcheck_p p hpF
    set ra := (p.1 ∩ U).card
    set rb := (p.2 ∩ U).card
    have hara : ra ≤ p.1.card := Finset.card_le_card Finset.inter_subset_left
    have hbrb : rb ≤ p.2.card := Finset.card_le_card Finset.inter_subset_left
    have hsd1 : (p.1 \ U).card = p.1.card - ra := by
      have := Finset.card_sdiff_add_card_inter p.1 U; omega
    have hsd2 : (p.2 \ U).card = p.2.card - rb := by
      have := Finset.card_sdiff_add_card_inter p.2 U; omega
    have hge3p : 3 ≤ p.1.card + p.2.card := hge3 p (Finset.mem_sdiff.mp hpF).1
    have hab : (p.1.card : ℤ) - (p.2.card : ℤ) = diff := by
      have hd := (Finset.mem_filter.mp hpLD).2.2.1
      rcases hcase with ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ | ⟨rfl, rfl, rfl, _, _⟩ <;> omega
    have hdiff_cases : diff = 1 ∨ diff = -1 ∨ diff = 0 := by
      rcases hcase with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hmin0 : diff = 0 → 4 ≤ p.1.card + p.2.card := fun h0 => by
      have : p.1.card = p.2.card := by omega
      omega
    have hno21_1' : nb = true → diff = 1 → ra = 2 → rb = 1 → 5 ≤ p.1.card + p.2.card := by
      intro hnb hd1 hra2 hrb1'
      rcases hcase with ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩
      · exact hno21_1 hnb p hp hra2 hrb1'
      · omega
      · omega
    have hno21_m1' : nb = true → diff = -1 → ra = 1 → rb = 2 → 5 ≤ p.1.card + p.2.card := by
      intro hnb hdm1 hra1' hrb2
      rcases hcase with ⟨_, _, rfl, _, _⟩ | ⟨rfl, rfl, _, _, rfl⟩ | ⟨_, _, rfl, _, _⟩
      · omega
      · exact hno21_m1 hnb p hp hra1' hrb2
      · omega
    have hrat := choose_ratio_ge_fiveRuleLB diff hdiff_cases ra rb p.1.card p.2.card nb
      hra1 hrb1 hsum6 hara hbrb hab hge3p hmin0 hno21_1' hno21_m1'
    have hreq_le : req ≤ fiveRuleLB diff ra rb nb *
        (∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x) := by
      rcases hcase with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩
      · exact hchk.1
      · exact hchk.2.1
      · exact hchk.2.2
    have hmul_nat : req * Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card ≤
        (∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x) *
        Nat.choose (p.1.card + p.2.card) p.1.card := by
      rw [hsd1, hsd2]
      calc req * Nat.choose ((p.1.card - ra) + (p.2.card - rb)) (p.1.card - ra)
          ≤ (fiveRuleLB diff ra rb nb *
              (∑ x ∈ (Finset.range (1 <<< u)).filter
                (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x)) *
            Nat.choose ((p.1.card - ra) + (p.2.card - rb)) (p.1.card - ra) :=
            Nat.mul_le_mul_right _ hreq_le
        _ = (∑ x ∈ (Finset.range (1 <<< u)).filter
              (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x) *
            (fiveRuleLB diff ra rb nb * Nat.choose ((p.1.card - ra) + (p.2.card - rb)) (p.1.card - ra)) := by
            ring
        _ ≤ _ := Nat.mul_le_mul_left _ hrat
    dsimp only [term]
    rw [sum_powerset_R_eq_range]
    have hC1_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    have hC2_pos : (0 : ℝ) < (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
    have hmul_R : (req : ℝ) * (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) ≤
        ((∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) *
        (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by exact_mod_cast hmul_nat
    have hdiv_R : (req : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
        ((∑ x ∈ (Finset.range (1 <<< u)).filter
          (fun x => submask (maskOf f p.1) x && disjmask (maskOf f p.2) x), Rfn x : ℕ) : ℝ) /
        (Nat.choose ((p.1 \ U).card + (p.2 \ U).card) (p.1 \ U).card : ℝ) := by
      rw [div_le_div_iff₀ hC1_pos hC2_pos]; exact hmul_R
    have hscaled := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdiv_R h2u_pos.le) h2m_pos
    refine le_trans (le_of_eq ?_) hscaled
    ring
  have h01 := hcell_other 0 1 1 c01Req no21 (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)
  have h10 := hcell_other 1 0 (-1) c10Req no21 (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have h11 := hcell_other 1 1 0 c11Req false (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩))
  have hlhs_eq : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
      ((c01Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 0 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
       (c10Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 1 0) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
       (c11Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 1 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ))) *
        (2 : ℝ) ^ (m - 1) =
      (∑ p ∈ (GridPairs g i 0 0) \ P0, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
      ((c01Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 0 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) *
          (2 : ℝ) ^ (m - 1)) +
      ((c10Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 1 0) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) *
          (2 : ℝ) ^ (m - 1)) +
      ((c11Req : ℝ) / (2 : ℝ) ^ u *
          (∑ p ∈ (GridPairs g i 1 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) *
          (2 : ℝ) ^ (m - 1)) := by
    rw [Finset.mul_sum]; ring
  rw [hlhs_eq]
  calc _ ≤ (∑ p ∈ (GridPairs g i 0 0) \ P0, term p) +
           (∑ p ∈ (GridPairs g i 0 1) \ P0, term p) +
           (∑ p ∈ (GridPairs g i 1 0) \ P0, term p) +
           (∑ p ∈ (GridPairs g i 1 1) \ P0, term p) := add_le_add (add_le_add (add_le_add h00_le h01) h10) h11
    _ = ∑ p ∈ ℱ, term p := hsplit.symm
    _ ≤ _ := hsum_term

/-- Build an embedding `f : Fin u ↪ Fin m` onto `U` (`|U| = u`) mapping `0, 1 ↦ A₁` and `2, 3 ↦ B₁`,
so that `(maskOf f A₁, maskOf f B₁) = p1Mask = (3, 12)`. -/
private lemma exists_emb_of_p1 {m u : ℕ} {A₁ B₁ U : Finset (Fin m)}
    (hA₁ : A₁.card = 2) (hB₁ : B₁.card = 2) (hD₁ : Disjoint A₁ B₁)
    (hsub : A₁ ∪ B₁ ⊆ U) (hU : U.card = u) :
    ∃ f : Fin u ↪ Fin m, Finset.univ.map f = U ∧ maskOf f A₁ = 3 ∧ maskOf f B₁ = 12 := by
  classical
  have hu4 : 4 ≤ u := by
    have h4 : (A₁ ∪ B₁).card = 4 := by rw [Finset.card_union_of_disjoint hD₁, hA₁, hB₁]
    have := Finset.card_le_card hsub; omega
  obtain ⟨a0, a1, ha01, hA₁_eq⟩ := Finset.card_eq_two.mp hA₁
  obtain ⟨b0, b1, hb01, hB₁_eq⟩ := Finset.card_eq_two.mp hB₁
  set R := U \ (A₁ ∪ B₁)
  have hR_card : R.card = u - 4 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hD₁, hA₁, hB₁, hU]
  let eR : R ≃ Fin (u - 4) := Finset.equivFinOfCardEq hR_card
  let fn : Fin u → Fin m := fun k =>
    if h0 : (k : ℕ) = 0 then a0
    else if h1 : (k : ℕ) = 1 then a1
    else if h2 : (k : ℕ) = 2 then b0
    else if h3 : (k : ℕ) = 3 then b1
    else (eR.symm ⟨(k : ℕ) - 4, by omega⟩).val
  have hdisj_ab : a0 ≠ b0 ∧ a0 ≠ b1 ∧ a1 ≠ b0 ∧ a1 ≠ b1 := by
    have hd := Finset.disjoint_left.mp hD₁
    rw [hA₁_eq, hB₁_eq] at hd
    refine ⟨fun h => hd (a := a0) (by simp) (by simp [h]),
      fun h => hd (a := a0) (by simp) (by simp [h]),
      fun h => hd (a := a1) (by simp) (by simp [h]),
      fun h => hd (a := a1) (by simp) (by simp [h])⟩
  have hR_not_ab : ∀ r : R, r.val ≠ a0 ∧ r.val ≠ a1 ∧ r.val ≠ b0 ∧ r.val ≠ b1 := by
    intro r
    have hnot : r.val ∉ A₁ ∪ B₁ := (Finset.mem_sdiff.mp r.property).2
    rw [hA₁_eq, hB₁_eq] at hnot
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact ⟨hnot.1.1, hnot.1.2, hnot.2.1, hnot.2.2⟩
  have hinj : Function.Injective fn := by
    intro k₁ k₂ heq
    ext
    dsimp only [fn] at heq
    split_ifs at heq with h10 h20 h11 h21 h12 h22 h13 h23
    all_goals first
      | omega
      | exact absurd heq ha01
      | exact absurd heq ha01.symm
      | exact absurd heq hb01
      | exact absurd heq hb01.symm
      | exact absurd heq hdisj_ab.1
      | exact absurd heq hdisj_ab.1.symm
      | exact absurd heq hdisj_ab.2.1
      | exact absurd heq hdisj_ab.2.1.symm
      | exact absurd heq hdisj_ab.2.2.1
      | exact absurd heq hdisj_ab.2.2.1.symm
      | exact absurd heq hdisj_ab.2.2.2
      | exact absurd heq hdisj_ab.2.2.2.symm
      | (exfalso; have hr := hR_not_ab (eR.symm ⟨(k₂ : ℕ) - 4, by omega⟩)
         first | exact hr.1 heq.symm | exact hr.2.1 heq.symm | exact hr.2.2.1 heq.symm | exact hr.2.2.2 heq.symm)
      | (exfalso; have hr := hR_not_ab (eR.symm ⟨(k₁ : ℕ) - 4, by omega⟩)
         first | exact hr.1 heq | exact hr.2.1 heq | exact hr.2.2.1 heq | exact hr.2.2.2 heq)
      | (have hsub_eq : eR.symm ⟨(k₁ : ℕ) - 4, by omega⟩ = eR.symm ⟨(k₂ : ℕ) - 4, by omega⟩ := Subtype.ext heq
         have hfin := eR.symm.injective hsub_eq
         have hval := congrArg Fin.val hfin; dsimp only at hval; omega)
  let f : Fin u ↪ Fin m := ⟨fn, hinj⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · ext z
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      dsimp only [f, Function.Embedding.coeFn_mk, fn]
      split_ifs
      · exact hsub (Finset.mem_union_left _ (hA₁_eq ▸ by simp))
      · exact hsub (Finset.mem_union_left _ (hA₁_eq ▸ by simp))
      · exact hsub (Finset.mem_union_right _ (hB₁_eq ▸ by simp))
      · exact hsub (Finset.mem_union_right _ (hB₁_eq ▸ by simp))
      · exact (Finset.mem_sdiff.mp (eR.symm _).property).1
    · intro hz
      by_cases hzA : z ∈ A₁ ∪ B₁
      · rw [hA₁_eq, hB₁_eq] at hzA
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzA
        rcases hzA with (rfl | rfl) | (rfl | rfl)
        · exact ⟨⟨0, by omega⟩, by simp [f, fn]⟩
        · exact ⟨⟨1, by omega⟩, by simp [f, fn]⟩
        · exact ⟨⟨2, by omega⟩, by simp [f, fn]⟩
        · exact ⟨⟨3, by omega⟩, by simp [f, fn]⟩
      · have hzR : z ∈ R := Finset.mem_sdiff.mpr ⟨hz, hzA⟩
        let idx := eR ⟨z, hzR⟩
        have hidx_lt : (idx : ℕ) < u - 4 := idx.isLt
        refine ⟨⟨(idx : ℕ) + 4, by omega⟩, ?_⟩
        simp only [f, Function.Embedding.coeFn_mk, fn,
          show (idx : ℕ) + 4 ≠ 0 by omega, show (idx : ℕ) + 4 ≠ 1 by omega,
          show (idx : ℕ) + 4 ≠ 2 by omega, show (idx : ℕ) + 4 ≠ 3 by omega, ↓reduceDIte]
        have hfin : (⟨(idx : ℕ) + 4 - 4, by omega⟩ : Fin (u - 4)) = idx := by ext; simp
        rw [hfin]
        exact congrArg Subtype.val (eR.symm_apply_apply ⟨z, hzR⟩)
  · -- maskOf f A₁ = 3
    apply Nat.eq_of_testBit_eq; intro j
    rw [testBit_maskOf]
    by_cases hj : j < u
    · simp only [hj, ↓reduceDIte]
      by_cases hj0 : j = 0
      · subst hj0; have : f ⟨0, hj⟩ = a0 := by simp [f, fn]
        rw [this, hA₁_eq]; simp
      · by_cases hj1 : j = 1
        · subst hj1; have : f ⟨1, hj⟩ = a1 := by simp [f, fn]
          rw [this, hA₁_eq]; simp; decide
        · have hnot : f ⟨j, hj⟩ ∉ A₁ := by
            dsimp only [f, Function.Embedding.coeFn_mk, fn]
            rw [hA₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            split_ifs
            · exact ⟨hdisj_ab.1.symm, hdisj_ab.2.2.1.symm⟩
            · exact ⟨hdisj_ab.2.1.symm, hdisj_ab.2.2.2.symm⟩
            · exact ⟨(hR_not_ab _).1, (hR_not_ab _).2.1⟩
          rw [decide_eq_false hnot]
          have : (3 : ℕ).testBit j = false := Nat.testBit_lt_two_pow (by
            calc (3 : ℕ) < 2 ^ 2 := by decide
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
          exact this.symm
    · simp only [hj, ↓reduceDIte]
      have : (3 : ℕ).testBit j = false := Nat.testBit_lt_two_pow (by
        calc (3 : ℕ) < 2 ^ 4 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      exact this.symm
  · -- maskOf f B₁ = 12
    apply Nat.eq_of_testBit_eq; intro j
    rw [testBit_maskOf]
    by_cases hj : j < u
    · simp only [hj, ↓reduceDIte]
      by_cases hj2 : j = 2
      · subst hj2; have : f ⟨2, hj⟩ = b0 := by simp [f, fn]
        rw [this, hB₁_eq]; simp; decide
      · by_cases hj3 : j = 3
        · subst hj3; have : f ⟨3, hj⟩ = b1 := by simp [f, fn]
          rw [this, hB₁_eq]; simp; decide
        · have hnot : f ⟨j, hj⟩ ∉ B₁ := by
            dsimp only [f, Function.Embedding.coeFn_mk, fn]
            rw [hB₁_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            split_ifs
            · exact ⟨hdisj_ab.1, hdisj_ab.2.1⟩
            · exact ⟨hdisj_ab.2.2.1, hdisj_ab.2.2.2⟩
            · exact ⟨(hR_not_ab _).2.2.1, (hR_not_ab _).2.2.2⟩
          rw [decide_eq_false hnot]
          by_cases hjlt : j < 4
          · interval_cases j <;> first | exact absurd rfl hj2 | exact absurd rfl hj3 | decide
          · have : (12 : ℕ).testBit j = false := Nat.testBit_lt_two_pow (by
              calc (12 : ℕ) < 2 ^ 4 := by decide
                _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
            exact this.symm
    · simp only [hj, ↓reduceDIte]
      have : (12 : ℕ).testBit j = false := Nat.testBit_lt_two_pow (by
        calc (12 : ℕ) < 2 ^ 4 := by decide
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
      exact this.symm

/-- Bridge `no_swap_gridPairs` to `noSwapMask` on `Fin u` (`u ≤ 6`). -/
private lemma noSwapMask_of_gridPairs {m u : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (g : Fin (m + 1) → G)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0) (i : Fin m)
    (hu : u ≤ 6) (f : Fin u ↪ Fin m)
    {p q : Finset (Fin m) × Finset (Fin m)}
    (hp : p ∈ GridPairs g i 0 0) (hq : q ∈ GridPairs g i 0 0)
    (hpU : p.1 ⊆ Finset.univ.map f ∧ p.2 ⊆ Finset.univ.map f)
    (hqU : q.1 ⊆ Finset.univ.map f ∧ q.2 ⊆ Finset.univ.map f) :
    noSwapMask (maskOf f p.1, maskOf f p.2) (maskOf f q.1, maskOf f q.2) = true := by
  by_contra hfalse
  have hneg :
      (popc6 (maskOf f p.1 &&& (63 - maskOf f q.1)) = 1 ∧
       maskOf f p.1 &&& (63 - maskOf f q.1) = maskOf f q.2 &&& (63 - maskOf f p.2)) ∧
      popc6 (maskOf f q.1 &&& (63 - maskOf f p.1)) = 1 ∧
      maskOf f q.1 &&& (63 - maskOf f p.1) = maskOf f p.2 &&& (63 - maskOf f q.2) := by
    simp only [noSwapMask, Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, Bool.eq_false_iff,
      not_not] at hfalse
    exact ⟨hfalse.1.1, hfalse.1.2, hfalse.2⟩
  have hmask_sdiff : ∀ A B : Finset (Fin m), A ⊆ Finset.univ.map f → B ⊆ Finset.univ.map f →
      maskOf f (A \ B) = maskOf f A &&& (63 - maskOf f B) := by
    intro A B hAU hBU
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_maskOf, testBit_maskOf]
    by_cases hj : j < u
    · have hB64 : maskOf f B < 64 := lt_of_lt_of_le (maskOf_lt_two_pow f B) (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
      have h63 : (63 - maskOf f B).testBit j = !(maskOf f B).testBit j := by
        have hdec : ∀ (b : Fin 64) (k : Fin 6), (63 - (b : ℕ)).testBit k = !(b : ℕ).testBit k := by decide
        exact hdec ⟨maskOf f B, hB64⟩ ⟨j, by omega⟩
      rw [h63, testBit_maskOf]
      simp [hj, Finset.mem_sdiff]
    · simp [hj]
  have hs1 := hmask_sdiff p.1 q.1 hpU.1 hqU.1
  have hs2 := hmask_sdiff q.2 p.2 hqU.2 hpU.2
  have hs3 := hmask_sdiff q.1 p.1 hqU.1 hpU.1
  have hs4 := hmask_sdiff p.2 q.2 hpU.2 hqU.2
  rw [← hs1, ← hs2, ← hs3, ← hs4] at hneg
  rcases hneg with ⟨⟨hn1, hn2⟩, hn3, hn4⟩
  have hc1 : (p.1 \ q.1).card = 1 := by
    rw [popc6_maskOf hu, Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hpU.1)] at hn1
    exact hn1
  have hc3 : (q.1 \ p.1).card = 1 := by
    rw [popc6_maskOf hu, Finset.inter_eq_left.mpr (Finset.sdiff_subset.trans hqU.1)] at hn3
    exact hn3
  obtain ⟨x, hx1⟩ := Finset.card_eq_one.mp hc1
  obtain ⟨y, hy1⟩ := Finset.card_eq_one.mp hc3
  have hx2 : q.2 \ p.2 = {x} := by
    rw [← setOfMask_maskOf f (Finset.sdiff_subset.trans hqU.2), ← hn2,
      setOfMask_maskOf f (Finset.sdiff_subset.trans hpU.1), hx1]
  have hy2 : p.2 \ q.2 = {y} := by
    rw [← setOfMask_maskOf f (Finset.sdiff_subset.trans hpU.2), ← hn4,
      setOfMask_maskOf f (Finset.sdiff_subset.trans hqU.1), hy1]
  exact no_swap_gridPairs g hno2 i 0 0 hp hq hx1 hx2 hy1 hy2

private lemma choose_even_ge6_le_5_16 :
    ∀ k : ℕ, 3 ≤ k → 16 * Nat.choose (2 * k) k ≤ 5 * 2 ^ (2 * k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    have h1 : (t + 1) * Nat.choose (2 * t + 2) (t + 1) = (2 * t + 2) * Nat.choose (2 * t + 1) t := by
      have h := Nat.add_one_mul_choose_eq (2 * t + 1) t
      rw [show 2 * t + 1 + 1 = 2 * t + 2 by omega, mul_comm _ (t + 1)] at h
      exact h.symm
    have h2 : (t + 1) * Nat.choose (2 * t + 1) t = (2 * t + 1) * Nat.choose (2 * t) t := by
      have hsym : Nat.choose (2 * t + 1) t = Nat.choose (2 * t + 1) (t + 1) := by
        rw [← Nat.choose_symm (by omega : t ≤ 2 * t + 1)]; congr 1; omega
      rw [hsym]
      have h := Nat.add_one_mul_choose_eq (2 * t) t
      rw [mul_comm _ (t + 1)] at h; exact h.symm
    have h3 : (t + 1) * Nat.choose (2 * t + 2) (t + 1) = 2 * (2 * t + 1) * Nat.choose (2 * t) t := by
      have hm : (t + 1) * ((t + 1) * Nat.choose (2 * t + 2) (t + 1)) =
          (t + 1) * (2 * (2 * t + 1) * Nat.choose (2 * t) t) := by
        calc (t + 1) * ((t + 1) * Nat.choose (2 * t + 2) (t + 1))
            = (2 * t + 2) * ((t + 1) * Nat.choose (2 * t + 1) t) := by rw [h1]; ring
          _ = (2 * t + 2) * ((2 * t + 1) * Nat.choose (2 * t) t) := by rw [h2]
          _ = (t + 1) * (2 * (2 * t + 1) * Nat.choose (2 * t) t) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < t + 1) hm
    have hpow : 2 ^ (2 * (t + 1)) = 4 * 2 ^ (2 * t) := by
      rw [show 2 * (t + 1) = 2 * t + 2 by omega, pow_add]; ring
    rw [hpow]
    have hmul : (t + 1) * (16 * Nat.choose (2 * (t + 1)) (t + 1)) ≤ (t + 1) * (5 * (4 * 2 ^ (2 * t))) := by
      calc (t + 1) * (16 * Nat.choose (2 * (t + 1)) (t + 1))
          = 16 * ((t + 1) * Nat.choose (2 * t + 2) (t + 1)) := by rw [show 2 * (t + 1) = 2 * t + 2 by omega]; ring
        _ = 2 * (2 * t + 1) * (16 * Nat.choose (2 * t) t) := by rw [h3]; ring
        _ ≤ 2 * (2 * t + 1) * (5 * 2 ^ (2 * t)) := Nat.mul_le_mul_left _ ih
        _ ≤ 4 * (t + 1) * (5 * 2 ^ (2 * t)) := Nat.mul_le_mul_right _ (by omega)
        _ = (t + 1) * (5 * (4 * 2 ^ (2 * t))) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

set_option maxHeartbeats 2400000 in
/-- **Core Zero-Excess `B(0, 0)` Bound (`k ∈ {0, 1, 2, 3}`)**:
Under `NoTwoTorsionDiff`, `ord(a_i) ≥ 6`, and no `|A| + |B| ≤ 2` pairs in `B(0, 0)`:
`512 * c(0,0) + (101 * w(0,1) + 101 * w(1,0) + 10 * w(1,1)) * 2^(m-1) ≤ 160 * 2^(m-1)`. -/
theorem b00_twentythree_sixteenths_core {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h2a : 2 • diff g i ≠ 0) (h4a : 4 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ GridBlock g i 0 0, 3 ≤ p.1.card + p.2.card) :
    let wCell : ℕ → ℕ → ℝ := fun L D =>
      ∑ p ∈ GridPairs g i L D, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)
    512 * ((GridClass g i h2a 0 0).card : ℝ) +
      (101 * wCell 0 1 + 101 * wCell 1 0 + 10 * wCell 1 1) * (2 : ℝ) ^ (m - 1) ≤
      160 * (2 : ℝ) ^ (m - 1) := by
  classical
  intro wCell
  set P22 := (GridPairs g i 0 0).filter (fun p => p.1.card = 2)
  have hP22_sub_cd1 : P22 ⊆ CD1Pairs22 g i := by
    intro p hp
    have hp00 := (Finset.mem_filter.mp hp).1
    have hp2 := (Finset.mem_filter.mp hp).2
    have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
    have hdisj := (Finset.mem_filter.mp hp00).2.1
    have hdiff := (Finset.mem_filter.mp hp00).2.2.1
    have heq := (Finset.mem_filter.mp hp00).2.2.2
    simp only [CD1Pairs22, CD1Pairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hmem, hdisj, by omega, by omega, by omega, by simpa using heq⟩, hp2, by omega⟩
  have hk_le3 : P22.card ≤ 3 :=
    le_trans (Finset.card_le_card hP22_sub_cd1) (card_cd1Pairs22_le_three g hg i hno2 h4a)
  have hc00_le_sum : ((GridClass g i h2a 0 0).card : ℝ) ≤
      ∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) := by
    have h := card_gridClass_le_sum_subcubes g hg i h2a 0 0
    exact_mod_cast h
  -- Global B(0,0) bound: 512 * ∑_{P00} 2^(m-1-a-b) + 160*(w01+w10+w11)*2^(m-1) ≤ (160 + 16/3 * k)*2^(m-1)
  have hglobal : 512 * (∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
      160 * (wCell 0 1 + wCell 1 0 + wCell 1 1) * (2 : ℝ) ^ (m - 1) ≤
      (160 + (16 / 3 : ℝ) * (P22.card : ℝ)) * (2 : ℝ) ^ (m - 1) := by
    have hB00 : wCell 0 0 + wCell 0 1 + wCell 1 0 + wCell 1 1 ≤ 1 := by
      have hb := gridBlock_bollobas g hg i 0 0
      have hd0001 := gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)
      have hd1011 := gridPairs_disjoint_of_ne_D g i 1 0 1 (by decide)
      have hdL : Disjoint (GridPairs g i 0 0 ∪ GridPairs g i 0 1)
          (GridPairs g i 1 0 ∪ GridPairs g i 1 1) := by
        rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
        exact ⟨⟨gridPairs_disjoint_of_L_succ g i h2a 0 0 0, gridPairs_disjoint_of_L_succ g i h2a 0 0 1⟩,
          ⟨gridPairs_disjoint_of_L_succ g i h2a 0 1 0, gridPairs_disjoint_of_L_succ g i h2a 0 1 1⟩⟩
      unfold GridBlock at hb
      rw [Finset.sum_union hdL, Finset.sum_union hd0001, Finset.sum_union hd1011] at hb
      linarith
    have hsplit_00 : ∑ p ∈ GridPairs g i 0 0, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) ≤
        160 * wCell 0 0 * (2 : ℝ) ^ (m - 1) + (16 / 3 : ℝ) * (P22.card : ℝ) * (2 : ℝ) ^ (m - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (GridPairs g i 0 0) (fun p => p.1.card = 2)]
      have h1 : ∑ p ∈ P22, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) =
          (32 : ℝ) * (P22.card : ℝ) * (2 : ℝ) ^ (m - 1) := by
        have hterm : ∀ p ∈ P22, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) =
            (32 : ℝ) * (2 : ℝ) ^ (m - 1) := by
          intro p hp
          have hp00 := (Finset.mem_filter.mp hp).1
          have hp2 := (Finset.mem_filter.mp hp).2
          have hdiff := (Finset.mem_filter.mp hp00).2.2.1
          have hp2' : p.2.card = 2 := by omega
          have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * 16 := by
            have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            rw [this, ← pow_add]; congr 1
            have hpm : p.1.card + p.2.card ≤ m - 1 := by
              have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
              have hc := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
              rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hp00).2.1,
                Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
              exact hc
            omega
          rw [hpow]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      have hw_P22 : ∑ p ∈ P22, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) =
          (1 / 6 : ℝ) * (P22.card : ℝ) := by
        have hterm : ∀ p ∈ P22, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) = 1 / 6 := by
          intro p hp
          have hp00 := (Finset.mem_filter.mp hp).1
          have hp2 := (Finset.mem_filter.mp hp).2
          have hdiff := (Finset.mem_filter.mp hp00).2.2.1
          rw [hp2, show p.2.card = 2 by omega, show Nat.choose (2 + 2) 2 = 6 by decide]; norm_num
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      have h2 : ∑ p ∈ (GridPairs g i 0 0).filter (fun p => ¬ p.1.card = 2),
          (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) ≤
          160 * (∑ p ∈ (GridPairs g i 0 0).filter (fun p => ¬ p.1.card = 2),
            (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) * (2 : ℝ) ^ (m - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp00 := (Finset.mem_filter.mp hp).1
        have hpne2 := (Finset.mem_filter.mp hp).2
        have hdiff := (Finset.mem_filter.mp hp00).2.2.1
        have hge3p : 3 ≤ p.1.card + p.2.card := hge3 p (by simp [GridBlock, hp00])
        have ha3 : 3 ≤ p.1.card := by omega
        have hab : p.1.card = p.2.card := by omega
        have hch : (16 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤
            5 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
          have := choose_even_ge6_le_5_16 p.1.card ha3
          rw [show p.1.card + p.2.card = 2 * p.1.card by omega]
          exact_mod_cast this
        have hch_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
        have hpm : p.1.card + p.2.card ≤ m - 1 := by
          have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
          have hc := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
          rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hp00).2.1,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc
          exact hc
        have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card) := by
          rw [← pow_add]; congr 1; omega
        rw [show 160 * (1 / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) * (2 : ℝ) ^ (m - 1) =
            160 * (2 : ℝ) ^ (m - 1) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) by ring,
          le_div_iff₀ hch_pos, hpow]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) by positivity]
      have hw_split : wCell 0 0 = (1 / 6 : ℝ) * (P22.card : ℝ) +
          ∑ p ∈ (GridPairs g i 0 0).filter (fun p => ¬ p.1.card = 2),
            (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
        dsimp only [wCell]
        rw [← Finset.sum_filter_add_sum_filter_not (GridPairs g i 0 0) (fun p => p.1.card = 2), hw_P22]
      rw [h1, hw_split]
      linarith
    rw [Finset.mul_sum]
    have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
    nlinarith
  have hw01_nn : 0 ≤ wCell 0 1 := Finset.sum_nonneg fun _ _ => by positivity
  have hw10_nn : 0 ≤ wCell 1 0 := Finset.sum_nonneg fun _ _ => by positivity
  have hw11_nn : 0 ≤ wCell 1 1 := Finset.sum_nonneg fun _ _ => by positivity
  have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
  -- Split by k = P22.card ∈ {0, 1, 2, 3}!
  have hk_cases : P22.card = 0 ∨ P22.card = 1 ∨ P22.card = 2 ∨ P22.card = 3 := by omega
  rcases hk_cases with hk0 | hk1 | hk2 | hk3
  · -- k = 0: hglobal gives 512 * c00 + 160 * (w01 + w10 + w11) * h ≤ 160 * h!
    rw [hk0] at hglobal; push_cast at hglobal
    nlinarith
  · -- k = 1: P22 = {p1}, U = p1.1 ∪ p1.2 (|U| = 4)
    obtain ⟨p1, hp1_eq⟩ := Finset.card_eq_one.mp hk1
    have hp1_mem : p1 ∈ P22 := hp1_eq ▸ Finset.mem_singleton_self p1
    have hp1_00 : p1 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hp1_mem).1
    have hp1_a2 : p1.1.card = 2 := (Finset.mem_filter.mp hp1_mem).2
    have hp1_b2 : p1.2.card = 2 := by have := (Finset.mem_filter.mp hp1_00).2.2.1; omega
    have hp1_disj : Disjoint p1.1 p1.2 := (Finset.mem_filter.mp hp1_00).2.1
    set U := p1.1 ∪ p1.2
    have hU_card : U.card = 4 := by rw [Finset.card_union_of_disjoint hp1_disj, hp1_a2, hp1_b2]
    obtain ⟨f, hf_map, hf_a, hf_b⟩ := exists_emb_of_p1 hp1_a2 hp1_b2 hp1_disj subset_rfl hU_card
    have hp1_mask : (maskOf f p1.1, maskOf f p1.2) = p1Mask := Prod.ext hf_a hf_b
    have hp1_subcube : (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p1.1.card - p1.2.card) = (32 : ℝ) * (2 : ℝ) ^ (m - 1) := by
      have hpm : p1.1.card + p1.2.card ≤ m - 1 := by
        have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp1_00).1
        have hc := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
        rw [Finset.card_union_of_disjoint hp1_disj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at hc; exact hc
      have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p1.1.card - p1.2.card) * 16 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]; congr 1; omega
      rw [hpow]; ring
    by_cases hq_ex : (∃ q ∈ GridPairs g i 0 1, q.1 ⊆ U ∧ q.2 ⊆ U ∧ q.1.card = 2 ∧ q.2.card = 1) ∨
        (∃ q ∈ GridPairs g i 1 0, q.1 ⊆ U ∧ q.2 ⊆ U ∧ q.1.card = 1 ∧ q.2.card = 2)
    · -- Subcase 1b: P0 = {p1, q} on U (|U| = 4), use certK1b_true!
      obtain ⟨q, hq_cell, hq_sub1, hq_sub2, hq_cards⟩ :
          ∃ q, (q ∈ GridPairs g i 0 1 ∨ q ∈ GridPairs g i 1 0) ∧
            q.1 ⊆ U ∧ q.2 ⊆ U ∧ ((q.1.card = 2 ∧ q.2.card = 1) ∨ (q.1.card = 1 ∧ q.2.card = 2)) := by
        rcases hq_ex with ⟨q, hq, h1, h2, h3, h4⟩ | ⟨q, hq, h1, h2, h3, h4⟩
        · exact ⟨q, Or.inl hq, h1, h2, Or.inl ⟨h3, h4⟩⟩
        · exact ⟨q, Or.inr hq, h1, h2, Or.inr ⟨h3, h4⟩⟩
      have hq_ne_p1 : q ≠ p1 := by
        intro h; subst h
        rcases hq_cell with h01 | h10
        · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) hp1_00 h01
        · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) hp1_00 h10
      set P0 : Finset (Finset (Fin m) × Finset (Fin m)) := {p1, q}
      set qm := (maskOf f q.1, maskOf f q.2)
      set Rfn := stateRMaskUnif 4 [p1Mask, qm] 480
      have hqm1_lt : qm.1 < 16 := maskOf_lt_two_pow f q.1
      have hqm2_lt : qm.2 < 16 := maskOf_lt_two_pow f q.2
      have hqm_disj : disjmask qm.1 qm.2 = true := by
        rw [disjmask_maskOf_iff]
        have hdq : Disjoint q.1 q.2 := by
          rcases hq_cell with h | h <;> exact (Finset.mem_filter.mp h).2.1
        exact hdq.mono Finset.inter_subset_left Finset.inter_subset_left
      have hqm_pop : ((popc6 qm.1 == 2 && popc6 qm.2 == 1) || (popc6 qm.1 == 1 && popc6 qm.2 == 2)) = true := by
        rw [popc6_maskOf (by decide), popc6_maskOf (by decide), hf_map,
          Finset.inter_eq_left.mpr hq_sub1, Finset.inter_eq_left.mpr hq_sub2]
        rcases hq_cards with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have hqm_cross : crossMask p1Mask qm = true := by
        rw [← hp1_mask]; unfold crossMask
        rw [Bool.and_eq_true, interNE_maskOf_iff, interNE_maskOf_iff, hf_map,
          Finset.inter_eq_left.mpr Finset.subset_union_left,
          Finset.inter_eq_left.mpr Finset.subset_union_right,
          Finset.inter_eq_left.mpr hq_sub1, Finset.inter_eq_left.mpr hq_sub2]
        have hc12 : ¬ Disjoint q.2 p1.1 ∧ ¬ Disjoint p1.2 q.1 := by
          rcases hq_cell with h01 | h10
          · exact ⟨gridBlock_cross_nonempty g hg i h01 hp1_00 (by omega) (by omega) (Or.inr hq_ne_p1),
                   gridBlock_cross_nonempty g hg i hp1_00 h01 (by omega) (by omega) (Or.inr hq_ne_p1.symm)⟩
          · exact ⟨gridBlock_cross_nonempty g hg i h10 hp1_00 (by omega) (by omega) (Or.inr hq_ne_p1),
                   gridBlock_cross_nonempty g hg i hp1_00 h10 (by omega) (by omega) (Or.inr hq_ne_p1.symm)⟩
        constructor
        · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hc12.1
          exact ⟨z, Finset.mem_inter.mpr ⟨hz2, hz1⟩⟩
        · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hc12.2
          exact ⟨z, Finset.mem_inter.mpr ⟨hz2, hz1⟩⟩
      have hcert := certK1b_true
      unfold certK1b at hcert
      have h1 := List.all_eq_true.mp hcert qm.1 (List.mem_range.mpr hqm1_lt)
      have h2 := List.all_eq_true.mp h1 qm.2 (List.mem_range.mpr hqm2_lt)
      simp only [hqm_disj, hqm_pop, hqm_cross, Bool.not_true, Bool.or_self, Bool.false_eq_true,
        ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2
      have hbr := per_state_cert_bridge g hg i hm h2a hge3 (by decide : 4 ≤ 6) f P0
        ⟨p1, by simp [P0]⟩
        (by intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
            · simp [GridBlock, hp1_00]
            · rw [Finset.mem_singleton.mp hr']; rcases hq_cell with h | h <;> simp [GridBlock, h])
        (by intro r hr; rw [hf_map]; rcases Finset.mem_insert.mp hr with rfl | hr'
            · exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩
            · rw [Finset.mem_singleton.mp hr']; exact ⟨hq_sub1, hq_sub2⟩)
        (by intro r hr hr2
            have : r ∈ P22 := Finset.mem_filter.mpr ⟨hr, hr2⟩
            rw [hp1_eq, Finset.mem_singleton] at this; subst this; simp [P0])
        [p1Mask, qm]
        (by intro pm hpm; rcases List.mem_cons.mp hpm with rfl | hpm'
            · exact ⟨p1, by simp [P0], hp1_mask.symm⟩
            · rw [List.mem_singleton.mp hpm']; exact ⟨q, by simp [P0], rfl⟩)
        (by intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
            · simp [hp1_mask]
            · rw [Finset.mem_singleton.mp hr']; simp [qm])
        Rfn
        (fun x hx A B hD hAh hBh _ _ hcrA hcrB => stateRMaskUnif_ge_rate512UB f [p1Mask, qm] hx A B hD hAh hBh hcrA hcrB)
        false (by intro h; cases h) (by intro h; cases h) (101 * 16) (101 * 16) (10 * 16) h2.2
      -- Add back p1 (32 * h) and q (101/3 * h) to hbr!
      have hsum00_eq : ∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) =
          (2 : ℝ) ^ (m - 1 - p1.1.card - p1.2.card) +
          ∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) := by
        have hs : GridPairs g i 0 0 = insert p1 ((GridPairs g i 0 0) \ P0) := by
          ext r; simp only [Finset.mem_insert, Finset.mem_sdiff, P0, Finset.mem_singleton]
          constructor
          · intro hr; by_cases hr1 : r = p1; · exact Or.inl hr1
            refine Or.inr ⟨hr, fun h => ?_⟩
            rcases h with rfl | rfl; · exact hr1 rfl
            rcases hq_cell with h01 | h10
            · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) hr h01
            · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) hr h10
          · rintro (rfl | ⟨hr, _⟩); exact hp1_00; exact hr
        conv_lhs => rw [hs, Finset.sum_insert (fun h => (Finset.mem_sdiff.mp h).2 (by simp [P0]))]
      have hq_wt : (1 : ℝ) / (Nat.choose (q.1.card + q.2.card) q.1.card : ℝ) = 1 / 3 := by
        rcases hq_cards with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
      have hw11_eq : (GridPairs g i 1 1) \ P0 = GridPairs g i 1 1 := by
        ext r; simp only [Finset.mem_sdiff, P0, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
        intro hr; rintro (rfl | rfl)
        · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 1) hp1_00 hr
        · rcases hq_cell with h01 | h10
          · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 1 1) h01 hr
          · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 1 0 1 (by decide)) h10 hr
      have hw01_10 : wCell 0 1 + wCell 1 0 = (1 / 3 : ℝ) +
          (∑ p ∈ (GridPairs g i 0 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
          (∑ p ∈ (GridPairs g i 1 0) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) := by
        dsimp only [wCell]
        rcases hq_cell with h01 | h10
        · have hs01 : GridPairs g i 0 1 = insert q ((GridPairs g i 0 1) \ P0) := by
            ext r; simp only [Finset.mem_insert, Finset.mem_sdiff, P0, Finset.mem_singleton]
            constructor
            · intro hr; by_cases hrq : r = q; · exact Or.inl hrq
              refine Or.inr ⟨hr, fun h => ?_⟩
              rcases h with rfl | rfl
              · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) hp1_00 hr
              · exact hrq rfl
            · rintro (rfl | ⟨hr, _⟩); exact h01; exact hr
          have hs10 : (GridPairs g i 1 0) \ P0 = GridPairs g i 1 0 := by
            ext r; simp only [Finset.mem_sdiff, P0, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
            intro hr; rintro (rfl | rfl)
            · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) hp1_00 hr
            · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 1 0) h01 hr
          conv_lhs => rw [hs01, Finset.sum_insert (fun h => (Finset.mem_sdiff.mp h).2 (by simp [P0])), hq_wt, ← hs10]
        · have hs10 : GridPairs g i 1 0 = insert q ((GridPairs g i 1 0) \ P0) := by
            ext r; simp only [Finset.mem_insert, Finset.mem_sdiff, P0, Finset.mem_singleton]
            constructor
            · intro hr; by_cases hrq : r = q; · exact Or.inl hrq
              refine Or.inr ⟨hr, fun h => ?_⟩
              rcases h with rfl | rfl
              · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) hp1_00 hr
              · exact hrq rfl
            · rintro (rfl | ⟨hr, _⟩); exact h10; exact hr
          have hs01 : (GridPairs g i 0 1) \ P0 = GridPairs g i 0 1 := by
            ext r; simp only [Finset.mem_sdiff, P0, Finset.mem_insert, Finset.mem_singleton, and_iff_left_iff_imp]
            intro hr; rintro (rfl | rfl)
            · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) hp1_00 hr
            · exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 1 0) hr h10
          conv_lhs => rw [hs10, Finset.sum_insert (fun h => (Finset.mem_sdiff.mp h).2 (by simp [P0])), hq_wt, ← hs01]
          ring
      have htot_R : (3 : ℝ) * (512 + ∑ x ∈ Finset.range (1 <<< 4), (Rfn x : ℝ)) + 101 * 16 ≤ 3 * 160 * 16 := by
        have h := h2.1
        rw [foldl_totR_eq] at h
        exact_mod_cast h
      rw [hw11_eq] at hbr
      have hsum00_mul : 512 * (∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) =
          32 * (2 : ℝ) ^ (m - 1) + 512 * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) := by
        rw [hsum00_eq, mul_add, hp1_subcube]
      have hbr' : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (101 * (∑ p ∈ (GridPairs g i 0 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
           101 * (∑ p ∈ (GridPairs g i 1 0) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
           10 * wCell 1 1) * (2 : ℝ) ^ (m - 1) ≤
          ((∑ x ∈ Finset.range (1 <<< 4), (Rfn x : ℝ)) / 16) * (2 : ℝ) ^ (m - 1) := by
        have h101 : ((101 * 16 : ℕ) : ℝ) / (2 : ℝ) ^ 4 = 101 := by norm_num
        have h10 : ((10 * 16 : ℕ) : ℝ) / (2 : ℝ) ^ 4 = 10 := by norm_num
        have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
        rw [h101, h10, h16] at hbr
        exact hbr
      have hsc : (32 : ℝ) + (101 : ℝ) / 3 + (∑ x ∈ Finset.range (1 <<< 4), (Rfn x : ℝ)) / 16 ≤ 160 := by
        have h16 : (1 <<< 4 : ℕ) = 16 := by decide
        rw [h16] at htot_R ⊢
        push_cast at htot_R ⊢
        linarith [htot_R]
      have hmul := mul_le_mul_of_nonneg_right hsc h2m_nn
      have hcomb : 512 * (∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (101 * wCell 0 1 + 101 * wCell 1 0 + 10 * wCell 1 1) * (2 : ℝ) ^ (m - 1) =
          (32 + 101 / 3) * (2 : ℝ) ^ (m - 1) +
          (512 * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
           (101 * (∑ p ∈ (GridPairs g i 0 1) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
            101 * (∑ p ∈ (GridPairs g i 1 0) \ P0, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)) +
            10 * wCell 1 1) * (2 : ℝ) ^ (m - 1)) := by
        rw [hsum00_mul, show 101 * wCell 0 1 + 101 * wCell 1 0 = 101 * (wCell 0 1 + wCell 1 0) by ring, hw01_10]
        ring
      linarith [hcomb, hbr', hmul]
    · -- Subcase 1a: no (2,1) in (0,1) and no (1,2) in (1,0) inside U => certK1a_true!
      push Not at hq_ex
      set P0 : Finset (Finset (Fin m) × Finset (Fin m)) := {p1}
      set Rfn := stateRMask 4 [p1Mask]
      have hcert := certK1a_true
      unfold certK1a at hcert
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
      have hbr := per_state_cert_bridge g hg i hm h2a hge3 (by decide : 4 ≤ 6) f P0
        ⟨p1, by simp [P0]⟩
        (by intro r hr; rw [Finset.mem_singleton.mp hr]; simp [GridBlock, hp1_00])
        (by intro r hr; rw [Finset.mem_singleton.mp hr, hf_map]; exact ⟨Finset.subset_union_left, Finset.subset_union_right⟩)
        (by intro r hr hr2; have : r ∈ P22 := Finset.mem_filter.mpr ⟨hr, hr2⟩
            rw [hp1_eq, Finset.mem_singleton] at this; subst this; simp [P0])
        [p1Mask]
        (by intro pm hpm; rw [List.mem_singleton.mp hpm]; exact ⟨p1, by simp [P0], hp1_mask.symm⟩)
        (by intro r hr; rw [Finset.mem_singleton.mp hr]; simp [hp1_mask])
        Rfn
        (fun x hx A B _ hAh hBh hAne hBne hcrA hcrB =>
          stateRMask_ge_rate512UB (by decide : 4 ≤ 6) f [p1Mask] (by decide) hx A B hAh hBh hAne hBne hcrA hcrB)
        true
        (by intro _ r hr hr1 hr2
            have hr01 := (Finset.mem_sdiff.mp hr).1
            have hdiff := (Finset.mem_filter.mp hr01).2.2.1
            have hr1_le : 2 ≤ r.1.card := hr1 ▸ Finset.card_le_card Finset.inter_subset_left
            have hr2_le : 1 ≤ r.2.card := hr2 ▸ Finset.card_le_card Finset.inter_subset_left
            by_contra hlt
            have h1eq : r.1.card = 2 := by omega
            have h2eq : r.2.card = 1 := by omega
            have hsub1 : r.1 ⊆ U := by
              dsimp only [U]; rw [← hf_map]
              exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hr1, h1eq]))
            have hsub2 : r.2 ⊆ U := by
              dsimp only [U]; rw [← hf_map]
              exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hr2, h2eq]))
            exact hq_ex.1 r hr01 hsub1 hsub2 h1eq h2eq)
        (by intro _ r hr hr1 hr2
            have hr10 := (Finset.mem_sdiff.mp hr).1
            have hdiff := (Finset.mem_filter.mp hr10).2.2.1
            have hr1_le : 1 ≤ r.1.card := hr1 ▸ Finset.card_le_card Finset.inter_subset_left
            have hr2_le : 2 ≤ r.2.card := hr2 ▸ Finset.card_le_card Finset.inter_subset_left
            by_contra hlt
            have h1eq : r.1.card = 1 := by omega
            have h2eq : r.2.card = 2 := by omega
            have hsub1 : r.1 ⊆ U := by
              dsimp only [U]; rw [← hf_map]
              exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hr1, h1eq]))
            have hsub2 : r.2 ⊆ U := by
              dsimp only [U]; rw [← hf_map]
              exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hr2, h2eq]))
            exact hq_ex.2 r hr10 hsub1 hsub2 h1eq h2eq)
        (101 * 16) (101 * 16) (10 * 16) hcert.2
      have htot_R : (512 : ℝ) + ∑ x ∈ Finset.range (1 <<< 4), (Rfn x : ℝ) ≤ 160 * 16 := by
        have h := hcert.1; rw [foldl_totR_eq] at h; exact_mod_cast h
      have hsum00_eq : ∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) =
          (2 : ℝ) ^ (m - 1 - p1.1.card - p1.2.card) +
          ∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) := by
        have hs : GridPairs g i 0 0 = insert p1 ((GridPairs g i 0 0) \ P0) := by
          ext r; simp only [Finset.mem_insert, Finset.mem_sdiff, P0, Finset.mem_singleton]
          constructor
          · intro hr; by_cases hr1 : r = p1; exact Or.inl hr1; exact Or.inr ⟨hr, hr1⟩
          · rintro (rfl | ⟨hr, _⟩); exact hp1_00; exact hr
        conv_lhs => rw [hs, Finset.sum_insert (fun h => (Finset.mem_sdiff.mp h).2 (by simp [P0]))]
      have hs01 : (GridPairs g i 0 1) \ P0 = GridPairs g i 0 1 := by
        ext r; simp only [Finset.mem_sdiff, P0, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro hr rfl; exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) hp1_00 hr
      have hs10 : (GridPairs g i 1 0) \ P0 = GridPairs g i 1 0 := by
        ext r; simp only [Finset.mem_sdiff, P0, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro hr rfl; exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) hp1_00 hr
      have hs11 : (GridPairs g i 1 1) \ P0 = GridPairs g i 1 1 := by
        ext r; simp only [Finset.mem_sdiff, P0, Finset.mem_singleton, and_iff_left_iff_imp]
        rintro hr rfl; exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 1) hp1_00 hr
      rw [hs01, hs10, hs11] at hbr
      have hbr' : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (101 * wCell 0 1 + 101 * wCell 1 0 + 10 * wCell 1 1) * (2 : ℝ) ^ (m - 1) ≤
          ((∑ x ∈ Finset.range (1 <<< 4), (Rfn x : ℝ)) / 16) * (2 : ℝ) ^ (m - 1) := by
        have h101 : ((101 * 16 : ℕ) : ℝ) / (2 : ℝ) ^ 4 = 101 := by norm_num
        have h10 : ((10 * 16 : ℕ) : ℝ) / (2 : ℝ) ^ 4 = 10 := by norm_num
        have h16 : (2 : ℝ) ^ 4 = 16 := by norm_num
        rw [h101, h10, h16] at hbr; exact hbr
      have hsum00_mul : 512 * (∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) =
          32 * (2 : ℝ) ^ (m - 1) + 512 * (∑ p ∈ (GridPairs g i 0 0) \ P0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) := by
        rw [hsum00_eq, mul_add, hp1_subcube]
      nlinarith
  · -- k = 2: P22 = {p1, p2}, U = p1.1 ∪ p1.2 ∪ p2.1 ∪ p2.2 (u ∈ {4, 5, 6})
    obtain ⟨p1, p2, h12_ne, hP22_eq⟩ := Finset.card_eq_two.mp hk2
    have hp1_mem : p1 ∈ P22 := hP22_eq ▸ by simp
    have hp2_mem : p2 ∈ P22 := hP22_eq ▸ by simp
    have hp1_00 : p1 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hp1_mem).1
    have hp2_00 : p2 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hp2_mem).1
    have hp1_a2 : p1.1.card = 2 := (Finset.mem_filter.mp hp1_mem).2
    have hp2_a2 : p2.1.card = 2 := (Finset.mem_filter.mp hp2_mem).2
    have hp1_b2 : p1.2.card = 2 := by have := (Finset.mem_filter.mp hp1_00).2.2.1; omega
    have hp2_b2 : p2.2.card = 2 := by have := (Finset.mem_filter.mp hp2_00).2.2.1; omega
    have hp1_D : Disjoint p1.1 p1.2 := (Finset.mem_filter.mp hp1_00).2.1
    have hp2_D : Disjoint p2.1 p2.2 := (Finset.mem_filter.mp hp2_00).2.1
    have hcr12 : (p1.1 ∩ p2.2).Nonempty := by
      obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.mp (gridBlock_cross_nonempty g hg i hp2_00 hp1_00 (by omega) (by omega) (Or.inr h12_ne.symm))
      exact ⟨z, Finset.mem_inter.mpr ⟨h2, h1⟩⟩
    have hcr21 : (p2.1 ∩ p1.2).Nonempty := by
      obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.mp (gridBlock_cross_nonempty g hg i hp1_00 hp2_00 (by omega) (by omega) (Or.inr h12_ne))
      exact ⟨z, Finset.mem_inter.mpr ⟨h2, h1⟩⟩
    set U := (p1.1 ∪ p1.2) ∪ (p2.1 ∪ p2.2)
    set u := U.card
    have hu_le6 : u ≤ 6 := two_22_union_le_six hp1_a2 hp1_b2 hp2_a2 hp2_b2 hp1_D hp2_D hcr12 hcr21
    have hu_ge4 : 4 ≤ u := by
      have h4 : (p1.1 ∪ p1.2).card = 4 := by rw [Finset.card_union_of_disjoint hp1_D, hp1_a2, hp1_b2]
      have hle := Finset.card_le_card (Finset.subset_union_left : p1.1 ∪ p1.2 ⊆ U)
      rw [h4] at hle; exact hle
    obtain ⟨f, hf_map, hf_a, hf_b⟩ := exists_emb_of_p1 (U := U) hp1_a2 hp1_b2 hp1_D Finset.subset_union_left rfl
    have hp1_mask : (maskOf f p1.1, maskOf f p1.2) = p1Mask := Prod.ext hf_a hf_b
    set pm2 := (maskOf f p2.1, maskOf f p2.2)
    have hpm2_ne : pm2 ≠ p1Mask := by
      intro h
      apply h12_ne
      have h1 : p2.1 = p1.1 :=
        (setOfMask_maskOf f (hf_map.symm ▸ (Finset.subset_union_left.trans Finset.subset_union_right))).symm.trans
          ((congrArg (setOfMask f) ((congrArg Prod.fst h).trans hf_a.symm)).trans
            (setOfMask_maskOf f (hf_map.symm ▸ (Finset.subset_union_left.trans Finset.subset_union_left))))
      have h2 : p2.2 = p1.2 :=
        (setOfMask_maskOf f (hf_map.symm ▸ (Finset.subset_union_right.trans Finset.subset_union_right))).symm.trans
          ((congrArg (setOfMask f) ((congrArg Prod.snd h).trans hf_b.symm)).trans
            (setOfMask_maskOf f (hf_map.symm ▸ (Finset.subset_union_right.trans Finset.subset_union_left))))
      exact Prod.ext h1.symm h2.symm
    have hpm2_in : pm2 ∈ all22Masks u := by
      unfold all22Masks
      rw [List.mem_flatMap]
      refine ⟨pm2.1, List.mem_range.mpr (by rw [Nat.shiftLeft_eq, one_mul]; exact maskOf_lt_two_pow f p2.1), ?_⟩
      have hp2a : popc6 pm2.1 = 2 := by
        rw [popc6_maskOf hu_le6, hf_map, Finset.inter_eq_left.mpr (Finset.subset_union_left.trans Finset.subset_union_right), hp2_a2]
      have hp2b : popc6 pm2.2 = 2 := by
        rw [popc6_maskOf hu_le6, hf_map, Finset.inter_eq_left.mpr (Finset.subset_union_right.trans Finset.subset_union_right), hp2_b2]
      have hpd : disjmask pm2.1 pm2.2 = true := by
        rw [disjmask_maskOf_iff]; exact hp2_D.mono Finset.inter_subset_left Finset.inter_subset_left
      simp only [hp2a, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
      exact ⟨pm2.2, List.mem_range.mpr (by rw [Nat.shiftLeft_eq, one_mul]; exact maskOf_lt_two_pow f p2.2),
        by simp [hp2b, hpd]⟩
    have hunion_full : (15 ||| pm2.1 ||| pm2.2) = (1 <<< u) - 1 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_or, Nat.testBit_or, testBit_maskOf, testBit_maskOf]
      have h15_eq : (15 : ℕ) = maskOf f p1.1 ||| maskOf f p1.2 := by rw [hf_a, hf_b]; decide
      rw [h15_eq, Nat.testBit_or, testBit_maskOf, testBit_maskOf]
      by_cases hj : j < u
      · have hfull_t : ((1 <<< u) - 1).testBit j = true := by
          have hdec : ∀ u' ≤ 6, ∀ k : Fin 6, (k : ℕ) < u' → ((1 <<< u') - 1).testBit k = true := by decide
          exact hdec u hu_le6 ⟨j, by omega⟩ hj
        rw [hfull_t]
        have hmemU : f ⟨j, hj⟩ ∈ U := by
          have hm0 : f ⟨j, hj⟩ ∈ Finset.univ.map f := Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
          rwa [hf_map] at hm0
        have hjU : j < U.card := hj
        simp only [hjU, ↓reduceDIte]
        simp only [U, Finset.mem_union] at hmemU
        rcases hmemU with (h | h) | (h | h) <;> simp [h]
      · have hfull_f : ((1 <<< u) - 1).testBit j = false :=
          Nat.testBit_lt_two_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos u) (by decide)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hjU : ¬ j < U.card := hj
        simp [hfull_f, hjU]
    have hcr_mask : crossMask p1Mask pm2 = true := by
      rw [← hp1_mask]; unfold crossMask
      rw [Bool.and_eq_true, interNE_maskOf_iff, interNE_maskOf_iff, hf_map,
        Finset.inter_eq_left.mpr (Finset.subset_union_left.trans Finset.subset_union_left),
        Finset.inter_eq_left.mpr (Finset.subset_union_right.trans Finset.subset_union_left),
        Finset.inter_eq_left.mpr (Finset.subset_union_left.trans Finset.subset_union_right),
        Finset.inter_eq_left.mpr (Finset.subset_union_right.trans Finset.subset_union_right)]
      exact ⟨hcr12, hcr21⟩
    have hns_mask : noSwapMask p1Mask pm2 = true := by
      rw [← hp1_mask]
      exact noSwapMask_of_gridPairs g hno2 i hu_le6 f hp1_00 hp2_00
        ⟨hf_map.symm ▸ Finset.subset_union_left.trans Finset.subset_union_left,
         hf_map.symm ▸ Finset.subset_union_right.trans Finset.subset_union_left⟩
        ⟨hf_map.symm ▸ Finset.subset_union_left.trans Finset.subset_union_right,
         hf_map.symm ▸ Finset.subset_union_right.trans Finset.subset_union_right⟩
    have hcert_u : certK2For u = true := by
      have h := certK2_true; unfold certK2 at h
      simp only [Bool.and_eq_true] at h
      interval_cases u
      · exact h.1.1
      · exact h.1.2
      · exact h.2
    unfold certK2For at hcert_u
    have h2 := List.all_eq_true.mp hcert_u pm2 hpm2_in
    simp only [beq_false_of_ne hpm2_ne, hunion_full, bne_self_eq_false, hcr_mask, hns_mask,
      Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h2
    set Rfn := stateRMask u [p1Mask, pm2]
    have hsum00_eq : 512 * (∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) =
        64 * (2 : ℝ) ^ (m - 1) + 512 * (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) := by
      have hpart : ∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) =
          (∑ p ∈ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hP22_sum : 512 * (∑ p ∈ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) = 64 * (2 : ℝ) ^ (m - 1) := by
        rw [Finset.mul_sum]
        have hterm : ∀ p ∈ P22, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) = 32 * (2 : ℝ) ^ (m - 1) := by
          intro p hp
          have hp00 := (Finset.mem_filter.mp hp).1; have hp2 := (Finset.mem_filter.mp hp).2
          have hdiff := (Finset.mem_filter.mp hp00).2.2.1
          have hpm : p.1.card + p.2.card ≤ m - 1 := by
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
            have hc := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
            rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hp00).2.1,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc; exact hc
          have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * 16 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]; congr 1; omega
          rw [hpow]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hk2, nsmul_eq_mul]; ring
      rw [hpart, mul_add, hP22_sum]
    have hs01 : (GridPairs g i 0 1) \ P22 = GridPairs g i 0 1 := by
      ext r; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]; intro hr h22
      exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) (Finset.mem_filter.mp h22).1 hr
    have hs10 : (GridPairs g i 1 0) \ P22 = GridPairs g i 1 0 := by
      ext r; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]; intro hr h22
      exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) (Finset.mem_filter.mp h22).1 hr
    have hs11 : (GridPairs g i 1 1) \ P22 = GridPairs g i 1 1 := by
      ext r; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]; intro hr h22
      exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 1) (Finset.mem_filter.mp h22).1 hr
    have hP22_subB : P22 ⊆ GridBlock g i 0 0 := fun r hr => by
      simp [GridBlock, (Finset.mem_filter.mp hr).1]
    have hP22_supp : ∀ r ∈ P22, r.1 ⊆ Finset.univ.map f ∧ r.2 ⊆ Finset.univ.map f := by
      intro r hr; rw [hf_map, hP22_eq] at *; rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact ⟨Finset.subset_union_left.trans Finset.subset_union_left,
               Finset.subset_union_right.trans Finset.subset_union_left⟩
      · rw [Finset.mem_singleton.mp hr']
        exact ⟨Finset.subset_union_left.trans Finset.subset_union_right,
               Finset.subset_union_right.trans Finset.subset_union_right⟩
    have hcov_eq : ((512 * 2 * (1 <<< (u - 4)) : ℕ) : ℝ) / (2 : ℝ) ^ u = 64 := by
      have h1 : (1 <<< (u - 4) : ℕ) = 2 ^ (u - 4) := by simp [Nat.shiftLeft_eq]
      rw [h1]; push_cast
      have hpow : (2 : ℝ) ^ u = (2 : ℝ) ^ (u - 4) * 16 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]; congr 1; omega
      rw [hpow]; field_simp; ring
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    have hlim_eq : ((1 <<< u : ℕ) : ℝ) = (2 : ℝ) ^ u := by simp [Nat.shiftLeft_eq]
    rcases h2 with ⟨hrhs, hchk⟩ | ⟨hrhs, hchk⟩
    · -- Direct pass!
      have hbr := per_state_cert_bridge g hg i hm h2a hge3 hu_le6 f P22 ⟨p1, hp1_mem⟩ hP22_subB hP22_supp
        (fun r hr hr2 => Finset.mem_filter.mpr ⟨hr, hr2⟩) [p1Mask, pm2]
        (by intro pm hpm; rcases List.mem_cons.mp hpm with rfl | hpm'
            · exact ⟨p1, hp1_mem, hp1_mask.symm⟩
            · rw [List.mem_singleton.mp hpm']; exact ⟨p2, hp2_mem, rfl⟩)
        (by intro r hr; rw [hP22_eq] at hr; rcases Finset.mem_insert.mp hr with rfl | hr'
            · simp [hp1_mask]
            · rw [Finset.mem_singleton.mp hr']; simp [pm2])
        Rfn (fun x hx A B _ hAh hBh hAne hBne hcrA hcrB =>
          stateRMask_ge_rate512UB hu_le6 f [p1Mask, pm2] (by simp) hx A B hAh hBh hAne hBne hcrA hcrB)
        false (by intro h; cases h) (by intro h; cases h)
        (101 * (1 <<< u)) (101 * (1 <<< u)) (10 * (1 <<< u)) hchk
      rw [hs01, hs10, hs11] at hbr
      have hrhs_R : ((512 * 2 * (1 <<< (u - 4)) : ℕ) : ℝ) + ∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ) ≤ 160 * (2 : ℝ) ^ u := by
        rw [foldl_totR_eq] at hrhs
        have hr : ((512 * 2 * (1 <<< (u - 4)) + ∑ x ∈ Finset.range (1 <<< u), Rfn x : ℕ) : ℝ) ≤
            ((160 * (1 <<< u) : ℕ) : ℝ) := by exact_mod_cast hrhs
        push_cast at hr ⊢
        rw [hlim_eq] at hr; exact hr
      have hdiv : (64 : ℝ) + (∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u ≤ 160 := by
        rw [← hcov_eq, ← add_div, div_le_iff₀ h2u_pos]; linarith
      have hbr' : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (101 * wCell 0 1 + 101 * wCell 1 0 + 10 * wCell 1 1) * (2 : ℝ) ^ (m - 1) ≤
          ((∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) * (2 : ℝ) ^ (m - 1) := by
        have h101 : ((101 * (1 <<< u) : ℕ) : ℝ) / (2 : ℝ) ^ u = 101 := by
          push_cast; rw [hlim_eq]; field_simp
        have h10 : ((10 * (1 <<< u) : ℕ) : ℝ) / (2 : ℝ) ^ u = 10 := by
          push_cast; rw [hlim_eq]; field_simp
        rw [h101, h10] at hbr; exact hbr
      nlinarith
    · -- Half-blend (1/2 per-state + 1/2 global)!
      have hbr := per_state_cert_bridge g hg i hm h2a hge3 hu_le6 f P22 ⟨p1, hp1_mem⟩ hP22_subB hP22_supp
        (fun r hr hr2 => Finset.mem_filter.mpr ⟨hr, hr2⟩) [p1Mask, pm2]
        (by intro pm hpm; rcases List.mem_cons.mp hpm with rfl | hpm'
            · exact ⟨p1, hp1_mem, hp1_mask.symm⟩
            · rw [List.mem_singleton.mp hpm']; exact ⟨p2, hp2_mem, rfl⟩)
        (by intro r hr; rw [hP22_eq] at hr; rcases Finset.mem_insert.mp hr with rfl | hr'
            · simp [hp1_mask]
            · rw [Finset.mem_singleton.mp hr']; simp [pm2])
        Rfn (fun x hx A B _ hAh hBh hAne hBne hcrA hcrB =>
          stateRMask_ge_rate512UB hu_le6 f [p1Mask, pm2] (by simp) hx A B hAh hBh hAne hBne hcrA hcrB)
        false (by intro h; cases h) (by intro h; cases h)
        (42 * (1 <<< u)) (42 * (1 <<< u)) 0 hchk
      rw [hs01, hs10, hs11] at hbr
      have hrhs_R : 3 * (((512 * 2 * (1 <<< (u - 4)) : ℕ) : ℝ) + ∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) ≤ 448 * (2 : ℝ) ^ u := by
        rw [foldl_totR_eq] at hrhs
        have hr : ((3 * (512 * 2 * (1 <<< (u - 4)) + ∑ x ∈ Finset.range (1 <<< u), Rfn x) : ℕ) : ℝ) ≤
            ((448 * (1 <<< u) : ℕ) : ℝ) := by exact_mod_cast hrhs
        push_cast at hr ⊢
        rw [hlim_eq] at hr; exact hr
      have hdiv : 3 * ((64 : ℝ) + (∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) ≤ 448 := by
        rw [← hcov_eq, ← add_div, mul_div_assoc', div_le_iff₀ h2u_pos]; linarith
      have hbr' : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (42 * wCell 0 1 + 42 * wCell 1 0) * (2 : ℝ) ^ (m - 1) ≤
          ((∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) * (2 : ℝ) ^ (m - 1) := by
        have h42 : ((42 * (1 <<< u) : ℕ) : ℝ) / (2 : ℝ) ^ u = 42 := by
          push_cast; rw [hlim_eq]; field_simp
        rw [h42] at hbr; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hbr; exact hbr
      rw [hk2] at hglobal; push_cast at hglobal
      nlinarith
  · -- k = 3: P22 = {p1, p2, p3}, U = union (u ∈ {4, 5, 6}), certK3_true!
    obtain ⟨p1, p2, p3, h12_ne, h13_ne, h23_ne, hP22_eq⟩ := Finset.card_eq_three.mp hk3
    have hp1_mem : p1 ∈ P22 := hP22_eq ▸ by simp
    have hp2_mem : p2 ∈ P22 := hP22_eq ▸ by simp
    have hp3_mem : p3 ∈ P22 := hP22_eq ▸ by simp
    have hp1_00 : p1 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hp1_mem).1
    have hp2_00 : p2 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hp2_mem).1
    have hp3_00 : p3 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hp3_mem).1
    have hp1_a2 : p1.1.card = 2 := (Finset.mem_filter.mp hp1_mem).2
    have hp2_a2 : p2.1.card = 2 := (Finset.mem_filter.mp hp2_mem).2
    have hp3_a2 : p3.1.card = 2 := (Finset.mem_filter.mp hp3_mem).2
    have hp1_b2 : p1.2.card = 2 := by have := (Finset.mem_filter.mp hp1_00).2.2.1; omega
    have hp2_b2 : p2.2.card = 2 := by have := (Finset.mem_filter.mp hp2_00).2.2.1; omega
    have hp3_b2 : p3.2.card = 2 := by have := (Finset.mem_filter.mp hp3_00).2.2.1; omega
    have hp1_D : Disjoint p1.1 p1.2 := (Finset.mem_filter.mp hp1_00).2.1
    have hp2_D : Disjoint p2.1 p2.2 := (Finset.mem_filter.mp hp2_00).2.1
    have hp3_D : Disjoint p3.1 p3.2 := (Finset.mem_filter.mp hp3_00).2.1
    have hcr : ∀ {q r}, q ∈ GridPairs g i 0 0 → r ∈ GridPairs g i 0 0 → q ≠ r → (q.1 ∩ r.2).Nonempty := by
      intro q r hq hr hne
      obtain ⟨z, h1, h2⟩ := Finset.not_disjoint_iff.mp (gridBlock_cross_nonempty g hg i hr hq (by omega) (by omega) (Or.inr hne.symm))
      exact ⟨z, Finset.mem_inter.mpr ⟨h2, h1⟩⟩
    set U := (p1.1 ∪ p1.2) ∪ (p2.1 ∪ p2.2) ∪ (p3.1 ∪ p3.2)
    set u := U.card
    have hu_le6 : u ≤ 6 := three_noswap_22_union_le_six g hno2 i hp1_00 hp2_00 hp3_00
      ⟨hp1_a2, hp1_b2⟩ ⟨hp2_a2, hp2_b2⟩ ⟨hp3_a2, hp3_b2⟩
      (hcr hp1_00 hp2_00 h12_ne) (hcr hp2_00 hp1_00 h12_ne.symm)
      (hcr hp1_00 hp3_00 h13_ne) (hcr hp3_00 hp1_00 h13_ne.symm)
      (hcr hp2_00 hp3_00 h23_ne) (hcr hp3_00 hp2_00 h23_ne.symm)
    have hu_ge4 : 4 ≤ u := by
      have h4 : (p1.1 ∪ p1.2).card = 4 := by rw [Finset.card_union_of_disjoint hp1_D, hp1_a2, hp1_b2]
      have := Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left : p1.1 ∪ p1.2 ⊆ U); omega
    obtain ⟨f, hf_map, hf_a, hf_b⟩ := exists_emb_of_p1 (U := U) hp1_a2 hp1_b2 hp1_D
      (Finset.subset_union_left.trans Finset.subset_union_left) rfl
    have hp1_mask : (maskOf f p1.1, maskOf f p1.2) = p1Mask := Prod.ext hf_a hf_b
    -- Order (q2, q3) from {p2, p3} so that mask(q2) < mask(q3) lexicographically!
    have hmask_inj_U : ∀ {q r : Finset (Fin m) × Finset (Fin m)},
        q.1 ⊆ U → q.2 ⊆ U → r.1 ⊆ U → r.2 ⊆ U →
        (maskOf f q.1, maskOf f q.2) = (maskOf f r.1, maskOf f r.2) → q = r := by
      intro q r hq1 hq2 hr1 hr2 heq
      have h1 : q.1 = r.1 :=
        (setOfMask_maskOf f (hf_map.symm ▸ hq1)).symm.trans
          ((congrArg (setOfMask f) (congrArg Prod.fst heq)).trans
            (setOfMask_maskOf f (hf_map.symm ▸ hr1)))
      have h2 : q.2 = r.2 :=
        (setOfMask_maskOf f (hf_map.symm ▸ hq2)).symm.trans
          ((congrArg (setOfMask f) (congrArg Prod.snd heq)).trans
            (setOfMask_maskOf f (hf_map.symm ▸ hr2)))
      exact Prod.ext h1 h2
    have hP22_supp : ∀ r ∈ P22, r.1 ⊆ U ∧ r.2 ⊆ U := by
      intro r hr; rw [hP22_eq] at hr
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left),
               Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
      · rcases Finset.mem_insert.mp hr' with rfl | hr''
        · exact ⟨Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left),
                 Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)⟩
        · rw [Finset.mem_singleton.mp hr'']
          exact ⟨Finset.subset_union_left.trans Finset.subset_union_right,
                 Finset.subset_union_right.trans Finset.subset_union_right⟩
    have hlex : ∃ q2 q3, ({p1, q2, q3} : Finset _) = P22 ∧ q2 ∈ P22 ∧ q3 ∈ P22 ∧
        p1 ≠ q2 ∧ p1 ≠ q3 ∧ q2 ≠ q3 ∧
        (maskOf f q2.1 < maskOf f q3.1 ∨ (maskOf f q2.1 = maskOf f q3.1 ∧ maskOf f q2.2 < maskOf f q3.2)) := by
      have h23_m : (maskOf f p2.1, maskOf f p2.2) ≠ (maskOf f p3.1, maskOf f p3.2) := fun h =>
        h23_ne (hmask_inj_U (hP22_supp p2 hp2_mem).1 (hP22_supp p2 hp2_mem).2
          (hP22_supp p3 hp3_mem).1 (hP22_supp p3 hp3_mem).2 h)
      by_cases hlt : maskOf f p2.1 < maskOf f p3.1 ∨ (maskOf f p2.1 = maskOf f p3.1 ∧ maskOf f p2.2 < maskOf f p3.2)
      · exact ⟨p2, p3, hP22_eq.symm, hp2_mem, hp3_mem, h12_ne, h13_ne, h23_ne, hlt⟩
      · refine ⟨p3, p2, ?_, hp3_mem, hp2_mem, h13_ne, h12_ne, h23_ne.symm, ?_⟩
        · rw [hP22_eq]; ext r; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · have hne_ab : maskOf f p2.1 ≠ maskOf f p3.1 ∨ maskOf f p2.2 ≠ maskOf f p3.2 := by
            by_contra h; push Not at h; exact h23_m (Prod.ext h.1 h.2)
          omega
    obtain ⟨q2, q3, hP_eq, hq2_mem, hq3_mem, h1q2, h1q3, hq23, hq_lex⟩ := hlex
    have hq2_00 : q2 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hq2_mem).1
    have hq3_00 : q3 ∈ GridPairs g i 0 0 := (Finset.mem_filter.mp hq3_mem).1
    set qm2 := (maskOf f q2.1, maskOf f q2.2)
    set qm3 := (maskOf f q3.1, maskOf f q3.2)
    have hqm_in : ∀ q (hq : q ∈ P22), p1 ≠ q →
        (maskOf f q.1, maskOf f q.2) ∈ (all22Masks u).filter (fun p => p != p1Mask && crossMask p1Mask p && noSwapMask p1Mask p) := by
      intro q hq h1q
      have hq00 := (Finset.mem_filter.mp hq).1
      have hqa2 := (Finset.mem_filter.mp hq).2
      have hqb2 : q.2.card = 2 := by have := (Finset.mem_filter.mp hq00).2.2.1; omega
      have hqD := (Finset.mem_filter.mp hq00).2.1
      have hqU := hP22_supp q hq
      have hne : (maskOf f q.1, maskOf f q.2) ≠ p1Mask := fun h => h1q (hmask_inj_U
        (hP22_supp p1 hp1_mem).1 (hP22_supp p1 hp1_mem).2 hqU.1 hqU.2 (hp1_mask.trans h.symm))
      have hin_all : (maskOf f q.1, maskOf f q.2) ∈ all22Masks u := by
        unfold all22Masks; rw [List.mem_flatMap]
        refine ⟨maskOf f q.1, List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f q.1), ?_⟩
        have hpa : popc6 (maskOf f q.1) = 2 := by rw [popc6_maskOf hu_le6, hf_map, Finset.inter_eq_left.mpr hqU.1, hqa2]
        have hpb : popc6 (maskOf f q.2) = 2 := by rw [popc6_maskOf hu_le6, hf_map, Finset.inter_eq_left.mpr hqU.2, hqb2]
        have hpd : disjmask (maskOf f q.1) (maskOf f q.2) = true := by
          rw [disjmask_maskOf_iff]; exact hqD.mono Finset.inter_subset_left Finset.inter_subset_left
        simp only [hpa, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.mem_filterMap]
        exact ⟨maskOf f q.2, List.mem_range.mpr (by simpa [Nat.shiftLeft_eq] using maskOf_lt_two_pow f q.2), by simp [hpb, hpd]⟩
      have hcm : crossMask p1Mask (maskOf f q.1, maskOf f q.2) = true := by
        rw [← hp1_mask]; unfold crossMask
        rw [Bool.and_eq_true, interNE_maskOf_iff, interNE_maskOf_iff, hf_map,
          Finset.inter_eq_left.mpr (hP22_supp p1 hp1_mem).1, Finset.inter_eq_left.mpr (hP22_supp p1 hp1_mem).2,
          Finset.inter_eq_left.mpr hqU.1, Finset.inter_eq_left.mpr hqU.2]
        exact ⟨hcr hp1_00 hq00 h1q, hcr hq00 hp1_00 h1q.symm⟩
      have hns : noSwapMask p1Mask (maskOf f q.1, maskOf f q.2) = true := by
        rw [← hp1_mask]
        exact noSwapMask_of_gridPairs g hno2 i hu_le6 f hp1_00 hq00
          ⟨hf_map.symm ▸ (hP22_supp p1 hp1_mem).1, hf_map.symm ▸ (hP22_supp p1 hp1_mem).2⟩
          ⟨hf_map.symm ▸ hqU.1, hf_map.symm ▸ hqU.2⟩
      rw [List.mem_filter]; exact ⟨hin_all, by simp [bne_iff_ne.mpr hne, hcm, hns]⟩
    have hunion_full : (15 ||| qm2.1 ||| qm2.2 ||| qm3.1 ||| qm3.2) = (1 <<< u) - 1 := by
      have hU_eq : U = (p1.1 ∪ p1.2) ∪ (q2.1 ∪ q2.2) ∪ (q3.1 ∪ q3.2) := by
        have hq23_set : ({p2, p3} : Finset _) = {q2, q3} := by
          ext r
          have hmem := congrArg (r ∈ ·) (hP22_eq.symm.trans hP_eq.symm)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          by_cases hr1 : r = p1
          · subst hr1; exact ⟨fun h => by rcases h with h | h; exact absurd h h12_ne; exact absurd h h13_ne,
              fun h => by rcases h with h | h; exact absurd h h1q2; exact absurd h h1q3⟩
          · tauto
        have hpair : (p2 = q2 ∧ p3 = q3) ∨ (p2 = q3 ∧ p3 = q2) := by
          have hp2' : p2 ∈ ({q2, q3} : Finset _) := hq23_set ▸ by simp
          have hp3' : p3 ∈ ({q2, q3} : Finset _) := hq23_set ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp2' hp3'
          rcases hp2' with rfl | rfl <;> rcases hp3' with h | h
          · exact absurd h.symm h23_ne
          · exact Or.inl ⟨rfl, h⟩
          · exact Or.inr ⟨rfl, h⟩
          · exact absurd h.symm h23_ne
        rcases hpair with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · dsimp only [U]; rw [h2, h3]
        · dsimp only [U]; rw [h2, h3, Finset.union_right_comm]
      apply Nat.eq_of_testBit_eq; intro j
      have h15_eq : (15 : ℕ) = maskOf f p1.1 ||| maskOf f p1.2 := by rw [hf_a, hf_b]; decide
      rw [h15_eq]; simp only [qm2, qm3, Nat.testBit_or, testBit_maskOf]
      by_cases hj : j < u
      · have hfull_t : ((1 <<< u) - 1).testBit j = true := by
          have hdec : ∀ u' ≤ 6, ∀ k : Fin 6, (k : ℕ) < u' → ((1 <<< u') - 1).testBit k = true := by decide
          exact hdec u hu_le6 ⟨j, by omega⟩ hj
        rw [hfull_t]
        have hmemU : f ⟨j, hj⟩ ∈ U := by
          have hm0 : f ⟨j, hj⟩ ∈ Finset.univ.map f := Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩
          rwa [hf_map] at hm0
        let x0 : Fin m := f ⟨j, hj⟩
        have hmemU' : x0 ∈ U := hmemU
        rw [hU_eq] at hmemU'; simp only [Finset.mem_union] at hmemU'
        have hjU : j < U.card := hj
        simp only [hjU, ↓reduceDIte]
        change ((((((decide (x0 ∈ p1.1) || decide (x0 ∈ p1.2)) || decide (x0 ∈ q2.1)) ||
          decide (x0 ∈ q2.2)) || decide (x0 ∈ q3.1)) || decide (x0 ∈ q3.2))) = true
        rcases hmemU' with ((h | h) | (h | h)) | (h | h) <;> simp [h]
      · have hfull_f : ((1 <<< u) - 1).testBit j = false :=
          Nat.testBit_lt_two_pow (by rw [Nat.shiftLeft_eq, one_mul]; exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos u) (by decide)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        have hjU : ¬ j < U.card := hj
        simp [hfull_f, hjU]
    have hcr23_m : crossMask qm2 qm3 = true := by
      unfold crossMask
      rw [Bool.and_eq_true, interNE_maskOf_iff, interNE_maskOf_iff, hf_map,
        Finset.inter_eq_left.mpr (hP22_supp q2 hq2_mem).1, Finset.inter_eq_left.mpr (hP22_supp q2 hq2_mem).2,
        Finset.inter_eq_left.mpr (hP22_supp q3 hq3_mem).1, Finset.inter_eq_left.mpr (hP22_supp q3 hq3_mem).2]
      exact ⟨hcr hq2_00 hq3_00 hq23, hcr hq3_00 hq2_00 hq23.symm⟩
    have hns23_m : noSwapMask qm2 qm3 = true :=
      noSwapMask_of_gridPairs g hno2 i hu_le6 f hq2_00 hq3_00
        ⟨hf_map.symm ▸ (hP22_supp q2 hq2_mem).1, hf_map.symm ▸ (hP22_supp q2 hq2_mem).2⟩
        ⟨hf_map.symm ▸ (hP22_supp q3 hq3_mem).1, hf_map.symm ▸ (hP22_supp q3 hq3_mem).2⟩
    have hcert_u : certK3For u = true := by
      have h := certK3_true; unfold certK3 at h
      simp only [Bool.and_eq_true] at h
      interval_cases u
      · exact h.1.1
      · exact h.1.2
      · exact h.2
    unfold certK3For at hcert_u
    have h1 := List.all_eq_true.mp hcert_u qm2 (hqm_in q2 hq2_mem h1q2)
    have h2 := List.all_eq_true.mp h1 qm3 (hqm_in q3 hq3_mem h1q3)
    have hnot_ge : (qm2.1 > qm3.1 || (qm2.1 == qm3.1 && qm2.2 >= qm3.2)) = false := by
      rw [Bool.or_eq_false_iff, Bool.and_eq_false_iff]
      simp only [decide_eq_false_iff_not, gt_iff_lt, not_lt, ge_iff_le, not_le, qm2, qm3]
      rcases hq_lex with hlt | ⟨heq, hlt⟩
      · exact ⟨by omega, Or.inl (by simp [Nat.ne_of_lt hlt])⟩
      · exact ⟨by omega, Or.inr hlt⟩
    simp only [hnot_ge, hunion_full, bne_self_eq_false, hcr23_m, hns23_m, Bool.not_true,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h2
    set Rfn := stateRMask u [p1Mask, qm2, qm3]
    have hsum00_eq : 512 * (∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) =
        96 * (2 : ℝ) ^ (m - 1) + 512 * (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) := by
      have hpart : ∑ p ∈ GridPairs g i 0 0, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) =
          (∑ p ∈ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
      have hP22_sum : 512 * (∑ p ∈ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) = 96 * (2 : ℝ) ^ (m - 1) := by
        rw [Finset.mul_sum]
        have hterm : ∀ p ∈ P22, (512 : ℝ) * (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) = 32 * (2 : ℝ) ^ (m - 1) := by
          intro p hp
          have hp00 := (Finset.mem_filter.mp hp).1; have hp2 := (Finset.mem_filter.mp hp).2
          have hdiff := (Finset.mem_filter.mp hp00).2.2.1
          have hpm : p.1.card + p.2.card ≤ m - 1 := by
            have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp00).1
            have hc := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
            rw [Finset.card_union_of_disjoint (Finset.mem_filter.mp hp00).2.1,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hc; exact hc
          have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * 16 := by
            rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]; congr 1; omega
          rw [hpow]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hk3, nsmul_eq_mul]; ring
      rw [hpart, mul_add, hP22_sum]
    have hs01 : (GridPairs g i 0 1) \ P22 = GridPairs g i 0 1 := by
      ext r; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]; intro hr h22
      exact Finset.disjoint_left.mp (gridPairs_disjoint_of_ne_D g i 0 0 1 (by decide)) (Finset.mem_filter.mp h22).1 hr
    have hs10 : (GridPairs g i 1 0) \ P22 = GridPairs g i 1 0 := by
      ext r; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]; intro hr h22
      exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 0) (Finset.mem_filter.mp h22).1 hr
    have hs11 : (GridPairs g i 1 1) \ P22 = GridPairs g i 1 1 := by
      ext r; simp only [Finset.mem_sdiff, and_iff_left_iff_imp]; intro hr h22
      exact Finset.disjoint_left.mp (gridPairs_disjoint_of_L_succ g i h2a 0 0 1) (Finset.mem_filter.mp h22).1 hr
    have hP22_subB : P22 ⊆ GridBlock g i 0 0 := fun r hr => by simp [GridBlock, (Finset.mem_filter.mp hr).1]
    have hcov_eq : ((512 * 3 * (1 <<< (u - 4)) : ℕ) : ℝ) / (2 : ℝ) ^ u = 96 := by
      have h1 : (1 <<< (u - 4) : ℕ) = 2 ^ (u - 4) := by simp [Nat.shiftLeft_eq]
      rw [h1]; push_cast
      have hpow : (2 : ℝ) ^ u = (2 : ℝ) ^ (u - 4) * 16 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_add]; congr 1; omega
      rw [hpow]; field_simp; ring
    have h2u_pos : (0 : ℝ) < (2 : ℝ) ^ u := by positivity
    have hlim_eq : ((1 <<< u : ℕ) : ℝ) = (2 : ℝ) ^ u := by simp [Nat.shiftLeft_eq]
    have hP0_m : ∀ pm ∈ [p1Mask, qm2, qm3], ∃ p ∈ P22, pm = (maskOf f p.1, maskOf f p.2) := by
      intro pm hpm
      rcases List.mem_cons.mp hpm with rfl | hpm'
      · exact ⟨p1, hp1_mem, hp1_mask.symm⟩
      · rcases List.mem_cons.mp hpm' with rfl | hpm''
        · exact ⟨q2, hq2_mem, rfl⟩
        · rw [List.mem_singleton.mp hpm'']; exact ⟨q3, hq3_mem, rfl⟩
    have hP0_ma : ∀ p ∈ P22, (maskOf f p.1, maskOf f p.2) ∈ [p1Mask, qm2, qm3] := by
      intro p hp; rw [← hP_eq] at hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · simp [hp1_mask]
      · rcases Finset.mem_insert.mp hp' with rfl | hp''
        · simp [qm2]
        · rw [Finset.mem_singleton.mp hp'']; simp [qm3]
    rcases h2 with ⟨hrhs, hchk⟩ | ⟨hrhs, hchk⟩
    · -- Direct pass!
      have hbr := per_state_cert_bridge g hg i hm h2a hge3 hu_le6 f P22 ⟨p1, hp1_mem⟩ hP22_subB
        (fun r hr => ⟨hf_map.symm ▸ (hP22_supp r hr).1, hf_map.symm ▸ (hP22_supp r hr).2⟩)
        (fun r hr hr2 => Finset.mem_filter.mpr ⟨hr, hr2⟩) [p1Mask, qm2, qm3] hP0_m hP0_ma
        Rfn (fun x hx A B _ hAh hBh hAne hBne hcrA hcrB =>
          stateRMask_ge_rate512UB hu_le6 f [p1Mask, qm2, qm3] (by simp) hx A B hAh hBh hAne hBne hcrA hcrB)
        false (by intro h; cases h) (by intro h; cases h)
        (101 * (1 <<< u)) (101 * (1 <<< u)) (10 * (1 <<< u)) hchk
      rw [hs01, hs10, hs11] at hbr
      have hrhs_R : ((512 * 3 * (1 <<< (u - 4)) : ℕ) : ℝ) + ∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ) ≤ 160 * (2 : ℝ) ^ u := by
        rw [foldl_totR_eq] at hrhs
        have hr : ((512 * 3 * (1 <<< (u - 4)) + ∑ x ∈ Finset.range (1 <<< u), Rfn x : ℕ) : ℝ) ≤
            ((160 * (1 <<< u) : ℕ) : ℝ) := by exact_mod_cast hrhs
        push_cast at hr ⊢
        rw [hlim_eq] at hr; exact hr
      have hdiv : (96 : ℝ) + (∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u ≤ 160 := by
        rw [← hcov_eq, ← add_div, div_le_iff₀ h2u_pos]; linarith
      have hbr' : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (101 * wCell 0 1 + 101 * wCell 1 0 + 10 * wCell 1 1) * (2 : ℝ) ^ (m - 1) ≤
          ((∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) * (2 : ℝ) ^ (m - 1) := by
        have h101 : ((101 * (1 <<< u) : ℕ) : ℝ) / (2 : ℝ) ^ u = 101 := by push_cast; rw [hlim_eq]; field_simp
        have h10 : ((10 * (1 <<< u) : ℕ) : ℝ) / (2 : ℝ) ^ u = 10 := by push_cast; rw [hlim_eq]; field_simp
        rw [h101, h10] at hbr; exact hbr
      nlinarith
    · -- Half-blend (1/2 per-state + 1/2 global)!
      have hbr := per_state_cert_bridge g hg i hm h2a hge3 hu_le6 f P22 ⟨p1, hp1_mem⟩ hP22_subB
        (fun r hr => ⟨hf_map.symm ▸ (hP22_supp r hr).1, hf_map.symm ▸ (hP22_supp r hr).2⟩)
        (fun r hr hr2 => Finset.mem_filter.mpr ⟨hr, hr2⟩) [p1Mask, qm2, qm3] hP0_m hP0_ma
        Rfn (fun x hx A B _ hAh hBh hAne hBne hcrA hcrB =>
          stateRMask_ge_rate512UB hu_le6 f [p1Mask, qm2, qm3] (by simp) hx A B hAh hBh hAne hBne hcrA hcrB)
        false (by intro h; cases h) (by intro h; cases h)
        (42 * (1 <<< u)) (42 * (1 <<< u)) 0 hchk
      rw [hs01, hs10, hs11] at hbr
      have hrhs_R : ((512 * 3 * (1 <<< (u - 4)) : ℕ) : ℝ) + ∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ) ≤ 144 * (2 : ℝ) ^ u := by
        rw [foldl_totR_eq] at hrhs
        have hr : ((512 * 3 * (1 <<< (u - 4)) + ∑ x ∈ Finset.range (1 <<< u), Rfn x : ℕ) : ℝ) ≤
            ((144 * (1 <<< u) : ℕ) : ℝ) := by exact_mod_cast hrhs
        push_cast at hr ⊢
        rw [hlim_eq] at hr; exact hr
      have hdiv : (96 : ℝ) + (∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u ≤ 144 := by
        rw [← hcov_eq, ← add_div, div_le_iff₀ h2u_pos]; linarith
      have hbr' : 512 * (∑ p ∈ (GridPairs g i 0 0) \ P22, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card)) +
          (42 * wCell 0 1 + 42 * wCell 1 0) * (2 : ℝ) ^ (m - 1) ≤
          ((∑ x ∈ Finset.range (1 <<< u), (Rfn x : ℝ)) / (2 : ℝ) ^ u) * (2 : ℝ) ^ (m - 1) := by
        have h42 : ((42 * (1 <<< u) : ℕ) : ℝ) / (2 : ℝ) ^ u = 42 := by push_cast; rw [hlim_eq]; field_simp
        rw [h42] at hbr; simp only [Nat.cast_zero, zero_div, zero_mul, add_zero] at hbr; exact hbr
      rw [hk3] at hglobal; push_cast at hglobal
      nlinarith

end BridgeAndB00

section HeadlineTwentyThreeSixteenths

/-- **Case 4e Upgraded to `(23/16) · 2^m`**:
If `ord(a_i) ≥ 6` and `B(0, 0)` has no pairs of size `≤ 2`, then `23 * 2^m ≤ 16 * |G|`. -/
theorem case_no_small_b00_twentythree_sixteenths {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    (hm : 4 ≤ m)
    (hno2 : ∀ r s : Fin (m + 1), r ≠ s → 2 • (g r - g s) ≠ 0)
    (h2a : 2 • diff g i ≠ 0) (h4a : 4 • diff g i ≠ 0)
    (hge3 : ∀ p ∈ GridBlock g i 0 0, 3 ≤ p.1.card + p.2.card) :
    23 * 2 ^ m ≤ 16 * Fintype.card G := by
  classical
  let wCell : ℕ → ℕ → ℝ := fun L D =>
    ∑ p ∈ GridPairs g i L D, (1 : ℝ) / (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ)
  have hblock_le : ∀ L₀ D₀ : ℕ,
      wCell L₀ D₀ + wCell L₀ (D₀ + 1) + wCell (L₀ + 1) D₀ + wCell (L₀ + 1) (D₀ + 1) ≤ 1 := by
    intro L₀ D₀
    have hb := gridBlock_bollobas g hg i L₀ D₀
    have hd1 := gridPairs_disjoint_of_ne_D g i L₀ D₀ (D₀ + 1) (by omega)
    have hd2 := gridPairs_disjoint_of_ne_D g i (L₀ + 1) D₀ (D₀ + 1) (by omega)
    have hdL : Disjoint (GridPairs g i L₀ D₀ ∪ GridPairs g i L₀ (D₀ + 1))
        (GridPairs g i (L₀ + 1) D₀ ∪ GridPairs g i (L₀ + 1) (D₀ + 1)) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨⟨gridPairs_disjoint_of_L_succ g i h2a L₀ D₀ D₀,
              gridPairs_disjoint_of_L_succ g i h2a L₀ D₀ (D₀ + 1)⟩,
        ⟨gridPairs_disjoint_of_L_succ g i h2a L₀ (D₀ + 1) D₀,
         gridPairs_disjoint_of_L_succ g i h2a L₀ (D₀ + 1) (D₀ + 1)⟩⟩
    unfold GridBlock at hb
    rw [Finset.sum_union hdL, Finset.sum_union hd1, Finset.sum_union hd2] at hb
    linarith
  have hcell_le : ∀ L D : ℕ, ∀ α : ℝ,
      (∀ p ∈ GridPairs g i L D,
        (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ α * (2 : ℝ) ^ (p.1.card + p.2.card)) →
      ((GridClass g i h2a L D).card : ℝ) ≤ α * (2 : ℝ) ^ (m - 1) * wCell L D := by
    intro L D α hrat
    have h1 : ((GridClass g i h2a L D).card : ℝ) ≤
        ∑ p ∈ GridPairs g i L D, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) := by
      exact_mod_cast card_gridClass_le_sum_subcubes g hg i h2a L D
    have h2 : ∑ p ∈ GridPairs g i L D, (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) ≤
        α * (2 : ℝ) ^ (m - 1) * wCell L D := by
      dsimp only [wCell]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hdisj := (Finset.mem_filter.mp hp).2.1
      have hpm : p.1.card + p.2.card ≤ m - 1 := by
        have hc := Finset.card_le_card (Finset.union_subset (Finset.mem_powerset.mp hmem.1) (Finset.mem_powerset.mp hmem.2))
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at hc; exact hc
      have hpow : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        rw [← pow_add]; congr 1; omega
      have hch_pos : (0 : ℝ) < (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
      rw [mul_one_div, le_div_iff₀ hch_pos, hpow]
      have hrr := hrat p hp
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1 - p.1.card - p.2.card) by positivity]
    exact le_trans h1 h2
  have hc01 : ((GridClass g i h2a 0 1).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 1 :=
    hcell_le 0 1 (3 / 8) fun p hp => by
      have h3 := hge3 p (by simp [GridBlock, hp])
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
      linarith
  have hc10 : ((GridClass g i h2a 1 0).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 1 0 :=
    hcell_le 1 0 (3 / 8) fun p hp => by
      have h3 := hge3 p (by simp [GridBlock, hp])
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
      linarith
  have hc11 : ((GridClass g i h2a 1 1).card : ℝ) ≤ (3 / 8 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 1 1 :=
    hcell_le 1 1 (3 / 8) fun p hp => by
      have h3 := hge3 p (by simp [GridBlock, hp])
      have hch : (8 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 3 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_three_eighths_pow p.1.card p.2.card h3
      linarith
  have hc02 : ((GridClass g i h2a 0 2).card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 2 :=
    hcell_le 0 2 (1 / 4) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (4 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_two_le_quarter p.1.card p.2.card (Or.inl (by omega))
      linarith
  have hc20 : ((GridClass g i h2a 2 0).card : ℝ) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 2 0 :=
    hcell_le 2 0 (1 / 4) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (4 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_two_le_quarter p.1.card p.2.card (Or.inr (by omega))
      linarith
  have hc12 : ((GridClass g i h2a 1 2).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 1 2 :=
    hcell_le 1 2 (1 / 2) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (2 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_half_pow p.1.card p.2.card (by omega)
      linarith
  have hc21 : ((GridClass g i h2a 2 1).card : ℝ) ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 2 1 :=
    hcell_le 2 1 (1 / 2) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (2 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_le_half_pow p.1.card p.2.card (by omega)
      linarith
  have hc03 : ((GridClass g i h2a 0 3).card : ℝ) ≤ (21 / 128 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 0 3 :=
    hcell_le 0 3 (21 / 128) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (128 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 21 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
        exact_mod_cast choose_abs_diff_three_le_21_128 p.1.card p.2.card (Or.inl (by omega))
      linarith
  have hc30 : ((GridClass g i h2a 3 0).card : ℝ) ≤ (21 / 128 : ℝ) * (2 : ℝ) ^ (m - 1) * wCell 3 0 :=
    hcell_le 3 0 (21 / 128) fun p hp => by
      have hd := (Finset.mem_filter.mp hp).2.2.1
      have hch : (128 : ℝ) * (Nat.choose (p.1.card + p.2.card) p.1.card : ℝ) ≤ 21 * (2 : ℝ) ^ (p.1.card + p.2.card) := by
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
      intro S _; dsimp only [pen]
      set L := holeLen g i h2a S
      set D := defect g i h2a S
      by_cases h4 : 4 ≤ L + D
      · omega
      · have hL3 : L ≤ 3 := by omega
        have hD3 : D ≤ 3 := by omega
        interval_cases L <;> interval_cases D <;> simp
    have hsum_le := Finset.sum_le_sum hpt
    simp only [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have hpen_eq : ∑ S ∈ HalfSubsets i, pen S =
        512 * c 0 0 + 384 * c 0 1 + 384 * c 1 0 + 256 * c 1 1 +
        256 * c 0 2 + 256 * c 2 0 + 128 * c 1 2 + 128 * c 2 1 +
        128 * c 0 3 + 128 * c 3 0 := by
      have hterm : ∀ L D k, ∑ S ∈ HalfSubsets i,
          (if holeLen g i h2a S = L ∧ defect g i h2a S = D then k else 0) = k * c L D := by
        intro L D k
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]; rfl
      simp only [pen, Finset.sum_add_distrib, hterm]
    rw [hpen_eq, mul_comm _ 512, ← Finset.sum_add_distrib] at hsum_le
    exact hsum_le
  have hb00 := b00_twentythree_sixteenths_core g hg i hm hno2 h2a h4a hge3
  have hB01 := hblock_le 0 1
  have hB02 := hblock_le 0 2
  have hB10 := hblock_le 1 0
  have hB20 := hblock_le 2 0
  have hw_nn : ∀ L D, 0 ≤ wCell L D := fun L D => Finset.sum_nonneg fun p _ => by positivity
  have hpen_R : (512 * (c 0 0 : ℝ) + 384 * (c 0 1 : ℝ) + 384 * (c 1 0 : ℝ) + 256 * (c 1 1 : ℝ) +
      256 * (c 0 2 : ℝ) + 256 * (c 2 0 : ℝ) + 128 * (c 1 2 : ℝ) + 128 * (c 2 1 : ℝ) +
      128 * (c 0 3 : ℝ) + 128 * (c 3 0 : ℝ)) ≤ 288 * (2 : ℝ) ^ (m - 1) := by
    have hw13 := hw_nn 1 3; have hw31 := hw_nn 3 1
    have hpow_pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by positivity
    have hrest : 43 * wCell 0 1 + 43 * wCell 1 0 + 86 * wCell 1 1 +
        64 * wCell 0 2 + 64 * wCell 2 0 + 64 * wCell 1 2 + 64 * wCell 2 1 +
        21 * wCell 0 3 + 21 * wCell 3 0 ≤ 128 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hrest hpow_pos
    dsimp only [c]
    linarith
  have htot := sum_holeLen_add_defect_le g hg i h2a
  have hhc : (HalfSubsets i).card = 2 ^ (m - 1) := card_halfSubsets_eq5 i
  have hpoint_R : (512 : ℝ) * (2 : ℝ) ^ (m - 1) ≤
      256 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) + 288 * (2 : ℝ) ^ (m - 1) := by
    have h1 : (512 : ℝ) * ((HalfSubsets i).card : ℝ) ≤
        128 * ((∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) : ℕ) : ℝ) +
        (512 * (c 0 0 : ℝ) + 384 * (c 0 1 : ℝ) + 384 * (c 1 0 : ℝ) + 256 * (c 1 1 : ℝ) +
         256 * (c 0 2 : ℝ) + 256 * (c 2 0 : ℝ) + 128 * (c 1 2 : ℝ) + 128 * (c 2 1 : ℝ) +
         128 * (c 0 3 : ℝ) + 128 * (c 3 0 : ℝ)) := by exact_mod_cast hpoint_sum
    have h2 : ((∑ S ∈ HalfSubsets i, (holeLen g i h2a S + defect g i h2a S) : ℕ) : ℝ) ≤
        2 * ((Fintype.card G - 2 ^ m : ℕ) : ℝ) := by exact_mod_cast htot
    rw [hhc] at h1; push_cast at h1 h2
    linarith
  have hex_nat : 7 * 2 ^ (m - 1) ≤ 8 * (Fintype.card G - 2 ^ m) := by
    have hR : ((7 * 2 ^ (m - 1) : ℕ) : ℝ) ≤ ((8 * (Fintype.card G - 2 ^ m) : ℕ) : ℝ) := by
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

/-- **No-2-Torsion-Difference `(23/16) · 2^(n-1)` Bound**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G` with
no order-2 differences, `23 * 2^(n - 1) ≤ 16 * |G|`. -/
theorem no_two_torsion_diff_twentythree_sixteenths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin n, r ≠ s → 2 • (g r - g s) ≠ 0) :
    23 * 2 ^ (n - 1) ≤ 16 * Fintype.card G := by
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
      exact case_two_smul_one_one_twentythree_sixteenths g hg i u v hm4 hno2 h2a h4a h5a hui hvi huv heq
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
      exact case_three_smul_eq_diff_twentythree_sixteenths g hg i u (by omega) h2a hui heq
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
    exact case_no_small_b00_twentythree_sixteenths g hg i (by omega) hno2 h2a h4a
      (fun p hp => by have := hsmall p hp; omega)

/-- **HEADLINE THEOREM (Universal Constant-Factor `(23/16) · 2^(n-1)` Bound for All Non-Elementary-2
Finite Abelian Groups)**:
For every finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g : Fin n → G`,
either `|G| = 2^(n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
or `23 * 2^(n - 1) ≤ 16 * |G|` (`|G| ≥ (23/16) · 2^(n - 1) = 1.4375 · 2^(n - 1)`). -/
theorem non_elem2_abelian_twentythree_sixteenths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      23 * 2 ^ (n - 1) ≤ 16 * Fintype.card G := by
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
      calc 23 * 2 ^ m ≤ 16 * (2 * 2 ^ m) := by omega
        _ ≤ 16 * (Fintype.card (G ⧸ V) * 2 ^ m) :=
            Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ hq_ge2)
        _ = 16 * Fintype.card G := by rw [hLag]
    · have ht2 : 2 ≤ t := by omega
      have hq := no_two_torsion_diff_twentythree_sixteenths_gap t ht2 h hh_val hh_no2
      have hpow : 2 ^ m = 2 ^ (t - 1) * 2 ^ (m + 1 - t) := by
        rw [← pow_add]; congr 1; omega
      calc 23 * 2 ^ m = (23 * 2 ^ (t - 1)) * 2 ^ (m + 1 - t) := by rw [hpow]; ring
        _ ≤ (16 * Fintype.card (G ⧸ V)) * 2 ^ (m + 1 - t) := Nat.mul_le_mul_right _ hq
        _ = 16 * (Fintype.card (G ⧸ V) * 2 ^ (m + 1 - t)) := by ring
        _ = 16 * Fintype.card G := by rw [hLag]

/-- **HEADLINE THEOREM (Cyclic `(23/16) · 2^(n-1)` Bound for `IsValidMod`)**:
For every `n ≥ 3`, every `N > 0`, and every valid `n`-element subset `A ⊆ ZMod N` (`IsValidMod A`),
`23 * 2^(n - 1) ≤ 16 * N` (`N ≥ (23/16) · 2^(n - 1) = 1.4375 · 2^(n - 1)`). -/
theorem cyclic_min_modulus_twentythree_sixteenths_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : A.card = n) (hval : IsValidMod A) :
    23 * 2 ^ (n - 1) ≤ 16 * N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_twentythree_sixteenths_gap n (by omega) g hg with ⟨hcardEq, hexp2⟩ | hbound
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

/-- Real-valued form of `cyclic_min_modulus_twentythree_sixteenths_gap`:
`(23 / 16 : ℝ) * 2^(n - 1) ≤ N`. -/
theorem cyclic_min_modulus_twentythree_sixteenths_real (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : A.card = n) (hval : IsValidMod A) :
    (23 / 16 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (N : ℝ) := by
  have h := cyclic_min_modulus_twentythree_sixteenths_gap n N hn hN A hcard hval
  have hR : (23 : ℝ) * (2 : ℝ) ^ (n - 1) ≤ (16 : ℝ) * (N : ℝ) := by exact_mod_cast h
  linarith

/-- **Odd-Order Finite Abelian Group `(23/16) · 2^(n-1)` Bound**:
For every odd-order finite abelian group `G`, every `n ≥ 2`, and every valid `n`-tuple `g`,
`23 * 2^(n - 1) ≤ 16 * |G|`. -/
theorem odd_order_abelian_twentythree_sixteenths_gap {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 2 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    23 * 2 ^ (n - 1) ≤ 16 * Fintype.card G := by
  rcases non_elem2_abelian_twentythree_sixteenths_gap n hn g hg with ⟨heq, _⟩ | hgap
  · exfalso
    have heven : Even (2 ^ (n - 1)) := Even.pow_of_ne_zero even_two (by omega)
    rw [← heq] at heven
    exact (Nat.not_odd_iff_even.mpr heven) hodd
  · exact hgap

end HeadlineTwentyThreeSixteenths

end MinModulusGap
