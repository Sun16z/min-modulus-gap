import MinModulusGap

/-!
# Bollobás Two-Families + Chernoff–MGF Lower Bound `Ω(2^(n-1) / √(n log n))` for All Finite Abelian Groups

This file formally proves and kernel-verifies a new unconditional lower bound advancing
Conjecture 1 of J. A. R. Fonollosa (`arXiv:2607.08366`, 2026) across **all** finite abelian
groups `G`:

> For every finite abelian group `G`, every `n ≥ 3`, and every valid `n`-tuple `g : Fin n → G`:
> **either** `|G| = 2 ^ (n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
> **or** `2 ^ (n - 1) + 2 ^ (n - 1) / (12 * √((n - 1) * log n)) ≤ |G|`.

## Proof Architecture (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **Bollobás Two-Families Theorem (`bollobas_two_families`)**:
   Self-contained inductive proof on `|U|`: if `ℱ` is a finite family of disjoint pairs
   `(X, Y)` of subsets of `U` with `¬ Disjoint X₁ Y₂` for all distinct `(X₁, Y₁), (X₂, Y₂) ∈ ℱ`,
   then `∑ p ∈ ℱ, (1 : ℝ) / ((p.1.card + p.2.card).choose p.1.card) ≤ 1`.
2. **Single-Direction Same-Layer Rigidity (`card_sameLayer_le_quarter_pow`)**:
   For any single direction `i : Fin m` with `2 • diff g i ≠ 0`, every same-layer hit
   `2 • a_i + Φ(P) = Φ(Q)` (`|P| = |Q|`) corresponds bijectively to `(X, Y) ∈ ℛ(i)` (`|X| = |Y| ≥ 1`,
   `X ∩ Y = ∅`, `2 • a_i + Φ(X) = Φ(Y)`) and `Z ⊆ (univ.erase i) \ (X ∪ Y)`.
   Applying `no_valid_relation` proves `ℛ(i)` satisfies Bollobás's intersection hypothesis,
   and `choose (2*s) s / 4^s ≤ 1/2` (`s ≥ 1`) yields `|SameLayerPairs g i| ≤ 2^(m - 2)`.
3. **Single-Direction Weight-Telescoping + Chernoff–MGF (`non_elem2_abelian_bollobas_mgf_gap`)**:
   Combining `∑_k |(2a_i + L_k^{(-i)}) \ L_k^{(-i)}| ≥ 2^(m - 2)` with
   `layer_exit_sum_le_weight_drop`, `subset_weight_deviation_le`, and
   `subset_neg_weight_deviation_le` from `MinModulusGap.lean` yields
   `|G| ≥ 2^(n - 1) + 2^(n - 1) / (12 * √((n - 1) * log n))` with **no Fourier analysis** and
   **no `rank_2(G) ≤ 1` restriction**.
-/

open Finset
open scoped BigOperators

namespace MinModulusGap

section BollobasTheorem

/-- Elementary binomial identity: for `1 ≤ b`, `b * (a + b).choose a = (a + b) * (a + b - 1).choose a`. -/
private lemma mul_choose_eq_add_mul_choose_pred {a b : ℕ} (hb : 1 ≤ b) :
    b * Nat.choose (a + b) a = (a + b) * Nat.choose (a + b - 1) a := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have h1 : a + (k + 1) - 1 = a + k := by omega
  rw [h1]
  have hsym1 : Nat.choose (a + (k + 1)) a = Nat.choose (a + (k + 1)) (k + 1) := by
    have := Nat.choose_symm_add (a := a) (b := k + 1)
    simpa [add_comm] using this
  have hsym2 : Nat.choose (a + k) a = Nat.choose (a + k) k := by
    have := Nat.choose_symm_add (a := a) (b := k)
    simpa [add_comm] using this
  rw [hsym1, hsym2, show a + (k + 1) = (a + k) + 1 by omega]
  have := Nat.add_one_mul_choose_eq (a + k) k
  linarith

/-- **Bollobás Two-Families Theorem (1965)**:
If `ℱ` is a finite set of pairs `(X, Y)` of subsets of `U` such that every `(X, Y) ∈ ℱ` is
disjoint and every two distinct `(X₁, Y₁), (X₂, Y₂) ∈ ℱ` satisfy `¬ Disjoint X₁ Y₂`, then
`∑ p ∈ ℱ, (1 : ℝ) / ((p.1.card + p.2.card).choose p.1.card : ℝ) ≤ 1`. -/
theorem bollobas_two_families {α : Type*} [DecidableEq α] :
    ∀ (n : ℕ) (U : Finset α) (_ : U.card = n)
      (ℱ : Finset (Finset α × Finset α)),
      (∀ p ∈ ℱ, p.1 ⊆ U ∧ p.2 ⊆ U ∧ Disjoint p.1 p.2) →
      (∀ p₁ ∈ ℱ, ∀ p₂ ∈ ℱ, p₁ ≠ p₂ → ¬ Disjoint p₁.1 p₂.2) →
      ∑ p ∈ ℱ, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro U hU ℱ hsub hcross
    have hUemp : U = ∅ := Finset.card_eq_zero.mp hU
    subst hUemp
    have hcard_le : ℱ.card ≤ 1 := by
      have hsub1 : ℱ ⊆ {(∅, ∅)} := by
        intro p hp
        have ⟨h1, h2, _⟩ := hsub p hp
        rw [Finset.subset_empty] at h1 h2
        rw [Finset.mem_singleton]
        exact Prod.ext h1 h2
      exact le_trans (Finset.card_le_card hsub1) (by simp)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; simp
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
      have hpos : (1 : ℝ) ≤ ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
      simp only [Finset.sum_singleton]
      exact div_le_one_of_le₀ hpos (by positivity)
  | succ k ih =>
    intro U hU ℱ hsub hcross
    by_cases hcard1 : ℱ.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard1 with h0 | h1
      · rw [Finset.card_eq_zero.mp h0]; simp
      · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
        have hpos : (1 : ℝ) ≤ ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
        simp only [Finset.sum_singleton]
        exact div_le_one_of_le₀ hpos (by positivity)
    · -- `|ℱ| ≥ 2`, so every `p ∈ ℱ` has `p.2.Nonempty` (since another `q ∈ ℱ` hits `p.2`).
      have hp2_pos : ∀ p ∈ ℱ, 1 ≤ p.2.card := by
        intro p hp
        have hex : ∃ q ∈ ℱ, q ≠ p := by
          by_contra hall
          push Not at hall
          have hsubp : ℱ ⊆ {p} := fun q hq => Finset.mem_singleton.mpr (hall q hq)
          have := Finset.card_le_card hsubp
          simp at this
          omega
        obtain ⟨q, hq, hqp⟩ := hex
        have hnd := hcross q hq p hp hqp
        rw [Finset.not_disjoint_iff] at hnd
        obtain ⟨z, _, hzp2⟩ := hnd
        exact Finset.one_le_card.mpr ⟨z, hzp2⟩
      -- For each `x ∈ U`, contract `ℱ` to `ℱ_x` on `U.erase x`.
      have hstep : ∀ x ∈ U,
          ∑ p ∈ ℱ.filter (fun p => x ∉ p.1),
            (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ) ≤ 1 := by
        intro x hxU
        let ℱx := (ℱ.filter (fun p => x ∉ p.1)).image (fun p => (p.1, p.2.erase x))
        have hinj : Set.InjOn (fun p : Finset α × Finset α => (p.1, p.2.erase x))
            (ℱ.filter (fun p => x ∉ p.1)) := by
          intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          by_contra hne
          have hnd := hcross p₁ hp₁.1 p₂ hp₂.1 hne
          rw [Finset.not_disjoint_iff] at hnd
          obtain ⟨z, hzp1, hzp2⟩ := hnd
          have hzx : z ≠ x := fun h => hp₁.2 (h ▸ hzp1)
          have hzer : z ∈ p₂.2.erase x := Finset.mem_erase.mpr ⟨hzx, hzp2⟩
          have heq2 : p₁.2.erase x = p₂.2.erase x := congrArg Prod.snd heq
          rw [← heq2] at hzer
          exact Finset.disjoint_left.mp (hsub p₁ hp₁.1).2.2 hzp1 (Finset.mem_of_mem_erase hzer)
        have hsum_eq :
            ∑ p ∈ ℱ.filter (fun p => x ∉ p.1),
              (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ) =
            ∑ q ∈ ℱx, (1 : ℝ) / ((Nat.choose (q.1.card + q.2.card) q.1.card : ℕ) : ℝ) := by
          rw [Finset.sum_image hinj]
        rw [hsum_eq]
        refine ih (U.erase x) (by rw [Finset.card_erase_of_mem hxU, hU]; omega) ℱx ?_ ?_
        · intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          rw [Finset.mem_filter] at hp
          have ⟨h1, h2, hdisj⟩ := hsub p hp.1
          refine ⟨?_, ?_, ?_⟩
          · intro z hz; exact Finset.mem_erase.mpr ⟨fun hzx => hp.2 (hzx ▸ hz), h1 hz⟩
          · exact Finset.erase_subset_erase x h2
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset x p.2) hdisj
        · intro q₁ hq₁ q₂ hq₂ hne
          obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hq₁
          obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp hq₂
          rw [Finset.mem_filter] at hp₁ hp₂
          have hpne : p₁ ≠ p₂ := fun h => hne (by subst h; rfl)
          have hnd := hcross p₁ hp₁.1 p₂ hp₂.1 hpne
          rw [Finset.not_disjoint_iff] at hnd ⊢
          obtain ⟨z, hzp1, hzp2⟩ := hnd
          exact ⟨z, hzp1, Finset.mem_erase.mpr ⟨fun hzx => hp₁.2 (hzx ▸ hzp1), hzp2⟩⟩
      -- Sum `hstep` over all `x ∈ U`:
      have hsum_U :
          ∑ x ∈ U, ∑ p ∈ ℱ.filter (fun p => x ∉ p.1),
            (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ) ≤
          (U.card : ℝ) := by
        calc ∑ x ∈ U, ∑ p ∈ ℱ.filter (fun p => x ∉ p.1),
                (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ)
            ≤ ∑ _x ∈ U, (1 : ℝ) := Finset.sum_le_sum hstep
          _ = (U.card : ℝ) := by simp
      -- Swap sums and evaluate each `p ∈ ℱ` exactly!
      have hswap :
          ∑ x ∈ U, ∑ p ∈ ℱ.filter (fun p => x ∉ p.1),
            (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ) =
          (U.card : ℝ) *
            ∑ p ∈ ℱ, (1 : ℝ) / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
        have hrew : ∀ x ∈ U,
            ∑ p ∈ ℱ.filter (fun p => x ∉ p.1),
              (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ) =
            ∑ p ∈ ℱ, if x ∉ p.1 then
              (1 : ℝ) / ((Nat.choose (p.1.card + (p.2.erase x).card) p.1.card : ℕ) : ℝ) else 0 :=
          fun x _ => (Finset.sum_filter ..)
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have ⟨h1, h2, hdisj⟩ := hsub p hp
        have hb1 : 1 ≤ p.2.card := hp2_pos p hp
        let a := p.1.card
        let b := p.2.card
        have hsplit :
            ∑ x ∈ U, (if x ∉ p.1 then
              (1 : ℝ) / ((Nat.choose (a + (p.2.erase x).card) a : ℕ) : ℝ) else 0) =
            ∑ x ∈ U.filter (fun x => x ∈ p.2),
              (1 : ℝ) / ((Nat.choose (a + b - 1) a : ℕ) : ℝ) +
            ∑ x ∈ U.filter (fun x => x ∉ p.1 ∧ x ∉ p.2),
              (1 : ℝ) / ((Nat.choose (a + b) a : ℕ) : ℝ) := by
          have hpart := (Finset.sum_filter_add_sum_filter_not U (fun x => x ∈ p.2)
            (fun x => if x ∉ p.1 then
              (1 : ℝ) / ((Nat.choose (a + (p.2.erase x).card) a : ℕ) : ℝ) else 0)).symm
          rw [hpart]
          congr 1
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxp2 : x ∈ p.2 := (Finset.mem_filter.mp hx).2
            have hxp1 : x ∉ p.1 := Finset.disjoint_right.mp hdisj hxp2
            rw [ite_eq_left_iff.mpr (fun h => absurd hxp1 h), Finset.card_erase_of_mem hxp2]
            congr 3; omega
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun x hx => ?_
            · ext x; simp only [Finset.mem_filter]; tauto
            · have hxp2 : x ∉ p.2 := (Finset.mem_filter.mp hx).2.2
              rw [Finset.erase_eq_of_notMem hxp2]
        rw [hsplit]
        have hcard_p2 : (U.filter (fun x => x ∈ p.2)).card = b := by
          have : U.filter (fun x => x ∈ p.2) = p.2 := by
            ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨h2 h, h⟩⟩
          rw [this]
        have hcard_rest : (U.filter (fun x => x ∉ p.1 ∧ x ∉ p.2)).card = U.card - (a + b) := by
          have hsub_union : p.1 ∪ p.2 ⊆ U := Finset.union_subset h1 h2
          have hfilt : U.filter (fun x => x ∉ p.1 ∧ x ∉ p.2) = U \ (p.1 ∪ p.2) := by
            ext x; simp [Finset.mem_sdiff, Finset.mem_union]
          rw [hfilt, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_union,
            Finset.card_union_of_disjoint hdisj]
        have hab_le : a + b ≤ U.card := by
          have := Finset.card_le_card (Finset.union_subset h1 h2)
          rwa [Finset.card_union_of_disjoint hdisj] at this
        rw [Finset.sum_const, Finset.sum_const, hcard_p2, hcard_rest, nsmul_eq_mul, nsmul_eq_mul]
        have hch_pos : (0 : ℝ) < ((Nat.choose (a + b) a : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.le_add_right a b)
        have hch_pred_pos : (0 : ℝ) < ((Nat.choose (a + b - 1) a : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : a ≤ a + b - 1)
        have hpas : (b : ℝ) * ((Nat.choose (a + b) a : ℕ) : ℝ) =
            ((a + b : ℕ) : ℝ) * ((Nat.choose (a + b - 1) a : ℕ) : ℝ) := by
          exact_mod_cast mul_choose_eq_add_mul_choose_pred (a := a) hb1
        have hsubR : ((U.card - (a + b) : ℕ) : ℝ) = (U.card : ℝ) - ((a + b : ℕ) : ℝ) := by
          rw [Nat.cast_sub hab_le]
        rw [hsubR]
        have hterm1 : (b : ℝ) * (1 / ((Nat.choose (a + b - 1) a : ℕ) : ℝ)) =
            ((a + b : ℕ) : ℝ) / ((Nat.choose (a + b) a : ℕ) : ℝ) := by
          field_simp [ne_of_gt hch_pos, ne_of_gt hch_pred_pos]
          linarith
        rw [hterm1]
        change ((a + b : ℕ) : ℝ) / ((Nat.choose (a + b) a : ℕ) : ℝ) +
            ((U.card : ℝ) - ((a + b : ℕ) : ℝ)) * (1 / ((Nat.choose (a + b) a : ℕ) : ℝ)) =
            (U.card : ℝ) * (1 / ((Nat.choose (a + b) a : ℕ) : ℝ))
        field_simp [ne_of_gt hch_pos]
        ring
      rw [hswap] at hsum_U
      have hUpos : (0 : ℝ) < (U.card : ℝ) := by rw [hU]; positivity
      nlinarith

/-- For every `s ≥ 1`, `2 * choose (2*s) s ≤ 4^s`. -/
private lemma two_mul_central_binom_le_four_pow {s : ℕ} (hs : 1 ≤ s) :
    2 * Nat.choose (2 * s) s ≤ 4 ^ s := by
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  induction r with
  | zero => norm_num
  | succ t ih =>
    have hrec : (t + 2) * Nat.choose (2 * (t + 2)) (t + 2) =
        2 * (2 * t + 3) * Nat.choose (2 * (t + 1)) (t + 1) := by
      have h1 : Nat.choose (2 * (t + 2)) (t + 2) =
          Nat.choose (2 * t + 3) (t + 1) + Nat.choose (2 * t + 3) (t + 2) := by
        rw [show 2 * (t + 2) = (2 * t + 3) + 1 by omega, Nat.choose_succ_succ]
      have hsym : Nat.choose (2 * t + 3) (t + 2) = Nat.choose (2 * t + 3) (t + 1) := by
        have := Nat.choose_symm_add (a := t + 2) (b := t + 1)
        simpa [show t + 2 + (t + 1) = 2 * t + 3 by omega] using this
      rw [h1, hsym, ← two_mul]
      have h3 : (2 * t + 3) * Nat.choose (2 * (t + 1)) (t + 1) =
          Nat.choose (2 * t + 3) (t + 2) * (t + 2) := by
        simpa [show 2 * (t + 1) + 1 = 2 * t + 3 by omega] using
          Nat.add_one_mul_choose_eq (2 * (t + 1)) (t + 1)
      rw [hsym] at h3
      linarith
    have hmul : (t + 2) * (2 * Nat.choose (2 * (t + 2)) (t + 2)) ≤ (t + 2) * 4 ^ (t + 2) := by
      calc (t + 2) * (2 * Nat.choose (2 * (t + 2)) (t + 2))
          = 2 * ((t + 2) * Nat.choose (2 * (t + 2)) (t + 2)) := by ring
        _ = 2 * (2 * t + 3) * (2 * Nat.choose (2 * (t + 1)) (t + 1)) := by rw [hrec]; ring
        _ ≤ 2 * (2 * t + 3) * 4 ^ (t + 1) := Nat.mul_le_mul_left _ (ih (by omega))
        _ ≤ (4 * (t + 2)) * 4 ^ (t + 1) := Nat.mul_le_mul_right _ (by omega)
        _ = (t + 2) * 4 ^ (t + 2) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hmul (by omega)

end BollobasTheorem

section SingleDirectionRigidity

variable {m : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Same-layer subsets in direction `i`: `P ∈ HalfSubsets i` whose `2 • a_i`-shift lands in
`HalfLayer g i P.card`. -/
def SameLayerSubsets (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m)) :=
  (HalfSubsets i).filter (fun P => 2 • diff g i + ssum g P ∈ HalfLayer g i P.card)

/-- Balanced relation family `ℛ(i)` for direction `i`: disjoint nonempty equal-sized pairs
`(X, Y)` in `univ.erase i` satisfying `2 • diff g i + ssum g X = ssum g Y`. -/
def BalancedRels (g : Fin (m + 1) → G) (i : Fin m) : Finset (Finset (Fin m) × Finset (Fin m)) :=
  let U := Finset.univ.erase i
  (U.powerset ×ˢ U.powerset).filter fun p =>
    Disjoint p.1 p.2 ∧ 1 ≤ p.1.card ∧ p.1.card = p.2.card ∧
      2 • diff g i + ssum g p.1 = ssum g p.2

omit [Fintype G] in
/-- **Bollobás Intersection Property for `BalancedRels g i`**:
Any two distinct `(X₁, Y₁), (X₂, Y₂) ∈ BalancedRels g i` satisfy `¬ Disjoint X₁ Y₂`. -/
private lemma balancedRels_cross_nonempty (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m)
    {p₁ p₂ : Finset (Fin m) × Finset (Fin m)}
    (hp₁ : p₁ ∈ BalancedRels g i) (hp₂ : p₂ ∈ BalancedRels g i) (hne : p₁ ≠ p₂) :
    ¬ Disjoint p₁.1 p₂.2 := by
  intro hdisj
  simp only [BalancedRels, Finset.mem_filter] at hp₁ hp₂
  obtain ⟨_, hdisj1, _, hcard1, heq1⟩ := hp₁
  obtain ⟨_, hdisj2, _, hcard2, heq2⟩ := hp₂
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
        (2 • diff g i + ssum g p₂.1 - ssum g p₂.2) -
        (2 • diff g i + ssum g p₁.1 - ssum g p₁.2) := by abel
    rw [hsub, heq2, heq1, sub_self, sub_self, sub_self]
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_rel
  have hx_eq : p₁.1 = p₂.1 := by
    ext k
    have hk := hd0 k
    dsimp [d] at hk
    constructor
    · intro hk1
      have hk_not_p12 : k ∉ p₁.2 := Finset.disjoint_left.mp hdisj1 hk1
      have hk_not_p22 : k ∉ p₂.2 := Finset.disjoint_left.mp hdisj hk1
      simp only [hk1, hk_not_p12, hk_not_p22, ↓reduceIte] at hk
      by_contra hk2
      simp [hk2] at hk
    · intro hk2
      have hk_not_p22 : k ∉ p₂.2 := Finset.disjoint_left.mp hdisj2 hk2
      simp only [hk2, hk_not_p22, ↓reduceIte] at hk
      by_contra hk1
      simp only [hk1, ↓reduceIte] at hk
      split_ifs at hk <;> omega
  have hy_eq : p₁.2 = p₂.2 := by
    ext k
    have hk := hd0 k
    dsimp [d] at hk
    rw [hx_eq] at hk
    by_cases h1 : k ∈ p₁.2 <;> by_cases h2 : k ∈ p₂.2 <;> simp [h1, h2] at hk ⊢
  exact hne (Prod.ext hx_eq hy_eq)

omit [Fintype G] in
/-- Exact subcube decomposition of `SameLayerSubsets g i` over `BalancedRels g i`:
`|SameLayerSubsets g i| = ∑ p ∈ BalancedRels g i, 2 ^ (m - 1 - 2 * p.1.card)`. -/
private lemma card_sameLayer_eq_sum_balancedRels (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) (h2a : 2 • diff g i ≠ 0) :
    (SameLayerSubsets g i).card =
      ∑ p ∈ BalancedRels g i, 2 ^ (m - 1 - 2 * p.1.card) := by
  classical
  let U : Finset (Fin m) := Finset.univ.erase i
  have hU_card : U.card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  let subcube : Finset (Fin m) × Finset (Fin m) → Finset (Finset (Fin m)) := fun p =>
    (U \ (p.1 ∪ p.2)).powerset.image (fun Z => Z ∪ p.1)
  have hsubcube_card : ∀ p ∈ BalancedRels g i, (subcube p).card = 2 ^ (m - 1 - 2 * p.1.card) := by
    intro p hp
    simp only [BalancedRels, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨h1U, h2U⟩, hdisj, _, hcard_eq, _⟩ := hp
    have hinj : Set.InjOn (fun Z => Z ∪ p.1) (U \ (p.1 ∪ p.2)).powerset := by
      intro Z₁ hZ₁ Z₂ hZ₂ heq
      rw [Finset.mem_coe, Finset.mem_powerset] at hZ₁ hZ₂
      have hd1 : Disjoint Z₁ p.1 :=
        Finset.disjoint_of_subset_left hZ₁
          (Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint)
      have hd2 : Disjoint Z₂ p.1 :=
        Finset.disjoint_of_subset_left hZ₂
          (Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint)
      ext z
      have hz := Finset.ext_iff.mp heq z
      simp only [Finset.mem_union] at hz
      constructor
      · intro h
        have hnot : z ∉ p.1 := Finset.disjoint_left.mp hd1 h
        rcases hz.mp (Or.inl h) with h' | h'
        · exact h'
        · exact absurd h' hnot
      · intro h
        have hnot : z ∉ p.1 := Finset.disjoint_left.mp hd2 h
        rcases hz.mpr (Or.inl h) with h' | h'
        · exact h'
        · exact absurd h' hnot
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
    have hsubU : p.1 ∪ p.2 ⊆ U := Finset.union_subset h1U h2U
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsubU,
      Finset.card_union_of_disjoint hdisj, hU_card, ← hcard_eq, two_mul]
  have hbiUnion : SameLayerSubsets g i = (BalancedRels g i).biUnion subcube := by
    ext P
    simp only [SameLayerSubsets, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hP_half, hP_layer⟩
      have hiP : i ∉ P := (Finset.mem_filter.mp hP_half).2
      rw [HalfLayer, Finset.mem_image] at hP_layer
      obtain ⟨Q, hQ_mem, hQ_eq⟩ := hP_layer
      rw [Finset.mem_filter] at hQ_mem
      obtain ⟨hQ_half, hQ_card⟩ := hQ_mem
      have hiQ : i ∉ Q := (Finset.mem_filter.mp hQ_half).2
      let X := P \ Q
      let Y := Q \ P
      let Z := P ∩ Q
      have hXU : X ⊆ U := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hiP (h ▸ (Finset.mem_sdiff.mp hz).1), Finset.mem_univ z⟩
      have hYU : Y ⊆ U := fun z hz =>
        Finset.mem_erase.mpr ⟨fun h => hiQ (h ▸ (Finset.mem_sdiff.mp hz).1), Finset.mem_univ z⟩
      have hXY_disj : Disjoint X Y := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
      have hX_card_eq : X.card = Y.card := by
        have h1 : X.card + Z.card = P.card := Finset.card_sdiff_add_card_inter P Q
        have h2 : Y.card + Z.card = Q.card := by
          dsimp only [Y, Z]; rw [Finset.inter_comm]; exact Finset.card_sdiff_add_card_inter Q P
        omega
      have hP_split : ssum g X + ssum g Z = ssum g P := by
        unfold ssum; dsimp only [X, Z]
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter P Q), Finset.sdiff_union_inter]
      have hQ_split : ssum g Y + ssum g Z = ssum g Q := by
        unfold ssum; dsimp only [Y, Z]
        rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter Q P), Finset.sdiff_union_inter]
      have hXY_eq : 2 • diff g i + ssum g X = ssum g Y := by
        have : (2 • diff g i + ssum g X) + ssum g Z = ssum g Y + ssum g Z := by
          rw [add_assoc, hP_split, hQ_split, hQ_eq]
        exact add_right_cancel this
      have hX_pos : 1 ≤ X.card := by
        by_contra h0
        have hXemp : X = ∅ := Finset.card_eq_zero.mp (by omega)
        have hYemp : Y = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hXemp, hYemp, ssum, Finset.sum_empty, add_zero] at hXY_eq
        exact h2a hXY_eq
      refine ⟨(X, Y), ?_, ?_⟩
      · simp only [BalancedRels, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset]
        exact ⟨⟨hXU, hYU⟩, hXY_disj, hX_pos, hX_card_eq, hXY_eq⟩
      · rw [Finset.mem_image]
        refine ⟨Z, ?_, ?_⟩
        · rw [Finset.mem_powerset]
          intro z hz
          have hzP : z ∈ P := (Finset.mem_inter.mp hz).1
          have hzQ : z ∈ Q := (Finset.mem_inter.mp hz).2
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hiP (h ▸ hzP), Finset.mem_univ z⟩, ?_⟩
          simp [X, Y, hzP, hzQ]
        · ext z; simp only [Finset.mem_union, Z, X, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hzQ : z ∈ Q <;> tauto
    · rintro ⟨p, hp, hP_mem⟩
      simp only [BalancedRels, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      obtain ⟨⟨h1U, h2U⟩, hdisj, _, hcard_eq, heq⟩ := hp
      rw [Finset.mem_image] at hP_mem
      obtain ⟨Z, hZ_mem, rfl⟩ := hP_mem
      rw [Finset.mem_powerset] at hZ_mem
      have hZU : Z ⊆ U := Finset.Subset.trans hZ_mem Finset.sdiff_subset
      have hZ_disj_1 : Disjoint Z p.1 :=
        Finset.disjoint_of_subset_left hZ_mem
          (Finset.disjoint_of_subset_right Finset.subset_union_left Finset.sdiff_disjoint)
      have hZ_disj_2 : Disjoint Z p.2 :=
        Finset.disjoint_of_subset_left hZ_mem
          (Finset.disjoint_of_subset_right Finset.subset_union_right Finset.sdiff_disjoint)
      have hi_not_Z1 : i ∉ Z ∪ p.1 := by
        intro h
        rcases Finset.mem_union.mp h with hZ | h1
        · exact (Finset.mem_erase.mp (hZU hZ)).1 rfl
        · exact (Finset.mem_erase.mp (h1U h1)).1 rfl
      have hi_not_Z2 : i ∉ Z ∪ p.2 := by
        intro h
        rcases Finset.mem_union.mp h with hZ | h2
        · exact (Finset.mem_erase.mp (hZU hZ)).1 rfl
        · exact (Finset.mem_erase.mp (h2U h2)).1 rfl
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_not_Z1⟩, ?_⟩
      rw [HalfLayer, Finset.mem_image]
      refine ⟨Z ∪ p.2, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_not_Z2⟩, ?_⟩
        rw [Finset.card_union_of_disjoint hZ_disj_2, Finset.card_union_of_disjoint hZ_disj_1, hcard_eq]
      · unfold ssum
        rw [Finset.sum_union hZ_disj_2, Finset.sum_union hZ_disj_1]
        have heq' : 2 • diff g i + ∑ j ∈ p.1, diff g j = ∑ j ∈ p.2, diff g j := heq
        calc ∑ j ∈ Z, diff g j + ∑ j ∈ p.2, diff g j
            = ∑ j ∈ Z, diff g j + (2 • diff g i + ∑ j ∈ p.1, diff g j) := by rw [← heq']
          _ = 2 • diff g i + (∑ j ∈ Z, diff g j + ∑ j ∈ p.1, diff g j) := by abel
  have hdisj_bi : (BalancedRels g i : Set (Finset (Fin m) × Finset (Fin m))).PairwiseDisjoint subcube := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [Finset.mem_image] at hP₁ hP₂
    obtain ⟨Z₁, hZ₁, rfl⟩ := hP₁
    obtain ⟨Z₂, hZ₂, hPeq⟩ := hP₂
    rw [Finset.mem_powerset] at hZ₁ hZ₂
    have hnd := balancedRels_cross_nonempty g hg i hp₁ hp₂ hne
    rw [Finset.not_disjoint_iff] at hnd
    obtain ⟨z, hzp1, hzp2⟩ := hnd
    -- `z ∈ p₁.1 ⊆ Z₁ ∪ p₁.1 = Z₂ ∪ p₂.1`, so `z ∈ Z₂` or `z ∈ p₂.1`.
    have hz_in : z ∈ Z₂ ∪ p₂.1 := hPeq ▸ Finset.mem_union_right Z₁ hzp1
    rcases Finset.mem_union.mp hz_in with hzZ2 | hzp21
    · exact (Finset.mem_sdiff.mp (hZ₂ hzZ2)).2 (Finset.mem_union_right p₂.1 hzp2)
    · have hp₂' := Finset.mem_coe.mp hp₂
      simp only [BalancedRels, Finset.mem_filter] at hp₂'
      exact Finset.disjoint_left.mp hp₂'.2.1 hzp21 hzp2
  rw [hbiUnion, Finset.card_biUnion hdisj_bi]
  exact Finset.sum_congr rfl hsubcube_card

omit [Fintype G] in
/-- **Single-Direction Bollobás Rigidity Bound**:
If `2 • diff g i ≠ 0` and `2 ≤ m`, then at most `2 ^ (m - 2)` subsets of `HalfSubsets i`
stay in the same layer under `+ 2 • diff g i`. -/
theorem card_sameLayer_le_quarter_pow (hm : 2 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) (h2a : 2 • diff g i ≠ 0) :
    (SameLayerSubsets g i).card ≤ 2 ^ (m - 2) := by
  classical
  have hsum_nat := card_sameLayer_eq_sum_balancedRels g hg i h2a
  have hbol := bollobas_two_families (m - 1) (Finset.univ.erase i)
    (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])
    (BalancedRels g i)
    (by
      intro p hp
      simp only [BalancedRels, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
      exact ⟨hp.1.1, hp.1.2, hp.2.1⟩)
    (fun p₁ hp₁ p₂ hp₂ hne => balancedRels_cross_nonempty g hg i hp₁ hp₂ hne)
  have hterm : ∀ p ∈ BalancedRels g i,
      ((2 ^ (m - 1 - 2 * p.1.card) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (m - 2) * (1 / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) := by
    intro p hp
    simp only [BalancedRels, Finset.mem_filter, Finset.mem_product, Finset.mem_powerset] at hp
    obtain ⟨⟨h1U, h2U⟩, hdisj, hs1, hcard_eq, _⟩ := hp
    have hle_m1 : 2 * p.1.card ≤ m - 1 := by
      have hsubU : p.1 ∪ p.2 ⊆ Finset.univ.erase i := Finset.union_subset h1U h2U
      have hc := Finset.card_le_card hsubU
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, ← hcard_eq] at hc
      omega
    have hch_le : 2 * Nat.choose (2 * p.1.card) p.1.card ≤ 4 ^ p.1.card :=
      two_mul_central_binom_le_four_pow hs1
    have hch_pos : (0 : ℝ) < ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right p.1.card p.2.card)
    rw [mul_one_div, le_div_iff₀ hch_pos]
    have hch_eq : p.1.card + p.2.card = 2 * p.1.card := by omega
    rw [hch_eq]
    have hnat : 2 ^ (m - 1 - 2 * p.1.card) * (2 * Nat.choose (2 * p.1.card) p.1.card) ≤
        2 ^ (m - 1 - 2 * p.1.card) * 4 ^ p.1.card :=
      Nat.mul_le_mul_left _ hch_le
    have hpow : 2 ^ (m - 1 - 2 * p.1.card) * 4 ^ p.1.card = 2 ^ (m - 1) := by
      have h4 : 4 ^ p.1.card = 2 ^ (2 * p.1.card) := by
        rw [pow_mul]; norm_num
      rw [h4, ← pow_add, Nat.sub_add_cancel hle_m1]
    have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    have hnat2 : 2 ^ (m - 1 - 2 * p.1.card) * Nat.choose (2 * p.1.card) p.1.card ≤ 2 ^ (m - 2) := by
      rw [hpow, hpow2] at hnat
      have : 2 * (2 ^ (m - 1 - 2 * p.1.card) * Nat.choose (2 * p.1.card) p.1.card) ≤ 2 * 2 ^ (m - 2) := by
        linarith
      exact Nat.le_of_mul_le_mul_left this (by decide)
    exact_mod_cast hnat2
  have hR : ((SameLayerSubsets g i).card : ℝ) ≤ (2 : ℝ) ^ (m - 2) := by
    rw [hsum_nat, Nat.cast_sum]
    calc ∑ p ∈ BalancedRels g i, ((2 ^ (m - 1 - 2 * p.1.card) : ℕ) : ℝ)
        ≤ ∑ p ∈ BalancedRels g i,
            (2 : ℝ) ^ (m - 2) * (1 / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ (m - 2) *
            ∑ p ∈ BalancedRels g i, (1 / ((Nat.choose (p.1.card + p.2.card) p.1.card : ℕ) : ℝ)) :=
          (Finset.mul_sum ..).symm
      _ ≤ (2 : ℝ) ^ (m - 2) * 1 := mul_le_mul_of_nonneg_left hbol (by positivity)
      _ = (2 : ℝ) ^ (m - 2) := mul_one _
  exact_mod_cast hR

omit [Fintype G] in
/-- Single-direction layer-boundary lower bound:
if `2 • diff g i ≠ 0` and `2 ≤ m`, then `∑_k |(2a_i + L_k^{(-i)}) \ L_k^{(-i)}| ≥ 2^(m - 2)`. -/
theorem layer_exit_sum_ge_quarter_pow (hm : 2 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) (h2a : 2 • diff g i ≠ 0) :
    2 ^ (m - 2) ≤
      ∑ k ∈ Finset.range m,
        (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card := by
  classical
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
      omega
    rw [← Finset.card_biUnion]
    · congr 1
      ext S
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨k, _, ⟨hS, rfl⟩, hnot⟩; exact ⟨hS, hnot⟩
      · rintro ⟨hS, hnot⟩; exact ⟨S.card, hcard_lt S hS, ⟨hS, rfl⟩, hnot⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hsum_bad]
  have hpart :
      (SameLayerSubsets g i).card +
      ((HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∉ HalfLayer g i S.card)).card =
      (HalfSubsets i).card := by
    have := Finset.sum_filter_add_sum_filter_not (HalfSubsets i)
      (fun S => 2 • diff g i + ssum g S ∈ HalfLayer g i S.card) (fun _ => (1 : ℕ))
    simpa [SameLayerSubsets] using this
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
  have hsame := card_sameLayer_le_quarter_pow hm g hg i h2a
  have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
  omega

/-- **Single-Direction Bollobás + Chernoff–MGF Gap**:
If `2 ≤ m`, `g : Fin (m + 1) → G` is valid, `2 • diff g i ≠ 0` for some `i`, and `2^m < |G|`,
then `2^m + 2^m / (12 * √(m * log (m + 1))) ≤ |G|`. -/
theorem single_dir_bollobas_mgf_gap (hm : 2 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) (h2a : 2 • diff g i ≠ 0)
    (hstrict : 2 ^ m < Fintype.card G) :
    (2 : ℝ) ^ m +
      (2 : ℝ) ^ m / (12 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) ≤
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
  set D : ℝ := 12 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))
  have hD_pos : 0 < D := by positivity
  by_cases hm5 : m < 5
  · have hE1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
      have hnat : 2 ^ m + 1 ≤ Fintype.card G := hstrict
      have hR : (2 : ℝ) ^ m + 1 ≤ (Fintype.card G : ℝ) := by exact_mod_cast hnat
      linarith
    have hD_ge : 12 * Real.sqrt (m : ℝ) ≤ D := by
      dsimp [D]
      have hsq : Real.sqrt (m : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    have hsq_nat : (2 ^ m) ^ 2 ≤ 144 * m := by
      interval_cases m <;> norm_num
    have hsq_R : ((2 : ℝ) ^ m) ^ 2 ≤ (12 * Real.sqrt (m : ℝ)) ^ 2 := by
      have h1 : (12 * Real.sqrt (m : ℝ)) ^ 2 = 144 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
      rw [h1]
      exact_mod_cast hsq_nat
    have h2m_le_D : (2 : ℝ) ^ m ≤ D :=
      le_trans (le_of_sq_le_sq hsq_R (by positivity)) hD_ge
    have hdiv1 : (2 : ℝ) ^ m / D ≤ 1 := (div_le_one hD_pos).mpr h2m_le_D
    linarith
  · push Not at hm5
    have hm5R : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    by_contra hlt_goal
    push Not at hlt_goal
    set E0 : ℝ := (2 : ℝ) ^ m / D
    have hE0_pos : 0 < E0 := by positivity
    have hE_lt : ((Fintype.card G - 2 ^ m : ℕ) : ℝ) < E0 := by
      have hsub : ((Fintype.card G - 2 ^ m : ℕ) : ℝ) = (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
        rw [Nat.cast_sub (le_of_lt hstrict), Nat.cast_pow, Nat.cast_ofNat]
      linarith
    have hrt_ge2 : (2 : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hD_ge_2e : 2 * Real.exp 1 ≤ D := by
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      dsimp [D]; linarith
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
    set L : ℝ := Real.log (D / 2)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      dsimp [L]
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
    set t : ℝ := Real.sqrt (8 * L / (m : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = 8 * L / (m : ℝ) := Real.sq_sqrt (by positivity)
    have hlb : (2 : ℝ) ^ (m - 2) ≤
        ∑ k ∈ Finset.range m,
          ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) := by
      have hnat := layer_exit_sum_ge_quarter_pow hm g hg i h2a
      have hR : ((2 ^ (m - 2) : ℕ) : ℝ) ≤
          ((∑ k ∈ Finset.range m,
            (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℕ) : ℝ) := by
        exact_mod_cast hnat
      simpa [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sum] using hR
    have hub :
        ∑ k ∈ Finset.range m,
          ((((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card : ℝ) ≤
        E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) := by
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
    have hD2_lt : D / 2 < ((m + 1 : ℕ) : ℝ) ^ 3 := by
      have hlog_le_m : Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((m + 1 : ℕ) : ℝ) by positivity)
        linarith
      have hsqrt_le : Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) := by
        rw [Real.sqrt_le_left (by positivity)]
        have hm_le : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have h1 : (m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul hm_le hlog_le_m (le_of_lt hlog_pos) (by positivity)
        linarith [sq ((m + 1 : ℕ) : ℝ)]
      have hm1_ge6 : (6 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 6 ≤ m + 1 by omega)
      have hsq_gt6 : (6 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have h6_lt : 6 * ((m + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 3 := by
        have hpos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        nlinarith
      have hD2_le : D / 2 ≤ 6 * ((m + 1 : ℕ) : ℝ) := by
        dsimp [D]; linarith
      linarith
    have hL_lt : L < 3 * Real.log ((m + 1 : ℕ) : ℝ) := by
      dsimp [L]
      have h1 : Real.log (D / 2) < Real.log (((m + 1 : ℕ) : ℝ) ^ 3) :=
        Real.log_lt_log (by positivity) hD2_lt
      rw [Real.log_pow] at h1
      simpa using h1
    have hsqrt_ratio : 1 + Real.sqrt (2 * (m : ℝ) * L) <
        3 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
      have h1 : Real.sqrt (2 * (m : ℝ) * L) <
          Real.sqrt (6 * ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) := by
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        have : 2 * (m : ℝ) * L < 2 * (m : ℝ) * (3 * Real.log ((m + 1 : ℕ) : ℝ)) :=
          mul_lt_mul_of_pos_left hL_lt (by positivity)
        linarith
      have h6 : Real.sqrt (6 * ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) =
          Real.sqrt 6 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
        Real.sqrt_mul (by norm_num) _
      have hrt6 : Real.sqrt 6 < (2.5 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hmul6 : Real.sqrt 6 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) <
          2.5 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) :=
        mul_lt_mul_of_pos_right hrt6 hsqrt_pos
      linarith
    have hcontra : E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) < (2 : ℝ) ^ (m - 2) := by
      have h4 : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
        have hpow : 2 ^ m = 4 * 2 ^ (m - 2) := by
          conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
          ring
        exact_mod_cast hpow
      have h1 : E0 * (1 + Real.sqrt (2 * (m : ℝ) * L)) <
          E0 * (3 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) :=
        mul_lt_mul_of_pos_left hsqrt_ratio hE0_pos
      have h2 : E0 * (3 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) = (2 : ℝ) ^ (m - 2) := by
        dsimp [E0, D]
        rw [h4]
        field_simp [ne_of_gt hsqrt_pos]; ring
      linarith
    linarith

/-- **HEADLINE THEOREM (Universal Bollobás–MGF `Ω(2^(n-1) / √(n log n))` Lower Bound)**:
For **every** finite abelian group `G`, every `n ≥ 3`, and every valid `n`-tuple `g : Fin n → G`:
**either** `|G| = 2 ^ (n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
**or** `(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (12 * √((n - 1) * log n)) ≤ |G|`. -/
theorem non_elem2_abelian_bollobas_mgf_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 3 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      (2 : ℝ) ^ (n - 1) +
        (2 : ℝ) ^ (n - 1) / (12 * Real.sqrt (((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
        (Fintype.card G : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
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
    have hge : 2 ^ m ≤ Fintype.card G := card_ge_two_pow g hg
    have hstrict : 2 ^ m < Fintype.card G := lt_of_le_of_ne hge (Ne.symm hEq)
    by_cases hall2 : ∀ i : Fin m, 2 • diff g i = 0
    · let G2 : AddSubgroup G :=
        { carrier := {x : G | 2 • x = 0}
          zero_mem' := by simp
          add_mem' := fun {x y} hx hy => by
            change 2 • (x + y) = 0; rw [smul_add]; exact by rw [hx, hy, add_zero]
          neg_mem' := fun {x} hx => by
            change 2 • (-x) = 0; rw [smul_neg]; exact by rw [hx, neg_zero] }
      have hSigma_sub : (SigmaSet g : Set G) ⊆ (G2 : Set G) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨S, _, rfl⟩
        change 2 • ssum g S = 0
        unfold ssum
        rw [Finset.smul_sum]
        exact Finset.sum_eq_zero fun j _ => hall2 j
      have hG2_ge : 2 ^ m ≤ Fintype.card G2 := by
        have h1 : (SigmaSet g).card ≤ (Finset.univ.filter (fun x : G => x ∈ G2)).card := by
          refine Finset.card_le_card fun x hx => ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigma_sub hx⟩
        rw [card_sigmaSet g hg, ← Fintype.card_subtype] at h1
        exact h1
      have hbig : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
        by_cases hG2_eq : Fintype.card G2 = Fintype.card G
        · have hall_G : ∀ x : G, 2 • x = 0 := by
            intro x
            have hcard_filt : (Finset.univ.filter (fun y : G => y ∈ G2)).card = Fintype.card G := by
              rw [← Fintype.card_subtype]; exact hG2_eq
            have hfilt_univ : Finset.univ.filter (fun y : G => y ∈ G2) = Finset.univ :=
              Finset.eq_univ_of_card _ hcard_filt
            have hx_mem : x ∈ Finset.univ.filter (fun y : G => y ∈ G2) := by
              rw [hfilt_univ]; exact Finset.mem_univ x
            exact (Finset.mem_filter.mp hx_mem).2
          obtain ⟨t, ht1, htn, V, h, hV_card, _, hh_no2⟩ :=
            iterated_two_torsion_reduction (m + 1) (by omega) g hg
          have ht_eq1 : t = 1 := by
            by_contra hne
            have ht2 : 2 ≤ t := by omega
            have h2q : 2 • (h ⟨0, by omega⟩ - h ⟨1, by omega⟩) = 0 := by
              obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective V (h ⟨0, by omega⟩ - h ⟨1, by omega⟩)
              rw [← hx, ← map_nsmul, hall_G x, map_zero]
            exact hh_no2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) h2q
          subst ht_eq1
          have hLagV : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
            simpa [AddSubgroup.index_eq_card] using V.index_mul_card
          rw [hV_card, Nat.add_sub_cancel, Nat.card_eq_fintype_card (α := G)] at hLagV
          have hidx_ge2 : 2 ≤ Nat.card (G ⧸ V) := by
            have hpos : 0 < Nat.card (G ⧸ V) := Nat.card_pos
            by_contra hlt
            have h1 : Nat.card (G ⧸ V) = 1 := by omega
            rw [h1, one_mul] at hLagV
            exact hEq hLagV.symm
          have h2m1 : 2 * 2 ^ m ≤ Fintype.card G := by
            rw [← hLagV]; exact Nat.mul_le_mul_right _ hidx_ge2
          have hpow_eq : 2 * 2 ^ m = 4 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            ring
          omega
        · have hLag : Nat.card (G ⧸ G2) * Nat.card G2 = Nat.card G := by
            simpa [AddSubgroup.index_eq_card] using G2.index_mul_card
          rw [Nat.card_eq_fintype_card (α := G2), Nat.card_eq_fintype_card (α := G)] at hLag
          have hidx_ge2 : 2 ≤ Nat.card (G ⧸ G2) := by
            have hpos : 0 < Nat.card (G ⧸ G2) := Nat.card_pos
            by_contra hlt
            have h1 : Nat.card (G ⧸ G2) = 1 := by omega
            rw [h1, one_mul] at hLag
            exact hG2_eq hLag
          have h2m1 : 2 * 2 ^ m ≤ Fintype.card G := by
            calc 2 * 2 ^ m ≤ Nat.card (G ⧸ G2) * Fintype.card G2 := Nat.mul_le_mul hidx_ge2 hG2_ge
              _ = Fintype.card G := hLag
          have hpow_eq : 2 * 2 ^ m = 4 * 2 ^ (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
            ring
          omega
      have hG_R : 3 * (2 : ℝ) ^ (m - 1) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hbig
      have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
        rw [← pow_succ', show (m - 1) + 1 = m by omega]
      have hlog_ge1 : (1 : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
        rw [← Real.log_exp 1]
        refine Real.log_le_log (Real.exp_pos 1) ?_
        have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
        have hm3 : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 1 by omega)
        linarith
      have hD_ge2 : (2 : ℝ) ≤ 12 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have h1 : (1 : ℝ) ≤ Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
        linarith
      have hdiv_half : (2 : ℝ) ^ m / (12 * Real.sqrt ((m : ℝ) * Real.log ((m + 1 : ℕ) : ℝ))) ≤
          (2 : ℝ) ^ m / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge2
      linarith
    · push Not at hall2
      obtain ⟨i, h2a⟩ := hall2
      exact single_dir_bollobas_mgf_gap hm g hg i h2a hstrict

/-- **Corollary 1 (Cyclic Group Bollobás–MGF Lower Bound, Verbatim `IsValidMod`)**:
For every `n ≥ 3`, `N > 0`, and valid `n`-subset `A ⊆ ZMod N`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (12 * √((n - 1) * log n)) ≤ N`. -/
theorem cyclic_min_modulus_bollobas_mgf_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (2 : ℝ) ^ (n - 1) +
      (2 : ℝ) ^ (n - 1) / (12 * Real.sqrt (((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤ (N : ℝ) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_bollobas_mgf_gap n hn g hg with ⟨hcard_eq, hexp2⟩ | hgap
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

/-- **Corollary 2 (Odd-Order Finite Abelian Group Bollobás–MGF Lower Bound)**:
For every odd-order finite abelian group `G`, `n ≥ 3`, and valid `n`-tuple `g : Fin n → G`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (12 * √((n - 1) * log n)) ≤ |G|`. -/
theorem odd_order_abelian_bollobas_mgf_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 3 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    (2 : ℝ) ^ (n - 1) +
      (2 : ℝ) ^ (n - 1) / (12 * Real.sqrt (((n - 1 : ℕ) : ℝ) * Real.log (n : ℝ))) ≤
      (Fintype.card G : ℝ) := by
  rcases non_elem2_abelian_bollobas_mgf_gap n hn g hg with ⟨hcard_eq, _⟩ | hgap
  · exfalso
    rw [hcard_eq] at hodd
    obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
    rw [hk, pow_succ'] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul _)
  · exact hgap

/-! ### Clamped Linear Potential + Chebyshev Upgrade: `Ω(2^(n-1) / √(n-1))` (No `√log n` Factor) -/

/-- Exact variance of subset cardinality on `U.powerset`:
`∑ S ∈ U.powerset, (2 * |S| - |U|)^2 = |U| * 2^|U|`. -/
private lemma powerset_card_variance_int {α : Type*} [DecidableEq α] (U : Finset α) :
    ∑ S ∈ U.powerset, (2 * (S.card : ℤ) - (U.card : ℤ)) ^ 2 = (U.card : ℤ) * 2 ^ U.card := by
  induction U using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha]
    · have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
        intro S₁ hS₁ S₂ hS₂ h
        have h1 : a ∉ S₁ := fun hm => ha (Finset.mem_powerset.mp hS₁ hm)
        have h2 : a ∉ S₂ := fun hm => ha (Finset.mem_powerset.mp hS₂ hm)
        rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, h]
      rw [Finset.sum_image hinj]
      have hterm : ∑ S ∈ s.powerset,
            (2 * (((insert a S).card : ℕ) : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2 =
          ∑ S ∈ s.powerset, (2 * (S.card : ℤ) - (s.card : ℤ) + 1) ^ 2 := by
        refine Finset.sum_congr rfl fun S hS => ?_
        have haS : a ∉ S := fun hm => ha (Finset.mem_powerset.mp hS hm)
        rw [Finset.card_insert_of_notMem haS]
        push_cast; ring
      have hterm0 : ∑ S ∈ s.powerset,
            (2 * (S.card : ℤ) - ((s.card + 1 : ℕ) : ℤ)) ^ 2 =
          ∑ S ∈ s.powerset, (2 * (S.card : ℤ) - (s.card : ℤ) - 1) ^ 2 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        push_cast; ring
      rw [hterm, hterm0, ← Finset.sum_add_distrib]
      have hcomb : ∑ S ∈ s.powerset,
            ((2 * (S.card : ℤ) - (s.card : ℤ) - 1) ^ 2 +
              (2 * (S.card : ℤ) - (s.card : ℤ) + 1) ^ 2) =
          ∑ S ∈ s.powerset, (2 * (2 * (S.card : ℤ) - (s.card : ℤ)) ^ 2 + 2) := by
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hcomb, Finset.sum_add_distrib, ← Finset.mul_sum, ih, Finset.sum_const,
        Finset.card_powerset, nsmul_eq_mul]
      push_cast
      rw [pow_succ]
      ring
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rw [Finset.mem_image] at hS2
      obtain ⟨T, _, rfl⟩ := hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))

omit [Fintype G] in
/-- **Clamped Linear Potential Telescoping Bound**:
For any `W ≥ 1`, letting `c = (m - 1) / 2` and `Tail` be the half-subsets with
`|S| ≤ c - W` or `|S| ≥ c + W + 1`, the single-direction layer-exit count is bounded by
`(2 * W + 1) * |ExitSubsets g i| + |Tail|`. -/
private lemma clamped_potential_exit_and_tail (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (i : Fin m) (W : ℕ) (hW : 1 ≤ W) :
    let c : ℕ := (m - 1) / 2
    let Tail : Finset (Finset (Fin m)) :=
      (HalfSubsets i).filter (fun S => (S.card : ℤ) ≤ (c : ℤ) - (W : ℤ) ∨
        (c : ℤ) + (W : ℤ) + 1 ≤ (S.card : ℤ))
    ∑ k ∈ Finset.range m,
        (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card ≤
      (2 * W + 1) * (ExitSubsets g i).card + Tail.card := by
  classical
  intro c Tail
  let φ : ℕ → ℤ := fun k => max (-(W : ℤ)) (min (W : ℤ) ((k : ℤ) - (c : ℤ)))
  have hφ_le : ∀ k : ℕ, φ k ≤ (W : ℤ) := fun k => by dsimp [φ]; omega
  have hφ_ge : ∀ k : ℕ, -(W : ℤ) ≤ φ k := fun k => by dsimp [φ]; omega
  have hφ_mono : ∀ {a b : ℕ}, a ≤ b → φ a ≤ φ b := fun h => by dsimp [φ]; omega
  have hφ_step : ∀ {a b : ℕ}, b < a →
      ¬ ((a : ℤ) ≤ (c : ℤ) - (W : ℤ) ∨ (c : ℤ) + (W : ℤ) + 1 ≤ (a : ℤ)) →
      (1 : ℤ) ≤ φ a - φ b := by
    intro a b hba hnot
    dsimp [φ] at *
    omega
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
  let bad := (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∉ HalfLayer g i S.card)
  have hsum_bad :
      ∑ k ∈ Finset.range m,
        (((HalfLayer g i k).image (fun x => 2 • diff g i + x)) \ HalfLayer g i k).card =
      bad.card := by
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
      simp only [bad, Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨k, _, ⟨hS, rfl⟩, hnot⟩; exact ⟨hS, hnot⟩
      · rintro ⟨hS, hnot⟩; exact ⟨S.card, hcard_lt S hS, ⟨hS, rfl⟩, hnot⟩
    · intro k₁ _ k₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S h1 h2
      rw [Finset.mem_filter, Finset.mem_filter] at h1 h2
      exact hne (h1.1.2.symm.trans h2.1.2)
  rw [hsum_bad]
  let X := (HalfSubsets i).filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)
  let Y := (HalfSubsets i).filter (fun T => ssum g T - 2 • diff g i ∈ HalfCube g i)
  let badStay := bad.filter (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i)
  let badExit := bad.filter (fun S => 2 • diff g i + ssum g S ∉ HalfCube g i)
  let badStayMid := badStay.filter (fun S => S ∉ Tail)
  let badStayTail := badStay.filter (fun S => S ∈ Tail)
  have hsplit1 : bad.card = badStay.card + badExit.card := by
    have := Finset.sum_filter_add_sum_filter_not bad
      (fun S => 2 • diff g i + ssum g S ∈ HalfCube g i) (fun _ => (1 : ℕ))
    simpa [badStay, badExit] using this.symm
  have hsplit2 : badStay.card = badStayMid.card + badStayTail.card := by
    have := Finset.sum_filter_add_sum_filter_not badStay (fun S => S ∉ Tail) (fun _ => (1 : ℕ))
    have hnot : badStay.filter (fun S => ¬ (S ∉ Tail)) = badStayTail := by
      ext S; simp [badStayTail]
    rw [hnot] at this
    simpa [badStayMid] using this.symm
  have hbadExit_le : badExit.card ≤ (ExitSubsets g i).card := by
    refine Finset.card_le_card fun S hS => ?_
    rw [Finset.mem_filter, Finset.mem_filter] at hS
    exact Finset.mem_filter.mpr ⟨hS.1.1, hS.2⟩
  have hbadTail_le : badStayTail.card ≤ Tail.card := by
    refine Finset.card_le_card fun S hS => (Finset.mem_filter.mp hS).2
  let f : Finset (Fin m) → Finset (Fin m) := fun S =>
    if hS : 2 • diff g i + ssum g S ∈ HalfCube g i then
      Classical.choose (Finset.mem_image.mp hS)
    else S
  have hf_spec : ∀ S ∈ X, f S ∈ HalfSubsets i ∧ ssum g (f S) = 2 • diff g i + ssum g S := by
    intro S hS
    have hmem : 2 • diff g i + ssum g S ∈ HalfCube g i := (Finset.mem_filter.mp hS).2
    simp only [f, hmem, ↓reduceDIte]
    exact Classical.choose_spec (Finset.mem_image.mp hmem)
  have hf_le : ∀ S ∈ X, (f S).card ≤ S.card := by
    intro S hS
    have hiS : i ∉ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
    have hfs := hf_spec S hS
    have hifS : i ∉ f S := (Finset.mem_filter.mp hfs.1).2
    exact level_drop g hg i hiS hifS hfs.2.symm
  have hmid_sub_X : badStayMid ⊆ X := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hS
    exact Finset.mem_filter.mpr ⟨hS.1.1.1, hS.1.2⟩
  have hmid_step : ∀ S ∈ badStayMid, (1 : ℤ) ≤ φ S.card - φ (f S).card := by
    intro S hS
    have hSX : S ∈ X := hmid_sub_X hS
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hS
    have hle := hf_le S hSX
    have hne : (f S).card ≠ S.card := by
      intro heq
      apply hS.1.1.2
      rw [HalfLayer, Finset.mem_image]
      exact ⟨f S, Finset.mem_filter.mpr ⟨(hf_spec S hSX).1, heq⟩, (hf_spec S hSX).2⟩
    have hlt : (f S).card < S.card := lt_of_le_of_ne hle hne
    have hnotTail : ¬ ((S.card : ℤ) ≤ (c : ℤ) - (W : ℤ) ∨ (c : ℤ) + (W : ℤ) + 1 ≤ (S.card : ℤ)) := by
      intro hcond
      exact hS.2 (Finset.mem_filter.mpr ⟨hS.1.1.1, hcond⟩)
    exact hφ_step hlt hnotTail
  have hmid_le_sum : (badStayMid.card : ℤ) ≤ ∑ S ∈ X, (φ S.card - φ (f S).card) := by
    calc (badStayMid.card : ℤ)
        = ∑ _S ∈ badStayMid, (1 : ℤ) := by simp
      _ ≤ ∑ S ∈ badStayMid, (φ S.card - φ (f S).card) := Finset.sum_le_sum hmid_step
      _ ≤ ∑ S ∈ X, (φ S.card - φ (f S).card) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmid_sub_X
            (fun S hS _ => sub_nonneg.mpr (hφ_mono (hf_le S hS)))
  have hsum_f : ∑ S ∈ X, φ (f S).card = ∑ T ∈ Y, φ T.card := by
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
  have htel : ∑ S ∈ X, φ S.card - ∑ T ∈ Y, φ T.card =
      ∑ T ∈ EntrySubsets g i, φ T.card - ∑ S ∈ ExitSubsets g i, φ S.card := by
    have hsumX : ∑ S ∈ X, φ S.card + ∑ S ∈ ExitSubsets g i, φ S.card =
        ∑ S ∈ HalfSubsets i, φ S.card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    have hsumY : ∑ T ∈ Y, φ T.card + ∑ T ∈ EntrySubsets g i, φ T.card =
        ∑ T ∈ HalfSubsets i, φ T.card :=
      Finset.sum_filter_add_sum_filter_not _ _ _
    linarith
  have hcard_eq := (exit_entry_card_and_weight g hg i).1
  have hEntry_ub : ∑ T ∈ EntrySubsets g i, φ T.card ≤ (W : ℤ) * (EntrySubsets g i).card := by
    calc ∑ T ∈ EntrySubsets g i, φ T.card
        ≤ ∑ _T ∈ EntrySubsets g i, (W : ℤ) := Finset.sum_le_sum fun T _ => hφ_le T.card
      _ = (W : ℤ) * (EntrySubsets g i).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hExit_lb : -((W : ℤ) * (ExitSubsets g i).card) ≤ ∑ S ∈ ExitSubsets g i, φ S.card := by
    calc -((W : ℤ) * (ExitSubsets g i).card)
        = ∑ _S ∈ ExitSubsets g i, (-(W : ℤ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ S ∈ ExitSubsets g i, φ S.card := Finset.sum_le_sum fun S _ => hφ_ge S.card
  have hmid_ub_Z : (badStayMid.card : ℤ) ≤ 2 * (W : ℤ) * ((ExitSubsets g i).card : ℤ) := by
    rw [Finset.sum_sub_distrib, hsum_f, htel] at hmid_le_sum
    rw [hcard_eq] at hEntry_ub
    linarith
  have hmid_ub : badStayMid.card ≤ 2 * W * (ExitSubsets g i).card := by exact_mod_cast hmid_ub_Z
  nlinarith

/-- **Single-Direction Bollobás + Chebyshev `Ω(2^m / √m)` Gap** (for `m ≥ 11`):
If `11 ≤ m`, `g : Fin (m + 1) → G` is valid, and `2 • diff g i ≠ 0`, then
`2^m + 2^m / (20 * √m) ≤ |G|`. -/
theorem single_dir_bollobas_sqrt_gap (hm : 11 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) (h2a : 2 • diff g i ≠ 0) :
    (2 : ℝ) ^ m + (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ (Fintype.card G : ℝ) := by
  classical
  let W : ℕ := Nat.sqrt (2 * (m - 1)) + 1
  have hW1 : 1 ≤ W := by omega
  let c : ℕ := (m - 1) / 2
  let Tail : Finset (Finset (Fin m)) :=
    (HalfSubsets i).filter (fun S => (S.card : ℤ) ≤ (c : ℤ) - (W : ℤ) ∨
      (c : ℤ) + (W : ℤ) + 1 ≤ (S.card : ℤ))
  -- 1. Chebyshev upper bound on `Tail.card`: `4 * Tail.card ≤ 2^(m - 2)`.
  have hTail_le : 4 * Tail.card ≤ 2 ^ (m - 2) := by
    have hhalf_eq : HalfSubsets i = (Finset.univ.erase i).powerset := by
      ext S
      simp only [HalfSubsets, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
      constructor
      · intro hiS j hj
        exact Finset.mem_erase.mpr ⟨fun hji => hiS (hji ▸ hj), Finset.mem_univ j⟩
      · intro hsub hiS
        exact (Finset.mem_erase.mp (hsub hiS)).1 rfl
    have hU_card : (Finset.univ.erase i).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hvar : ∑ S ∈ HalfSubsets i, (2 * (S.card : ℤ) - ((m - 1 : ℕ) : ℤ)) ^ 2 =
        ((m - 1 : ℕ) : ℤ) * 2 ^ (m - 1) := by
      rw [hhalf_eq]
      simpa [hU_card] using powerset_card_variance_int (Finset.univ.erase i)
    have hTail_sq : ∀ S ∈ Tail, 4 * (W : ℤ) ^ 2 ≤ (2 * (S.card : ℤ) - ((m - 1 : ℕ) : ℤ)) ^ 2 := by
      intro S hS
      have hcond := (Finset.mem_filter.mp hS).2
      have hc2 : 2 * c ≤ m - 1 ∧ m - 1 ≤ 2 * c + 1 := by dsimp [c]; omega
      rcases hcond with hlo | hhi
      · have hdiff : 2 * (S.card : ℤ) - ((m - 1 : ℕ) : ℤ) ≤ -(2 * (W : ℤ)) := by omega
        nlinarith
      · have hdiff : 2 * (W : ℤ) ≤ 2 * (S.card : ℤ) - ((m - 1 : ℕ) : ℤ) := by omega
        nlinarith
    have hcheb_Z : (Tail.card : ℤ) * (4 * (W : ℤ) ^ 2) ≤ ((m - 1 : ℕ) : ℤ) * 2 ^ (m - 1) := by
      calc (Tail.card : ℤ) * (4 * (W : ℤ) ^ 2)
          = ∑ _S ∈ Tail, (4 * (W : ℤ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ Tail, (2 * (S.card : ℤ) - ((m - 1 : ℕ) : ℤ)) ^ 2 := Finset.sum_le_sum hTail_sq
        _ ≤ ∑ S ∈ HalfSubsets i, (2 * (S.card : ℤ) - ((m - 1 : ℕ) : ℤ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => sq_nonneg _)
        _ = ((m - 1 : ℕ) : ℤ) * 2 ^ (m - 1) := hvar
    have hW_sq : 2 * (m - 1) < W ^ 2 := by
      dsimp [W]
      simpa [sq] using Nat.lt_succ_sqrt (2 * (m - 1))
    have hcheb_nat : Tail.card * (4 * W ^ 2) ≤ (m - 1) * 2 ^ (m - 1) := by exact_mod_cast hcheb_Z
    have h8 : (m - 1) * (8 * Tail.card) ≤ (m - 1) * 2 ^ (m - 1) := by
      calc (m - 1) * (8 * Tail.card)
          = Tail.card * (8 * (m - 1)) := by ring
        _ ≤ Tail.card * (4 * W ^ 2) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (m - 1) * 2 ^ (m - 1) := hcheb_nat
    have h8_le : 8 * Tail.card ≤ 2 ^ (m - 1) := Nat.le_of_mul_le_mul_left h8 (by omega)
    have hpow2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
    omega
  -- 2. Combine Bollobás lower bound with Clamped Potential upper bound:
  have hlb := layer_exit_sum_ge_quarter_pow (by omega) g hg i h2a
  have hub := clamped_potential_exit_and_tail g hg i W hW1
  have hex := card_exitSubsets_le_excess g hg i
  have hmain_nat : 3 * 2 ^ m ≤ 16 * (2 * W + 1) * (Fintype.card G - 2 ^ m) := by
    have h1 : 3 * 2 ^ (m - 2) ≤ 4 * (2 * W + 1) * (ExitSubsets g i).card := by
      have hcomb : 2 ^ (m - 2) ≤ (2 * W + 1) * (ExitSubsets g i).card + Tail.card := le_trans hlb hub
      have hassoc : 4 * ((2 * W + 1) * (ExitSubsets g i).card) = 4 * (2 * W + 1) * (ExitSubsets g i).card := by ring
      linarith
    have h2 : 3 * 2 ^ (m - 2) ≤ 4 * (2 * W + 1) * (Fintype.card G - 2 ^ m) :=
      le_trans h1 (Nat.mul_le_mul_left _ hex)
    have h4pow : 2 ^ m = 4 * 2 ^ (m - 2) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
      ring
    linarith
  -- 3. Bound `16 * (2 * W + 1) ≤ 60 * √m` for `m ≥ 11`:
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hW_le_sqrt : (W : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) + 1 := by
    have hsq : (Nat.sqrt (2 * (m - 1)) : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
      have hnat : Nat.sqrt (2 * (m - 1)) ^ 2 ≤ 2 * m := by
        calc Nat.sqrt (2 * (m - 1)) ^ 2
            = Nat.sqrt (2 * (m - 1)) * Nat.sqrt (2 * (m - 1)) := by ring
          _ ≤ 2 * (m - 1) := Nat.sqrt_le (2 * (m - 1))
          _ ≤ 2 * m := by omega
      exact_mod_cast hnat
    have h1 : (Nat.sqrt (2 * (m - 1)) : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) :=
      (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
    dsimp [W]; push_cast; linarith
  have hcoeff : 16 * (2 * (W : ℝ) + 1) ≤ 60 * Real.sqrt (m : ℝ) := by
    have hrt2 : Real.sqrt 2 < (1.415 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hrt11 : (3.31 : ℝ) < Real.sqrt (m : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]
      have hm11R : (11 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hmul_rt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by norm_num) (m : ℝ)
    nlinarith
  have hge_pow : 2 ^ m ≤ Fintype.card G := card_ge_two_pow g hg
  have hmain_R : 3 * (2 : ℝ) ^ m ≤ 16 * (2 * (W : ℝ) + 1) * ((Fintype.card G : ℝ) - (2 : ℝ) ^ m) := by
    have h1 : (3 * (2 ^ m : ℕ) : ℝ) ≤
        ((16 * (2 * W + 1) * (Fintype.card G - 2 ^ m) : ℕ) : ℝ) := by
      exact_mod_cast hmain_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hge_pow] at h1
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h1
  have hdiff_nn : 0 ≤ (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ m ≤ (Fintype.card G : ℝ) := by exact_mod_cast hge_pow
    linarith
  have h60 : 3 * (2 : ℝ) ^ m ≤ 60 * Real.sqrt (m : ℝ) * ((Fintype.card G : ℝ) - (2 : ℝ) ^ m) :=
    le_trans hmain_R (mul_le_mul_of_nonneg_right hcoeff hdiff_nn)
  have hdiv : (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **HEADLINE THEOREM (Universal Bollobás–Chebyshev `Ω(2^(n-1) / √(n-1))` Lower Bound)**:
For **every** finite abelian group `G`, every `n ≥ 3`, and every valid `n`-tuple `g : Fin n → G`:
**either** `|G| = 2 ^ (n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
**or** `(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (20 * √(n - 1)) ≤ |G|`.
Removes the `√(log n)` factor completely via clamped linear potential + Chebyshev! -/
theorem non_elem2_abelian_bollobas_sqrt_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 3 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (20 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤
        (Fintype.card G : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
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
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    by_cases hm11 : m < 11
    · rcases non_elem2_abelian_gap (m + 1) (by omega) g hg with ⟨hEq', _⟩ | hmin
      · simp only [Nat.add_sub_cancel] at hEq'
        exact absurd hEq' hEq
      · simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] at hmin
        have h1 : (2 : ℝ) ^ m + (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ 3 * (2 : ℝ) ^ (m - 1) := by
          have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', show (m - 1) + 1 = m by omega]
          have hD_ge2 : (2 : ℝ) ≤ 20 * Real.sqrt (m : ℝ) := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
            linarith
          have hdiv_half : (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ (2 : ℝ) ^ m / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge2
          linarith
        have h2 : (2 : ℝ) ^ m + (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ (2 : ℝ) ^ m + 2 * (m : ℝ) := by
          have hsq_nat : (2 ^ m) ^ 2 ≤ 1600 * m ^ 3 := by
            interval_cases m <;> norm_num
          have hsq_R : ((2 : ℝ) ^ m) ^ 2 ≤ (40 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
            have h1600 : (40 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = 1600 * (m : ℝ) ^ 3 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
            rw [h1600]
            exact_mod_cast hsq_nat
          have hle_prod : (2 : ℝ) ^ m ≤ 40 * (m : ℝ) * Real.sqrt (m : ℝ) :=
            le_of_sq_le_sq hsq_R (by positivity)
          have hdiv_2m : (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ 2 * (m : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        have hmin_R : min (3 * (2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m + 2 * (m : ℝ)) ≤ (Fintype.card G : ℝ) := by
          have hcast : ((min (3 * 2 ^ (m - 1)) (2 ^ m + 2 * m) : ℕ) : ℝ) ≤ (Fintype.card G : ℝ) := by
            exact_mod_cast hmin
          simpa [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat] using hcast
        exact le_trans (le_min h1 h2) hmin_R
    · push Not at hm11
      by_cases hall2 : ∀ i : Fin m, 2 • diff g i = 0
      · let G2 : AddSubgroup G :=
          { carrier := {x : G | 2 • x = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              change 2 • (x + y) = 0; rw [smul_add]; exact by rw [hx, hy, add_zero]
            neg_mem' := fun {x} hx => by
              change 2 • (-x) = 0; rw [smul_neg]; exact by rw [hx, neg_zero] }
        have hSigma_sub : (SigmaSet g : Set G) ⊆ (G2 : Set G) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨S, _, rfl⟩
          change 2 • ssum g S = 0
          unfold ssum
          rw [Finset.smul_sum]
          exact Finset.sum_eq_zero fun j _ => hall2 j
        have hG2_ge : 2 ^ m ≤ Fintype.card G2 := by
          have h1 : (SigmaSet g).card ≤ (Finset.univ.filter (fun x : G => x ∈ G2)).card := by
            refine Finset.card_le_card fun x hx => ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigma_sub hx⟩
          rw [card_sigmaSet g hg, ← Fintype.card_subtype] at h1
          exact h1
        have hbig : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
          by_cases hG2_eq : Fintype.card G2 = Fintype.card G
          · have hall_G : ∀ x : G, 2 • x = 0 := by
              intro x
              have hcard_filt : (Finset.univ.filter (fun y : G => y ∈ G2)).card = Fintype.card G := by
                rw [← Fintype.card_subtype]; exact hG2_eq
              have hfilt_univ : Finset.univ.filter (fun y : G => y ∈ G2) = Finset.univ :=
                Finset.eq_univ_of_card _ hcard_filt
              have hx_mem : x ∈ Finset.univ.filter (fun y : G => y ∈ G2) := by
                rw [hfilt_univ]; exact Finset.mem_univ x
              exact (Finset.mem_filter.mp hx_mem).2
            obtain ⟨t, ht1, htn, V, h, hV_card, _, hh_no2⟩ :=
              iterated_two_torsion_reduction (m + 1) (by omega) g hg
            have ht_eq1 : t = 1 := by
              by_contra hne
              have ht2 : 2 ≤ t := by omega
              have h2q : 2 • (h ⟨0, by omega⟩ - h ⟨1, by omega⟩) = 0 := by
                obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective V (h ⟨0, by omega⟩ - h ⟨1, by omega⟩)
                rw [← hx, ← map_nsmul, hall_G x, map_zero]
              exact hh_no2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) h2q
            subst ht_eq1
            have hLagV : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
              simpa [AddSubgroup.index_eq_card] using V.index_mul_card
            rw [hV_card, Nat.add_sub_cancel, Nat.card_eq_fintype_card (α := G)] at hLagV
            have hidx_ge2 : 2 ≤ Nat.card (G ⧸ V) := by
              have hpos : 0 < Nat.card (G ⧸ V) := Nat.card_pos
              by_contra hlt
              have h1 : Nat.card (G ⧸ V) = 1 := by omega
              rw [h1, one_mul] at hLagV
              exact hEq hLagV.symm
            have h2m1 : 2 * 2 ^ m ≤ Fintype.card G := by
              rw [← hLagV]; exact Nat.mul_le_mul_right _ hidx_ge2
            have hpow_eq : 2 * 2 ^ m = 4 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              ring
            omega
          · have hLag : Nat.card (G ⧸ G2) * Nat.card G2 = Nat.card G := by
              simpa [AddSubgroup.index_eq_card] using G2.index_mul_card
            rw [Nat.card_eq_fintype_card (α := G2), Nat.card_eq_fintype_card (α := G)] at hLag
            have hidx_ge2 : 2 ≤ Nat.card (G ⧸ G2) := by
              have hpos : 0 < Nat.card (G ⧸ G2) := Nat.card_pos
              by_contra hlt
              have h1 : Nat.card (G ⧸ G2) = 1 := by omega
              rw [h1, one_mul] at hLag
              exact hG2_eq hLag
            have h2m1 : 2 * 2 ^ m ≤ Fintype.card G := by
              calc 2 * 2 ^ m ≤ Nat.card (G ⧸ G2) * Fintype.card G2 := Nat.mul_le_mul hidx_ge2 hG2_ge
                _ = Fintype.card G := hLag
            have hpow_eq : 2 * 2 ^ m = 4 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              ring
            omega
        have hG_R : 3 * (2 : ℝ) ^ (m - 1) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hbig
        have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          rw [← pow_succ', show (m - 1) + 1 = m by omega]
        have hD_ge2 : (2 : ℝ) ≤ 20 * Real.sqrt (m : ℝ) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
          linarith
        have hdiv_half : (2 : ℝ) ^ m / (20 * Real.sqrt (m : ℝ)) ≤ (2 : ℝ) ^ m / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge2
        linarith
      · push Not at hall2
        obtain ⟨i, h2a⟩ := hall2
        exact single_dir_bollobas_sqrt_gap hm11 g hg i h2a

/-- **Corollary 1 (Cyclic Group Bollobás–Chebyshev `Ω(2^(n-1) / √(n-1))` Lower Bound)**:
For every `n ≥ 3`, `N > 0`, and valid `n`-subset `A ⊆ ZMod N`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (20 * √(n - 1)) ≤ N`. -/
theorem cyclic_min_modulus_bollobas_sqrt_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (20 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤ (N : ℝ) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_bollobas_sqrt_gap n hn g hg with ⟨hcard_eq, hexp2⟩ | hgap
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

/-- **Corollary 2 (Odd-Order Finite Abelian Group Bollobás–Chebyshev `Ω(2^(n-1) / √(n-1))` Lower Bound)**:
For every odd-order finite abelian group `G`, `n ≥ 3`, and valid `n`-tuple `g : Fin n → G`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (20 * √(n - 1)) ≤ |G|`. -/
theorem odd_order_abelian_bollobas_sqrt_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 3 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (20 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤
      (Fintype.card G : ℝ) := by
  rcases non_elem2_abelian_bollobas_sqrt_gap n hn g hg with ⟨hcard_eq, _⟩ | hgap
  · exfalso
    rw [hcard_eq] at hodd
    obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
    rw [hk, pow_succ'] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul _)
  · exact hgap

/-! ### Hoeffding–Clamped-Potential Constant Sharpening: `2^(n-1) / (16 * √(n-1))` -/

/-- **Single-Direction Bollobás + Hoeffding `2^m / (16 * √m)` Gap** (for `m ≥ 10`):
Replaces Chebyshev tail control with Hoeffding's exponential MGF bound (`half_cube_mgf_le`),
sharpening the universal constant from `1/20` to `1/16` with zero `log n` factor. -/
theorem single_dir_bollobas_hoeffding_gap (hm : 10 ≤ m)
    (g : Fin (m + 1) → G) (hg : ValidTuple g) (i : Fin m) (h2a : 2 • diff g i ≠ 0) :
    (2 : ℝ) ^ m + (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ (Fintype.card G : ℝ) := by
  classical
  let W : ℕ := Nat.sqrt (2 * (m - 1)) + 1
  have hW1 : 1 ≤ W := by omega
  let c : ℕ := (m - 1) / 2
  let TailLo : Finset (Finset (Fin m)) :=
    (HalfSubsets i).filter (fun S => (S.card : ℤ) ≤ (c : ℤ) - (W : ℤ))
  let TailHi : Finset (Finset (Fin m)) :=
    (HalfSubsets i).filter (fun S => (c : ℤ) + (W : ℤ) + 1 ≤ (S.card : ℤ))
  let Tail : Finset (Finset (Fin m)) :=
    (HalfSubsets i).filter (fun S => (S.card : ℤ) ≤ (c : ℤ) - (W : ℤ) ∨
      (c : ℤ) + (W : ℤ) + 1 ≤ (S.card : ℤ))
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hW_sq_nat : 2 * (m - 1) < W ^ 2 := by
    dsimp [W]; simpa [sq] using Nat.lt_succ_sqrt (2 * (m - 1))
  have hW_sq : 2 * ((m - 1 : ℕ) : ℝ) < (W : ℝ) ^ 2 := by exact_mod_cast hW_sq_nat
  set t : ℝ := 4 * (W : ℝ) / ((m - 1 : ℕ) : ℝ)
  have ht_pos : 0 < t := by positivity
  have hexp_diff : 4 < t * (W : ℝ) - ((m - 1 : ℕ) : ℝ) * t ^ 2 / 8 := by
    have halg : t * (W : ℝ) - ((m - 1 : ℕ) : ℝ) * t ^ 2 / 8 =
        2 * (W : ℝ) ^ 2 / ((m - 1 : ℕ) : ℝ) := by
      dsimp [t]; field_simp [ne_of_gt hm1_pos]; ring
    rw [halg, lt_div_iff₀ hm1_pos]
    linarith
  have hTailHi_le : Real.exp 4 * (TailHi.card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    have hmarkov : (TailHi.card : ℝ) * Real.exp (t * (W : ℝ)) ≤
        (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
      calc (TailHi.card : ℝ) * Real.exp (t * (W : ℝ))
          = ∑ _S ∈ TailHi, Real.exp (t * (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ TailHi, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
            have hcond := (Finset.mem_filter.mp hS).2
            have hc2 : m - 1 ≤ 2 * c + 1 := by dsimp [c]; omega
            have hdiff : (W : ℝ) ≤ (S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2 := by
              have h1 : (c : ℝ) + (W : ℝ) + 1 ≤ (S.card : ℝ) := by exact_mod_cast hcond
              have h2 : ((m - 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) + 1 := by exact_mod_cast hc2
              linarith
            exact mul_le_mul_of_nonneg_left hdiff (le_of_lt ht_pos)
        _ ≤ ∑ S ∈ HalfSubsets i, Real.exp (t * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => le_of_lt (Real.exp_pos _))
        _ ≤ (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) :=
            half_cube_mgf_le i t
    have h4le : Real.exp 4 * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) ≤ Real.exp (t * (W : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul : (TailHi.card : ℝ) * (Real.exp 4 * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8)) ≤
        (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) :=
      le_trans (mul_le_mul_of_nonneg_left h4le (Nat.cast_nonneg _)) hmarkov
    have hpos_e : 0 < Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := Real.exp_pos _
    nlinarith
  have hTailLo_le : Real.exp 4 * (TailLo.card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    have hmarkov : (TailLo.card : ℝ) * Real.exp (t * (W : ℝ)) ≤
        (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
      calc (TailLo.card : ℝ) * Real.exp (t * (W : ℝ))
          = ∑ _S ∈ TailLo, Real.exp (t * (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ S ∈ TailLo, Real.exp ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) := by
            refine Finset.sum_le_sum fun S hS => Real.exp_le_exp.mpr ?_
            have hcond := (Finset.mem_filter.mp hS).2
            have hc2 : 2 * c ≤ m - 1 := by dsimp [c]; omega
            have hdiff : (W : ℝ) ≤ -((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2) := by
              have h1 : (S.card : ℝ) ≤ (c : ℝ) - (W : ℝ) := by exact_mod_cast hcond
              have h2 : 2 * (c : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hc2
              linarith
            have := mul_le_mul_of_nonneg_left hdiff (le_of_lt ht_pos)
            linarith
        _ ≤ ∑ S ∈ HalfSubsets i, Real.exp ((-t) * ((S.card : ℝ) - ((m - 1 : ℕ) : ℝ) / 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => le_of_lt (Real.exp_pos _))
        _ ≤ (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := by
            simpa [neg_sq] using half_cube_mgf_le i (-t)
    have h4le : Real.exp 4 * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) ≤ Real.exp (t * (W : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hmul : (TailLo.card : ℝ) * (Real.exp 4 * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8)) ≤
        (2 : ℝ) ^ (m - 1) * Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) :=
      le_trans (mul_le_mul_of_nonneg_left h4le (Nat.cast_nonneg _)) hmarkov
    have hpos_e : 0 < Real.exp (((m - 1 : ℕ) : ℝ) * t ^ 2 / 8) := Real.exp_pos _
    nlinarith
  have hTail_union : Tail.card ≤ TailLo.card + TailHi.card := by
    have hsub : Tail ⊆ TailLo ∪ TailHi := by
      intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_union]
      rcases hS.2 with h1 | h2
      · left; exact Finset.mem_filter.mpr ⟨hS.1, h1⟩
      · right; exact Finset.mem_filter.mpr ⟨hS.1, h2⟩
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hexp4_ge54 : (54 : ℝ) ≤ Real.exp 4 := by
    have he : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hpow : (2.718 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) (le_of_lt he) 4
    have he4 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [he4] at hpow
    linarith [show (54 : ℝ) ≤ (2.718 : ℝ) ^ 4 by norm_num]
  have hTail_nat : 27 * Tail.card ≤ 2 * 2 ^ (m - 2) := by
    have hTailR : (54 : ℝ) * (Tail.card : ℝ) ≤ 4 * (2 : ℝ) ^ (m - 2) := by
      have h1 : Real.exp 4 * (Tail.card : ℝ) ≤ 2 * (2 : ℝ) ^ (m - 1) := by
        have hu : (Tail.card : ℝ) ≤ (TailLo.card : ℝ) + (TailHi.card : ℝ) := by exact_mod_cast hTail_union
        have hpos : 0 < Real.exp 4 := Real.exp_pos 4
        nlinarith
      have h2 : 2 * (2 : ℝ) ^ (m - 1) = 4 * (2 : ℝ) ^ (m - 2) := by
        have hnat : 2 * 2 ^ (m - 1) = 4 * 2 ^ (m - 2) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ']
          ring
        exact_mod_cast hnat
      have h3 : (54 : ℝ) * (Tail.card : ℝ) ≤ Real.exp 4 * (Tail.card : ℝ) :=
        mul_le_mul_of_nonneg_right hexp4_ge54 (Nat.cast_nonneg _)
      linarith
    have h54 : 54 * Tail.card ≤ 4 * 2 ^ (m - 2) := by exact_mod_cast hTailR
    omega
  have hlb := layer_exit_sum_ge_quarter_pow (by omega) g hg i h2a
  have hub := clamped_potential_exit_and_tail g hg i W hW1
  have hex := card_exitSubsets_le_excess g hg i
  have hmain_nat : 25 * 2 ^ m ≤ 108 * (2 * W + 1) * (Fintype.card G - 2 ^ m) := by
    have h1 : 25 * 2 ^ (m - 2) ≤ 27 * (2 * W + 1) * (ExitSubsets g i).card := by
      have hcomb : 2 ^ (m - 2) ≤ (2 * W + 1) * (ExitSubsets g i).card + Tail.card := le_trans hlb hub
      have hassoc : 27 * ((2 * W + 1) * (ExitSubsets g i).card) =
          27 * (2 * W + 1) * (ExitSubsets g i).card := by ring
      linarith
    have h2 : 25 * 2 ^ (m - 2) ≤ 27 * (2 * W + 1) * (Fintype.card G - 2 ^ m) :=
      le_trans h1 (Nat.mul_le_mul_left _ hex)
    have h4pow : 2 ^ m = 4 * 2 ^ (m - 2) := by
      conv_lhs => rw [show m = (m - 2) + 2 by omega, pow_add]
      ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hcoeff : 108 * (2 * (W : ℝ) + 1) ≤ 400 * Real.sqrt (m : ℝ) := by
    by_cases hm12 : m < 12
    · have hW5 : W = 5 := by
        dsimp [W]; interval_cases m <;> norm_num
      rw [hW5]
      have hrt10 : (3.16 : ℝ) < Real.sqrt (m : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]
        have hm10R : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      norm_num
      linarith
    · push Not at hm12
      have hW_le_sqrt : (W : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) + 1 := by
        have hsq : (Nat.sqrt (2 * (m - 1)) : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by
          have hnat : Nat.sqrt (2 * (m - 1)) ^ 2 ≤ 2 * m := by
            calc Nat.sqrt (2 * (m - 1)) ^ 2
                = Nat.sqrt (2 * (m - 1)) * Nat.sqrt (2 * (m - 1)) := by ring
              _ ≤ 2 * (m - 1) := Nat.sqrt_le (2 * (m - 1))
              _ ≤ 2 * m := by omega
          exact_mod_cast hnat
        have h1 : (Nat.sqrt (2 * (m - 1)) : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) :=
          (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
        dsimp [W]; push_cast; linarith
      have hrt2 : Real.sqrt 2 < (1.415 : ℝ) := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hrt12 : (3.46 : ℝ) < Real.sqrt (m : ℝ) := by
        rw [Real.lt_sqrt (by norm_num)]
        have hm12R : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
        linarith
      have hmul_rt : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
        Real.sqrt_mul (by norm_num) (m : ℝ)
      nlinarith
  have hge_pow : 2 ^ m ≤ Fintype.card G := card_ge_two_pow g hg
  have hmain_R : 25 * (2 : ℝ) ^ m ≤ 108 * (2 * (W : ℝ) + 1) * ((Fintype.card G : ℝ) - (2 : ℝ) ^ m) := by
    have h1 : (25 * (2 ^ m : ℕ) : ℝ) ≤
        ((108 * (2 * W + 1) * (Fintype.card G - 2 ^ m) : ℕ) : ℝ) := by
      exact_mod_cast hmain_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hge_pow] at h1
    simpa [Nat.cast_pow, Nat.cast_ofNat] using h1
  have hdiff_nn : 0 ≤ (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
    have : (2 : ℝ) ^ m ≤ (Fintype.card G : ℝ) := by exact_mod_cast hge_pow
    linarith
  have h400 : 25 * (2 : ℝ) ^ m ≤ 400 * Real.sqrt (m : ℝ) * ((Fintype.card G : ℝ) - (2 : ℝ) ^ m) :=
    le_trans hmain_R (mul_le_mul_of_nonneg_right hcoeff hdiff_nn)
  have hdiv : (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ (Fintype.card G : ℝ) - (2 : ℝ) ^ m := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

/-- **HEADLINE THEOREM (Sharpened Bollobás–Hoeffding `2^(n-1) / (16 * √(n-1))` Lower Bound)**:
For **every** finite abelian group `G`, every `n ≥ 3`, and every valid `n`-tuple `g : Fin n → G`:
**either** `|G| = 2 ^ (n - 1)` and `∀ x : G, 2 • x = 0` (`G ≅ (ℤ/2ℤ)^(n - 1)`),
**or** `(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (16 * √(n - 1)) ≤ |G|`. -/
theorem non_elem2_abelian_bollobas_hoeffding_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (n : ℕ) (hn : 3 ≤ n) (g : Fin n → G) (hg : ValidTuple g) :
    (Fintype.card G = 2 ^ (n - 1) ∧ ∀ x : G, 2 • x = 0) ∨
      (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (16 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤
        (Fintype.card G : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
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
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    by_cases hm10 : m < 10
    · rcases non_elem2_abelian_gap (m + 1) (by omega) g hg with ⟨hEq', _⟩ | hmin
      · simp only [Nat.add_sub_cancel] at hEq'
        exact absurd hEq' hEq
      · simp only [Nat.add_sub_cancel, show m + 1 - 2 = m - 1 by omega] at hmin
        have h1 : (2 : ℝ) ^ m + (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ 3 * (2 : ℝ) ^ (m - 1) := by
          have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
            rw [← pow_succ', show (m - 1) + 1 = m by omega]
          have hD_ge2 : (2 : ℝ) ≤ 16 * Real.sqrt (m : ℝ) := by
            have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
            have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
              rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
            linarith
          have hdiv_half : (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ (2 : ℝ) ^ m / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge2
          linarith
        have h2 : (2 : ℝ) ^ m + (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ (2 : ℝ) ^ m + 2 * (m : ℝ) := by
          have hsq_nat : (2 ^ m) ^ 2 ≤ 1024 * m ^ 3 := by
            interval_cases m <;> norm_num
          have hsq_R : ((2 : ℝ) ^ m) ^ 2 ≤ (32 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 := by
            have h1024 : (32 * (m : ℝ) * Real.sqrt (m : ℝ)) ^ 2 = 1024 * (m : ℝ) ^ 3 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos)]; ring
            rw [h1024]
            exact_mod_cast hsq_nat
          have hle_prod : (2 : ℝ) ^ m ≤ 32 * (m : ℝ) * Real.sqrt (m : ℝ) :=
            le_of_sq_le_sq hsq_R (by positivity)
          have hdiv_2m : (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ 2 * (m : ℝ) := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          linarith
        have hmin_R : min (3 * (2 : ℝ) ^ (m - 1)) ((2 : ℝ) ^ m + 2 * (m : ℝ)) ≤ (Fintype.card G : ℝ) := by
          have hcast : ((min (3 * 2 ^ (m - 1)) (2 ^ m + 2 * m) : ℕ) : ℝ) ≤ (Fintype.card G : ℝ) := by
            exact_mod_cast hmin
          simpa [Nat.cast_min, Nat.cast_pow, Nat.cast_ofNat] using hcast
        exact le_trans (le_min h1 h2) hmin_R
    · push Not at hm10
      by_cases hall2 : ∀ i : Fin m, 2 • diff g i = 0
      · let G2 : AddSubgroup G :=
          { carrier := {x : G | 2 • x = 0}
            zero_mem' := by simp
            add_mem' := fun {x y} hx hy => by
              change 2 • (x + y) = 0; rw [smul_add]; exact by rw [hx, hy, add_zero]
            neg_mem' := fun {x} hx => by
              change 2 • (-x) = 0; rw [smul_neg]; exact by rw [hx, neg_zero] }
        have hSigma_sub : (SigmaSet g : Set G) ⊆ (G2 : Set G) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨S, _, rfl⟩
          change 2 • ssum g S = 0
          unfold ssum
          rw [Finset.smul_sum]
          exact Finset.sum_eq_zero fun j _ => hall2 j
        have hG2_ge : 2 ^ m ≤ Fintype.card G2 := by
          have h1 : (SigmaSet g).card ≤ (Finset.univ.filter (fun x : G => x ∈ G2)).card := by
            refine Finset.card_le_card fun x hx => ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSigma_sub hx⟩
          rw [card_sigmaSet g hg, ← Fintype.card_subtype] at h1
          exact h1
        have hbig : 3 * 2 ^ (m - 1) ≤ Fintype.card G := by
          by_cases hG2_eq : Fintype.card G2 = Fintype.card G
          · have hall_G : ∀ x : G, 2 • x = 0 := by
              intro x
              have hcard_filt : (Finset.univ.filter (fun y : G => y ∈ G2)).card = Fintype.card G := by
                rw [← Fintype.card_subtype]; exact hG2_eq
              have hfilt_univ : Finset.univ.filter (fun y : G => y ∈ G2) = Finset.univ :=
                Finset.eq_univ_of_card _ hcard_filt
              have hx_mem : x ∈ Finset.univ.filter (fun y : G => y ∈ G2) := by
                rw [hfilt_univ]; exact Finset.mem_univ x
              exact (Finset.mem_filter.mp hx_mem).2
            obtain ⟨t, ht1, htn, V, h, hV_card, _, hh_no2⟩ :=
              iterated_two_torsion_reduction (m + 1) (by omega) g hg
            have ht_eq1 : t = 1 := by
              by_contra hne
              have ht2 : 2 ≤ t := by omega
              have h2q : 2 • (h ⟨0, by omega⟩ - h ⟨1, by omega⟩) = 0 := by
                obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective V (h ⟨0, by omega⟩ - h ⟨1, by omega⟩)
                rw [← hx, ← map_nsmul, hall_G x, map_zero]
              exact hh_no2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) h2q
            subst ht_eq1
            have hLagV : Nat.card (G ⧸ V) * Nat.card V = Nat.card G := by
              simpa [AddSubgroup.index_eq_card] using V.index_mul_card
            rw [hV_card, Nat.add_sub_cancel, Nat.card_eq_fintype_card (α := G)] at hLagV
            have hidx_ge2 : 2 ≤ Nat.card (G ⧸ V) := by
              have hpos : 0 < Nat.card (G ⧸ V) := Nat.card_pos
              by_contra hlt
              have h1 : Nat.card (G ⧸ V) = 1 := by omega
              rw [h1, one_mul] at hLagV
              exact hEq hLagV.symm
            have h2m1 : 2 * 2 ^ m ≤ Fintype.card G := by
              rw [← hLagV]; exact Nat.mul_le_mul_right _ hidx_ge2
            have hpow_eq : 2 * 2 ^ m = 4 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              ring
            omega
          · have hLag : Nat.card (G ⧸ G2) * Nat.card G2 = Nat.card G := by
              simpa [AddSubgroup.index_eq_card] using G2.index_mul_card
            rw [Nat.card_eq_fintype_card (α := G2), Nat.card_eq_fintype_card (α := G)] at hLag
            have hidx_ge2 : 2 ≤ Nat.card (G ⧸ G2) := by
              have hpos : 0 < Nat.card (G ⧸ G2) := Nat.card_pos
              by_contra hlt
              have h1 : Nat.card (G ⧸ G2) = 1 := by omega
              rw [h1, one_mul] at hLag
              exact hG2_eq hLag
            have h2m1 : 2 * 2 ^ m ≤ Fintype.card G := by
              calc 2 * 2 ^ m ≤ Nat.card (G ⧸ G2) * Fintype.card G2 := Nat.mul_le_mul hidx_ge2 hG2_ge
                _ = Fintype.card G := hLag
            have hpow_eq : 2 * 2 ^ m = 4 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
              ring
            omega
        have hG_R : 3 * (2 : ℝ) ^ (m - 1) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hbig
        have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
          rw [← pow_succ', show (m - 1) + 1 = m by omega]
        have hD_ge2 : (2 : ℝ) ≤ 16 * Real.sqrt (m : ℝ) := by
          have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
          have hrt1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm1
          linarith
        have hdiv_half : (2 : ℝ) ^ m / (16 * Real.sqrt (m : ℝ)) ≤ (2 : ℝ) ^ m / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hD_ge2
        linarith
      · push Not at hall2
        obtain ⟨i, h2a⟩ := hall2
        exact single_dir_bollobas_hoeffding_gap hm10 g hg i h2a

/-- **Corollary 1 (Cyclic Group Bollobás–Hoeffding `2^(n-1) / (16 * √(n-1))` Lower Bound)**:
For every `n ≥ 3`, `N > 0`, and valid `n`-subset `A ⊆ ZMod N`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (16 * √(n - 1)) ≤ N`. -/
theorem cyclic_min_modulus_bollobas_hoeffding_gap (n N : ℕ) (hn : 3 ≤ n) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = n) (hval : IsValidMod A) :
    (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (16 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤ (N : ℝ) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
  rcases non_elem2_abelian_bollobas_hoeffding_gap n hn g hg with ⟨hcard_eq, hexp2⟩ | hgap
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

/-- **Corollary 2 (Odd-Order Finite Abelian Group Bollobás–Hoeffding `2^(n-1) / (16 * √(n-1))` Lower Bound)**:
For every odd-order finite abelian group `G`, `n ≥ 3`, and valid `n`-tuple `g : Fin n → G`,
`(2 : ℝ)^(n - 1) + (2 : ℝ)^(n - 1) / (16 * √(n - 1)) ≤ |G|`. -/
theorem odd_order_abelian_bollobas_hoeffding_gap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (n : ℕ) (hn : 3 ≤ n)
    (g : Fin n → G) (hg : ValidTuple g) :
    (2 : ℝ) ^ (n - 1) + (2 : ℝ) ^ (n - 1) / (16 * Real.sqrt (((n - 1 : ℕ) : ℝ))) ≤
      (Fintype.card G : ℝ) := by
  rcases non_elem2_abelian_bollobas_hoeffding_gap n hn g hg with ⟨hcard_eq, _⟩ | hgap
  · exfalso
    rw [hcard_eq] at hodd
    obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 1 := ⟨n - 2, by omega⟩
    rw [hk, pow_succ'] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_two_mul _)
  · exact hgap

end SingleDirectionRigidity

end MinModulusGap
