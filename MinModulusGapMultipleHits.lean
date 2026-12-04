import MinModulusGapTypeAStructure

open Finset
namespace MinModulusGap.MultipleHits
variable {m : ℕ} {G : Type*} [AddCommGroup G]

/-- Every multiplier at least two obeys the validity cardinality restriction. -/
theorem multiple_hit_card_bound (g : Fin (m + 1) → G) (hg : ValidTuple g)
    (q : ℕ) (hq : 2 ≤ q) (S T : Finset (Fin m)) (hSne : S.Nonempty)
    (heq : q • ssum g S = ssum g T) :
    T.card + 2 ≤ q * S.card := by
  classical
  let d : Fin m → ℤ := fun x => (if x ∈ S then (q : ℤ) else 0) - (if x ∈ T then 1 else 0)
  have hd_ge : ∀ x, -1 ≤ d x := fun x => by dsimp [d]; split_ifs <;> omega
  have hd_val : ∑ x : Fin m, d x • diff g x = 0 := by
    have hcalc : ∑ x : Fin m, d x • diff g x = (q : ℤ) • ssum g S - ssum g T := by
      simp only [d, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, one_zsmul,
        Finset.sum_ite_mem, Finset.univ_inter]
      rw [← Finset.smul_sum]; rfl
    rw [hcalc, show (q : ℤ) • ssum g S = q • ssum g S from natCast_zsmul _ q, heq, sub_self]
  by_contra hlt
  have hd_sum : ∑ x : Fin m, d x ≤ 1 := by
    have hcalc : ∑ x : Fin m, d x = (q : ℤ) * (S.card : ℤ) - (T.card : ℤ) := by
      simp only [d, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    have hc : ((q * S.card : ℕ) : ℤ) = (q : ℤ) * (S.card : ℤ) := Nat.cast_mul _ _
    omega
  obtain ⟨s₀, hs₀⟩ := hSne
  have hd0 := no_valid_relation g hg d hd_ge hd_sum hd_val s₀
  dsimp [d] at hd0
  simp only [hs₀, ↓reduceIte] at hd0
  split_ifs at hd0 <;> omega


/-- These finite restrictions include dissociation and every listed multiplier. -/
def Restricted {M : ℕ} (g : Fin 6 → ZMod M) (limit : ℕ) : Prop :=
  Function.Injective (ssum g) ∧
  (∀ r s : Fin 6, r ≠ s → 2 • (g r - g s) ≠ 0) ∧
  ∀ q : Fin limit, 2 ≤ q.val → ∀ S T : Finset (Fin 5), S.Nonempty →
    q.val • ssum g S = ssum g T → T.card + 2 ≤ q.val * S.card

def example62 : Fin 6 → ZMod 62 := ![0, 1, 10, 12, 44, 48]
def example60 : Fin 6 → ZMod 60 := ![0, 1, 8, 12, 44, 46]

instance {M : ℕ} (g : Fin 6 → ZMod M) (limit : ℕ) : Decidable (Restricted g limit) :=
  inferInstanceAs (Decidable (Function.Injective (ssum g) ∧
    (∀ r s : Fin 6, r ≠ s → 2 • (g r - g s) ≠ 0) ∧
    ∀ q : Fin limit, 2 ≤ q.val → ∀ S T : Finset (Fin 5), S.Nonempty →
      q.val • ssum g S = ssum g T → T.card + 2 ≤ q.val * S.card))

theorem example62_passes_doubling : Restricted example62 3 := by decide +kernel

theorem example62_rejected_by_tripling : ¬ ValidTuple example62 := by
  intro hv
  have h := multiple_hit_card_bound example62 hv 3 (by omega) {1} {3, 4}
    (by simp) (by decide +kernel)
  norm_num at h

theorem example60_passes_doubling_and_tripling : Restricted example60 4 := by decide +kernel

theorem example60_rejected_by_quadrupling : ¬ ValidTuple example60 := by
  intro hv
  have h := multiple_hit_card_bound example60 hv 4 (by omega) {0} {1, 2, 3}
    (by simp) (by decide +kernel)
  norm_num at h

end MinModulusGap.MultipleHits
