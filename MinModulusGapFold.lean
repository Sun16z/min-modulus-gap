import MinModulusGapC7

/-!
# Cyclic folding: a half-turn pair halves the modulus

If a valid `(n + 1)`-subset `A ⊆ ZMod N` contains two elements `a ≠ b` with `2 • (a - b) = 0`
(for cyclic `N` this means `a - b = N / 2`), then `ZMod (N / 2)` carries a valid `n`-subset.
Consequently `N ≥ 2 · N_min(n)` for such sets (`cyclic_fold_ge`).

The group-theoretic core is `single_step_two_torsion_quotient` (quotient by the order-2 subgroup
`{0, a - b}`); here we identify the quotient of `ZMod N` with `ZMod (N / 2)`.

Since `N_min(7) = 124`, every valid 8-subset of `ZMod N` with a half-turn pair has
`N ≥ 248 = N_min(8)` (`eight_half_turn_ge`): the conjectured value for `n = 8` holds on this case.
-/

open Finset

namespace MinModulusGap.Fold

/-- A valid finset gives a valid enumeration that hits every element. -/
lemma isValidMod_to_validTuple_onto {N n : ℕ} {A : Finset (ZMod N)}
    (hcard : #A = n) (hval : IsValidMod A) :
    ∃ g : Fin n → ZMod N, ValidTuple g ∧ ∀ x ∈ A, ∃ i, g i = x := by
  classical
  let e : Fin n ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i => (e i).val, ?_, fun x hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  intro k hk hsum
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

/-- A valid tuple in `ZMod N` gives a valid finset of the same size. -/
lemma validTuple_to_isValidMod {N n : ℕ} {g : Fin n → ZMod N} (hg : ValidTuple g) :
    #(Finset.univ.image g) = n ∧ IsValidMod (Finset.univ.image g) := by
  classical
  have hinj : Function.Injective g := validTuple_injective g hg
  have hcard : #(Finset.univ.image g) = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨hcard, ?_⟩
  intro m hm_sum hm_val a ha
  let k : Fin n → ℕ := fun i => m (g i)
  have hk_sum : ∑ i : Fin n, k i = n := by
    calc ∑ i : Fin n, k i = ∑ x ∈ Finset.univ.image g, m x :=
          (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
      _ = #(Finset.univ.image g) := hm_sum
      _ = n := hcard
  have hk_val : ∑ i : Fin n, k i • g i = ∑ i : Fin n, g i := by
    have h1 : ∑ i : Fin n, k i • g i = ∑ x ∈ Finset.univ.image g, (m x : ZMod N) * x := by
      rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
      refine Finset.sum_congr rfl fun i _ => by simp [k, nsmul_eq_mul]
    have h2 : ∑ i : Fin n, g i = ∑ x ∈ Finset.univ.image g, x :=
      (Finset.sum_image (f := id) (fun _ _ _ _ h => hinj h)).symm
    rw [h1, h2, hm_val]
  have hall := hg k hk_sum hk_val
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact hall i

/-- **Cyclic folding.** A valid `(n + 1)`-subset of `ZMod N` with a half-turn pair
(`a ≠ b`, `2 • (a - b) = 0`) forces `N = 2 · (N / 2)` and a valid `n`-subset of `ZMod (N / 2)`. -/
theorem cyclic_fold {N n : ℕ} [NeZero N] {A : Finset (ZMod N)} (hA : #A = n + 1)
    (hval : IsValidMod A) {a b : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h2 : 2 • (a - b) = 0) :
    N = 2 * (N / 2) ∧ 0 < N / 2 ∧ ∃ B : Finset (ZMod (N / 2)), #B = n ∧ IsValidMod B := by
  classical
  obtain ⟨g, hg, honto⟩ := isValidMod_to_validTuple_onto hA hval
  obtain ⟨i, rfl⟩ := honto a ha
  obtain ⟨j, rfl⟩ := honto b hb
  have hij : i ≠ j := fun h => hab (by rw [h])
  obtain ⟨H, g', hH, hg'⟩ := single_step_two_torsion_quotient g hg hij h2
  -- the quotient of a cyclic group is cyclic, of order `N / 2`
  have hcyc : IsAddCyclic (ZMod N ⧸ H) :=
    isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H)
  have hcardQ : Nat.card (ZMod N ⧸ H) * 2 = N := by
    have := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H
    rw [Nat.card_zmod, hH] at this
    exact this.symm
  have hN2 : N = 2 * (N / 2) := by omega
  have hQ : Nat.card (ZMod N ⧸ H) = N / 2 := by omega
  have hpos : 0 < N / 2 := by
    have : 0 < Nat.card (ZMod N ⧸ H) := Nat.card_pos
    omega
  let e : ZMod N ⧸ H ≃+ ZMod (N / 2) :=
    (zmodAddCyclicAddEquiv hcyc).symm.trans (ZMod.ringEquivCongr hQ).toAddEquiv
  have hh : ValidTuple (fun k => e (g' k)) := validTuple_comp_addEquiv e hg'
  have : NeZero (N / 2) := ⟨Nat.pos_iff_ne_zero.mp hpos⟩
  obtain ⟨hc, hv⟩ := validTuple_to_isValidMod hh
  exact ⟨hN2, hpos, _, hc, hv⟩

/-- **Folding bound.** If every valid `n`-subset of every `ZMod K` (`K > 0`) has `M ≤ K`, then
every valid `(n + 1)`-subset of `ZMod N` with a half-turn pair has `2 · M ≤ N`. -/
theorem cyclic_fold_ge {N n M : ℕ} (hN : 0 < N)
    (hmin : ∀ K, 0 < K → ∀ B : Finset (ZMod K), #B = n → IsValidMod B → M ≤ K)
    {A : Finset (ZMod N)} (hA : #A = n + 1) (hval : IsValidMod A) {a b : ZMod N}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (h2 : 2 • (a - b) = 0) : 2 * M ≤ N := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨hN2, hpos, B, hB, hBv⟩ := cyclic_fold hA hval ha hb hab h2
  have := hmin (N / 2) hpos B hB hBv
  omega

/-- **`n = 8`, half-turn case.** A valid 8-subset of `ZMod N` containing two elements that differ
by `N / 2` forces `N ≥ 248 = 2^8 - 2^3`, the conjectured `N_min(8)`. -/
theorem eight_half_turn_ge {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hA : #A = 8)
    (hval : IsValidMod A) {a b : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h2 : 2 • (a - b) = 0) : 248 ≤ N :=
  cyclic_fold_ge (M := 124) hN (fun K hK B hB hBv => cyclic_min_modulus_seven K hK B hB hBv)
    hA hval ha hb hab h2

/-- **`n = 4`, half-turn case**: `N ≥ 12 = N_min(4)`. -/
theorem four_half_turn_ge {N : ℕ} (hN : 0 < N) {A : Finset (ZMod N)} (hA : #A = 4)
    (hval : IsValidMod A) {a b : ZMod N} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (h2 : 2 • (a - b) = 0) : 12 ≤ N :=
  cyclic_fold_ge (M := 6) hN (fun K hK B hB hBv => cyclic_min_modulus_three K hK B hB hBv)
    hA hval ha hb hab h2

end MinModulusGap.Fold
