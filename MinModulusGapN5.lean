import MinModulusGap

/-!
# Conjecture 1 at `n = 5`: no valid 5-subset of `ZMod N` for `0 < N < 28`

`non_elem2_abelian_gap` already gives `24 ≤ N`. The four remaining moduli `N = 24, 25, 26, 27`
are closed by a Boolean checker `check N`, evaluated by the kernel (`decide +kernel`, no
`native_decide`), together with a soundness theorem `not_isValidMod_five`.

The checker enumerates every sorted `0 < b₁ < b₂ < b₃ < b₄ < N` (the differences `aᵢ - a₀` of a
sorted 5-set) and finds multiplicities `k₁, …, k₄` with `∑ kᵢ ≤ 5`, not all equal to `1`, and
`∑ kᵢ bᵢ ≡ ∑ bᵢ (mod N)`. With `k₀ = 5 - ∑ kᵢ` this is a size-5 multiset other than the
all-ones one with the same sum, so the set is not valid.
-/

open Finset

namespace MinModulusGap.N5

/-- `exLT n p`: some `i < n` satisfies `p i`. Structural recursion, cheap for the kernel. -/
def exLT : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, p => p n || exLT n p

/-- `allLT n p`: every `i < n` satisfies `p i`. -/
def allLT : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => p n && allLT n p

theorem exLT_eq_true {n : ℕ} {p : ℕ → Bool} : exLT n p = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [exLT]
  | succ n ih =>
    simp only [exLT, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact Or.inr ⟨i, hi, h⟩
      · exact Or.inl h

theorem allLT_eq_true {n : ℕ} {p : ℕ → Bool} : allLT n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allLT]
  | succ n ih =>
    simp only [allLT, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact h' i hi
      · exact h
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

/-- Some multiplicity pattern `k` (sum `≤ 5`, not all ones) has `∑ kᵢ bᵢ ≡ ∑ bᵢ (mod N)`. -/
def good (N b1 b2 b3 b4 : ℕ) : Bool :=
  exLT 6 fun k1 => exLT (6 - k1) fun k2 => exLT (6 - k1 - k2) fun k3 =>
    exLT (6 - k1 - k2 - k3) fun k4 =>
      !(k1 == 1 && k2 == 1 && k3 == 1 && k4 == 1) &&
        (k1 * b1 + k2 * b2 + k3 * b3 + k4 * b4) % N == (b1 + b2 + b3 + b4) % N

/-- Every sorted `0 < b₁ < b₂ < b₃ < b₄ < N` is `good`. -/
def check (N : ℕ) : Bool :=
  allLT N fun b4 => allLT b4 fun b3 => allLT b3 fun b2 => allLT b2 fun b1 =>
    b1 == 0 || good N b1 b2 b3 b4

theorem good_spec {N b1 b2 b3 b4 : ℕ} (h : good N b1 b2 b3 b4 = true) :
    ∃ k1 k2 k3 k4 : ℕ, k1 + k2 + k3 + k4 ≤ 5 ∧ ¬ (k1 = 1 ∧ k2 = 1 ∧ k3 = 1 ∧ k4 = 1) ∧
      (k1 * b1 + k2 * b2 + k3 * b3 + k4 * b4) % N = (b1 + b2 + b3 + b4) % N := by
  simp only [good, exLT_eq_true] at h
  obtain ⟨k1, h1, k2, h2, k3, h3, k4, h4, h⟩ := h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_false_imp] at h
  obtain ⟨hne, hmod⟩ := h
  refine ⟨k1, k2, k3, k4, by omega, ?_, hmod⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  simp at hne

theorem check_spec {N : ℕ} (h : check N = true) {b1 b2 b3 b4 : ℕ}
    (h0 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h4 : b4 < N) :
    good N b1 b2 b3 b4 = true := by
  simp only [check, allLT_eq_true] at h
  have := h b4 h4 b3 h34 b2 h23 b1 h12
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · omega
  · exact h'

/-- Validity of a tuple does not depend on the order of its entries. -/
theorem validTuple_comp_perm {n : ℕ} {G : Type*} [AddCommGroup G] {g : Fin n → G}
    (hg : ValidTuple g) (σ : Equiv.Perm (Fin n)) : ValidTuple (g ∘ σ) := by
  intro k hk hsum i
  have h1 : ∑ j, (k ∘ σ.symm) j = n := (Equiv.sum_comp σ.symm k).trans hk
  have h2 : ∑ j, (k ∘ σ.symm) j • g j = ∑ j, g j := by
    have e1 : ∑ j, (k ∘ σ.symm) j • g j = ∑ j, k j • (g ∘ σ) j := by
      rw [← Equiv.sum_comp σ (fun j => (k ∘ σ.symm) j • g j)]
      simp
    have e2 : ∑ j, g j = ∑ j, (g ∘ σ) j := (Equiv.sum_comp σ g).symm
    rw [e1, e2, hsum]
  have := hg (k ∘ σ.symm) h1 h2 (σ i)
  simpa using this

/-- **Soundness.** If `check N` holds, no 5-subset of `ZMod N` is valid. -/
theorem not_isValidMod_five {N : ℕ} (hN : 0 < N) (hc : check N = true)
    (A : Finset (ZMod N)) (hA : #A = 5) : ¬ IsValidMod A := by
  intro hval
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨g0, hinj0, hg0⟩ := isValidMod_to_validTuple hA hval
  -- sort the tuple by `ZMod.val`
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Tuple.sort (fun i => (g0 i).val) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : Fin 5 → ZMod N, g = g0 ∘ σ := ⟨_, rfl⟩
  have hg : ValidTuple g := hgdef ▸ validTuple_comp_perm hg0 σ
  obtain ⟨v, hv⟩ : ∃ v : Fin 5 → ℕ, v = fun i => (g i).val := ⟨_, rfl⟩
  have hmono : Monotone v := by
    subst hv hgdef hσ
    exact Tuple.monotone_sort (fun i => (g0 i).val)
  have hinj : Function.Injective v := by
    intro i j hij
    subst hv hgdef
    exact σ.injective (hinj0 (ZMod.val_injective N hij))
  have hsm : StrictMono v := hmono.strictMono_of_injective hinj
  have hcast : ∀ i, g i = ((v i : ℕ) : ZMod N) := by
    intro i; subst hv; exact (ZMod.natCast_zmod_val (g i)).symm
  have v01 := hsm (show (0 : Fin 5) < 1 by decide)
  have v12 := hsm (show (1 : Fin 5) < 2 by decide)
  have v23 := hsm (show (2 : Fin 5) < 3 by decide)
  have v34 := hsm (show (3 : Fin 5) < 4 by decide)
  have v4 : v 4 < N := by subst hv; exact ZMod.val_lt (g 4)
  -- differences from the smallest entry
  obtain ⟨b1, hb1⟩ : ∃ b, v 1 = v 0 + b := ⟨v 1 - v 0, by omega⟩
  obtain ⟨b2, hb2⟩ : ∃ b, v 2 = v 0 + b := ⟨v 2 - v 0, by omega⟩
  obtain ⟨b3, hb3⟩ : ∃ b, v 3 = v 0 + b := ⟨v 3 - v 0, by omega⟩
  obtain ⟨b4, hb4⟩ : ∃ b, v 4 = v 0 + b := ⟨v 4 - v 0, by omega⟩
  obtain ⟨k1, k2, k3, k4, hk, hne, hmod⟩ :=
    good_spec (check_spec hc (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4)
      (by omega) (by omega) (by omega) (by omega) (by omega))
  -- the competing multiset
  obtain ⟨K, hK⟩ : ∃ K : Fin 5 → ℕ, K = ![5 - (k1 + k2 + k3 + k4), k1, k2, k3, k4] := ⟨_, rfl⟩
  have K0 : K 0 = 5 - (k1 + k2 + k3 + k4) := by rw [hK]; rfl
  have K1 : K 1 = k1 := by rw [hK]; rfl
  have K2 : K 2 = k2 := by rw [hK]; rfl
  have K3 : K 3 = k3 := by rw [hK]; rfl
  have K4 : K 4 = k4 := by rw [hK]; rfl
  have hKsum : ∑ i, K i = 5 := by
    rw [Fin.sum_univ_five, K0, K1, K2, K3, K4]
    omega
  have hc' : ((k1 * b1 + k2 * b2 + k3 * b3 + k4 * b4 : ℕ) : ZMod N) =
      ((b1 + b2 + b3 + b4 : ℕ) : ZMod N) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
  have hK0 : ((5 - (k1 + k2 + k3 + k4) : ℕ) : ZMod N) = 5 - (k1 + k2 + k3 + k4) := by
    push_cast [Nat.cast_sub hk]
    ring
  have hKval : ∑ i, K i • g i = ∑ i, g i := by
    rw [Fin.sum_univ_five, Fin.sum_univ_five, K0, K1, K2, K3, K4]
    simp only [hcast, nsmul_eq_mul]
    rw [hb1, hb2, hb3, hb4, hK0]
    push_cast at hc' ⊢
    linear_combination hc'
  have hall := hg K hKsum hKval
  exact hne ⟨K1 ▸ hall 1, K2 ▸ hall 2, K3 ▸ hall 3, K4 ▸ hall 4⟩

set_option maxRecDepth 100000 in
theorem check_24 : check 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_25 : check 25 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_26 : check 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem check_27 : check 27 = true := by decide +kernel

end MinModulusGap.N5

namespace MinModulusGap

open N5 in
/-- **Conjecture 1 at `n = 5`**: a valid 5-subset of `ZMod N` (`N > 0`) forces `N ≥ 28`.
The bound is attained by `{0, 1, 3, 7, 15} ⊆ ZMod 28` (Fonollosa's Main Theorem). -/
theorem cyclic_min_modulus_five (N : ℕ) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = 5) (hval : IsValidMod A) : 28 ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have h24 : 24 ≤ N := by
    obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
    rcases non_elem2_abelian_gap 5 (by decide) g hg with ⟨hcard16, hexp2⟩ | hmin
    · exfalso
      rw [ZMod.card] at hcard16
      subst hcard16
      have h1 := hexp2 (1 : ZMod 16)
      revert h1; decide
    · simpa [ZMod.card] using hmin
  refine le_of_not_gt fun hlt => ?_
  interval_cases N
  · exact not_isValidMod_five (by norm_num) check_24 A hcard hval
  · exact not_isValidMod_five (by norm_num) check_25 A hcard hval
  · exact not_isValidMod_five (by norm_num) check_26 A hcard hval
  · exact not_isValidMod_five (by norm_num) check_27 A hcard hval

end MinModulusGap

