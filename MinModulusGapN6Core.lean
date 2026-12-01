import MinModulusGap
import MinModulusGapN5

/-!
# Soundness & Pure-Kernel Certificate Verifier for Conjecture 1 at `n = 6`

This module replaces `native_decide` in `MinModulusGapN6` with a **pure-kernel**
certificate-checking architecture (0 `sorry`, 0 `native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only):

1. **Affine Symmetry Normal Form (`exists_normal_form_six`)**:
   Every valid 6-subset `A ⊆ ZMod N` (`N > 0`) can be translated and unit-scaled so that
   `0 ∈ A`, `(d : ZMod N) ∈ A` where `d ∣ N` (`1 ≤ d < N`) is the minimum of
   `Nat.gcd (y - z).val N` over all distinct pairs `y ≠ z ∈ A`.
   - When `d = 1`, reflection `x ↦ 1 - x` further ensures the remaining 4 sorted elements
     `2 ≤ b₂ < b₃ < b₄ < b₅ < N` satisfy `b₂ + b₅ ≤ N + 1` (hence `2 * b₂ ≤ N + 1`).
   - When `d > 1`, the remaining 4 sorted elements `0 < b₂ < b₃ < b₄ < b₅ < N` (`≠ d`)
     satisfy `d ≤ gcd(bᵢ, N)`, `d ≤ gcd(|bᵢ - d|, N)`, and `d ≤ gcd(bⱼ - bᵢ, N)` for `i < j`.

2. **Certificate-Checked Refutation Trees (`checkCertD1`, `checkCertDiv`)**:
   Instead of searching multiplicity vectors inside the Lean kernel, an external certificate
   stream specifies at each DFS node either `0` (branch) or a witness index `wid > 0` into a
   frequency-sorted witness table `wt`. The Lean kernel verifies each leaf witness in `O(1)`
   time using `decide +kernel`.
-/

open Finset

namespace MinModulusGap.N6Core

open MinModulusGap.N5 (validTuple_comp_perm)

/-! ### Section 1: Hereditary Invalidity (`Inv`) -/

/-- `dot ks bs = ∑ kᵢ bᵢ` (zip, truncated to the shorter list). -/
def dot : List ℕ → List ℕ → ℕ
  | k :: ks, b :: bs => k * b + dot ks bs
  | _, _ => 0

/-- `l` (an `m`-element difference list) is invalid in its own size: some multiplicities `ks`
with `∑ ks ≤ m + 1`, not all ones, give `∑ kᵢ bᵢ ≡ ∑ bᵢ (mod N)`. -/
def Inv (N : ℕ) (l : List ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length = l.length ∧ ks.sum ≤ l.length + 1 ∧ (∃ k ∈ ks, k ≠ 1) ∧
    dot ks l % N = l.sum % N

/-- Invalidity is hereditary: pad the witness with multiplicity `1` for the new entry. -/
theorem Inv.cons {N : ℕ} {l : List ℕ} (y : ℕ) (h : Inv N l) : Inv N (y :: l) := by
  obtain ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, hmod⟩ := h
  refine ⟨1 :: ks, by simp [hlen], by simp; omega, ⟨k, List.mem_cons_of_mem _ hk, hk1⟩, ?_⟩
  show (1 * y + dot ks l) % N = (y + l.sum) % N
  rw [one_mul]
  exact Nat.ModEq.add_left y hmod

/-- Any invalid 5-element difference list rules out the corresponding valid 6-tuple in `ZMod N`. -/
theorem not_validTuple_of_inv_five {N : ℕ} [NeZero N] {b1 b2 b3 b4 b5 : ℕ}
    (hinv : Inv N [b5, b4, b3, b2, b1]) :
    ¬ ValidTuple (![(0 : ZMod N), (b1 : ZMod N), (b2 : ZMod N),
      (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N)]) := by
  intro hg
  obtain ⟨ks, hlen, hsum, ⟨k, hkmem, hk1⟩, hmod⟩ := hinv
  obtain ⟨c5, c4, c3, c2, c1, rfl⟩ : ∃ c5 c4 c3 c2 c1, ks = [c5, c4, c3, c2, c1] := by
    match ks, hlen with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [dot, List.sum_cons, List.sum_nil] at hmod
  obtain ⟨K, hK⟩ : ∃ K : Fin 6 → ℕ,
      K = ![6 - (c1 + c2 + c3 + c4 + c5), c1, c2, c3, c4, c5] := ⟨_, rfl⟩
  have K0 : K 0 = 6 - (c1 + c2 + c3 + c4 + c5) := by rw [hK]; rfl
  have K1 : K 1 = c1 := by rw [hK]; rfl
  have K2 : K 2 = c2 := by rw [hK]; rfl
  have K3 : K 3 = c3 := by rw [hK]; rfl
  have K4 : K 4 = c4 := by rw [hK]; rfl
  have K5 : K 5 = c5 := by rw [hK]; rfl
  have hle : c1 + c2 + c3 + c4 + c5 ≤ 6 := by omega
  have hKsum : ∑ i, K i = 6 := by
    rw [Fin.sum_univ_six, K0, K1, K2, K3, K4, K5]
    omega
  have hc' : ((c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 : ℕ) : ZMod N) =
      ((b1 + b2 + b3 + b4 + b5 : ℕ) : ZMod N) := by
    rw [ZMod.natCast_eq_natCast_iff']
    have e1 : c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 =
        c5 * b5 + (c4 * b4 + (c3 * b3 + (c2 * b2 + (c1 * b1 + 0)))) := by ring
    have e2 : b1 + b2 + b3 + b4 + b5 = b5 + (b4 + (b3 + (b2 + (b1 + 0)))) := by ring
    rw [e1, e2]
    exact hmod
  have hKval : ∑ i, K i • (![(0 : ZMod N), (b1 : ZMod N), (b2 : ZMod N),
      (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N)]) i =
      ∑ i, (![(0 : ZMod N), (b1 : ZMod N), (b2 : ZMod N),
      (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N)]) i := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six, K0, K1, K2, K3, K4, K5]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, nsmul_eq_mul,
      mul_zero, zero_add]
    push_cast at hc' ⊢
    exact hc'
  have hall := hg K hKsum hKval
  have e1 : c1 = 1 := K1 ▸ hall 1
  have e2 : c2 = 1 := K2 ▸ hall 2
  have e3 : c3 = 1 := K3 ▸ hall 3
  have e4 : c4 = 1 := K4 ▸ hall 4
  have e5 : c5 = 1 := K5 ▸ hall 5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### Section 2: Affine Symmetry (Translation, Unit Scaling, Reflection) -/

/-- Translation preserves `ValidTuple`. -/
lemma validTuple_add_const {n : ℕ} {G : Type*} [AddCommGroup G] {g : Fin n → G}
    (hg : ValidTuple g) (c : G) : ValidTuple (fun i => g i + c) := by
  intro k hk hsum
  apply hg k hk
  have h1 : ∑ i, k i • (g i + c) = (∑ i, k i • g i) + n • c := by
    simp_rw [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hk]
  have h2 : ∑ i, (g i + c) = (∑ i, g i) + n • c := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [h1, h2] at hsum
  exact add_right_cancel hsum

/-- Scaling by a unit in `ZMod N` preserves `ValidTuple`. -/
lemma validTuple_unit_mul {n N : ℕ} {g : Fin n → ZMod N}
    (hg : ValidTuple g) {u : ZMod N} (hu : IsUnit u) :
    ValidTuple (fun i => u * g i) := by
  intro k hk hsum
  apply hg k hk
  have h1 : ∑ i, k i • (u * g i) = u * ∑ i, k i • g i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [nsmul_eq_mul, mul_left_comm]
  have h2 : ∑ i, u * g i = u * ∑ i, g i := (Finset.mul_sum ..).symm
  rw [h1, h2] at hsum
  exact hu.mul_left_cancel hsum

/-- Reflection `x ↦ c - x` in `ZMod N` preserves `ValidTuple`. -/
lemma validTuple_const_sub {n N : ℕ} {g : Fin n → ZMod N}
    (hg : ValidTuple g) (c : ZMod N) : ValidTuple (fun i => c - g i) := by
  have hneg : ValidTuple (fun i => (-1 : ZMod N) * g i) :=
    validTuple_unit_mul hg isUnit_one.neg
  have hadd := validTuple_add_const hneg c
  simpa [sub_eq_add_neg, add_comm] using hadd

/-- Multiplying by a coprime element preserves `Nat.gcd x.val N`. -/
lemma gcd_val_unit_mul {N : ℕ} [NeZero N] {u : ZMod N} (hu : Nat.gcd u.val N = 1) (x : ZMod N) :
    Nat.gcd (u * x).val N = Nat.gcd x.val N := by
  have hval : (u * x).val = (u.val * x.val) % N := ZMod.val_mul u x
  rw [hval, ← Nat.gcd_rec, Nat.gcd_comm]
  have hcop : Nat.Coprime u.val N := hu
  exact hcop.gcd_mul_left_cancel x.val

/-- Symmetric difference gcd: for `x, y : ℕ` with `x < N`, `y < N`,
`Nat.gcd ((x : ZMod N) - (y : ZMod N)).val N = Nat.gcd (if y ≤ x then x - y else y - x) N`. -/
lemma gcd_sub_zmod_eq {N : ℕ} [NeZero N] {x y : ℕ} (hx : x < N) (hy : y < N) :
    Nat.gcd (((x : ZMod N) - (y : ZMod N)).val) N =
      Nat.gcd (if y ≤ x then x - y else y - x) N := by
  by_cases hle : y ≤ x
  · rw [ite_eq_left_iff.mpr (fun h => absurd hle h)]
    have hcast : ((x : ZMod N) - (y : ZMod N)) = ((x - y : ℕ) : ZMod N) := by
      rw [Nat.cast_sub hle]
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hle)]
    have hlt : x < y := by omega
    have hcast : ((x : ZMod N) - (y : ZMod N)) = ((N - (y - x) : ℕ) : ZMod N) := by
      rw [Nat.cast_sub (by omega : y - x ≤ N), ZMod.natCast_self, zero_sub,
        Nat.cast_sub (le_of_lt hlt)]
      ring
    rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hgcd : Nat.gcd (N - (y - x)) N = Nat.gcd (y - x) N := by
      have h1 := Nat.gcd_sub_self_left (show y - x ≤ N by omega)
      -- Wait: `gcd (N - a) N = gcd a N` via `gcd_add_self_left`!
      have h2 : (N - (y - x)) + (y - x) = N := Nat.sub_add_cancel (by omega)
      refine Nat.dvd_antisymm ?_ ?_
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        have hda : Nat.gcd (N - (y - x)) N ∣ N - (y - x) := Nat.gcd_dvd_left _ _
        have hdb : Nat.gcd (N - (y - x)) N ∣ N := Nat.gcd_dvd_right _ _
        have := Nat.dvd_sub hdb hda
        rwa [Nat.sub_sub_self (by omega)] at this
      · refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
        exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    exact hgcd

/-- **Affine Normal Form for Valid 6-Subsets of `ZMod N`**:
Given `hunit` (every `x : ZMod N` can be unit-scaled to `gcd(x.val, N)`), any valid 6-subset
`A ⊆ ZMod N` yields a divisor `d ∣ N` (`1 ≤ d < N`) and four sorted residues
`0 < b₂ < b₃ < b₄ < b₅ < N` (all `≠ d`) forming a valid 6-tuple `![0, d, b₂, b₃, b₄, b₅]`,
with `b₂ + b₅ ≤ N + 1` when `d = 1`, and pairwise `d ≤ gcd(|x - y|, N)` when `d > 1`. -/
theorem exists_normal_form_six {N : ℕ} (hN : 0 < N)
    (hunit : ∀ x : ZMod N, ∃ u : ZMod N, Nat.gcd u.val N = 1 ∧ u * x = ((Nat.gcd x.val N : ℕ) : ZMod N))
    (A : Finset (ZMod N)) (hcard : #A = 6) (hval : IsValidMod A) :
    (∃ b2 b3 b4 b5 : ℕ, 2 ≤ b2 ∧ b2 < b3 ∧ b3 < b4 ∧ b4 < b5 ∧ b5 ≤ N + 1 - b2 ∧
      ValidTuple (![(0 : ZMod N), (1 : ZMod N), (b2 : ZMod N),
        (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N)])) ∨
    (∃ d b2 b3 b4 b5 : ℕ, 1 < d ∧ d < N ∧ d ∣ N ∧
      0 < b2 ∧ b2 < b3 ∧ b3 < b4 ∧ b4 < b5 ∧ b5 < N ∧
      b2 ≠ d ∧ b3 ≠ d ∧ b4 ≠ d ∧ b5 ≠ d ∧
      d ≤ Nat.gcd b2 N ∧ d ≤ Nat.gcd b3 N ∧ d ≤ Nat.gcd b4 N ∧ d ≤ Nat.gcd b5 N ∧
      d ≤ Nat.gcd (if d ≤ b2 then b2 - d else d - b2) N ∧
      d ≤ Nat.gcd (if d ≤ b3 then b3 - d else d - b3) N ∧
      d ≤ Nat.gcd (if d ≤ b4 then b4 - d else d - b4) N ∧
      d ≤ Nat.gcd (if d ≤ b5 then b5 - d else d - b5) N ∧
      d ≤ Nat.gcd (b3 - b2) N ∧ d ≤ Nat.gcd (b4 - b2) N ∧ d ≤ Nat.gcd (b5 - b2) N ∧
      d ≤ Nat.gcd (b4 - b3) N ∧ d ≤ Nat.gcd (b5 - b3) N ∧ d ≤ Nat.gcd (b5 - b4) N ∧
      ValidTuple (![(0 : ZMod N), (d : ZMod N), (b2 : ZMod N),
        (b3 : ZMod N), (b4 : ZMod N), (b5 : ZMod N)])) := by
  classical
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  obtain ⟨g0, hinj0, hg0⟩ := isValidMod_to_validTuple hcard hval
  -- Pick a pair `(i0, i1)` (`i0 ≠ i1`) minimizing `Nat.gcd (g0 i1 - g0 i0).val N`.
  let pairs : Finset (Fin 6 × Fin 6) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hpairs_ne : pairs.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
  obtain ⟨⟨i0, i1⟩, hp_mem, hp_min⟩ :=
    Finset.exists_min_image pairs (fun p => Nat.gcd (g0 p.2 - g0 p.1).val N) hpairs_ne
  have hi01 : i0 ≠ i1 := (Finset.mem_filter.mp hp_mem).2
  set d : ℕ := Nat.gcd (g0 i1 - g0 i0).val N
  have hd_dvd : d ∣ N := Nat.gcd_dvd_right _ _
  have hdiff_ne : g0 i1 - g0 i0 ≠ 0 := sub_ne_zero.mpr (fun h => hi01 (hinj0 h).symm)
  have hdiff_pos : 0 < (g0 i1 - g0 i0).val := Nat.pos_of_ne_zero (fun h => hdiff_ne ((ZMod.val_eq_zero _).mp h))
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_right _ hN
  have hd_lt : d < N := by
    have hle : d ≤ (g0 i1 - g0 i0).val := Nat.gcd_le_left _ hdiff_pos
    have hlt : (g0 i1 - g0 i0).val < N := ZMod.val_lt _
    omega
  -- Translate by `-g0 i0` and scale by a unit `u` mapping `g0 i1 - g0 i0` to `d`.
  obtain ⟨u, hu_gcd, hu_eq⟩ := hunit (g0 i1 - g0 i0)
  have hu_unit : IsUnit u := (ZMod.isUnit_iff_coprime u.val N).mpr hu_gcd |> fun h => by
    rwa [ZMod.natCast_zmod_val] at h
  let g1 : Fin 6 → ZMod N := fun i => u * (g0 i + (-g0 i0))
  have hg1 : ValidTuple g1 := validTuple_unit_mul (validTuple_add_const hg0 (-g0 i0)) hu_unit
  have hinj1 : Function.Injective g1 := validTuple_injective g1 hg1
  have hg1_i0 : g1 i0 = 0 := by simp [g1]
  have hg1_i1 : g1 i1 = (d : ZMod N) := by
    dsimp [g1]; rw [← sub_eq_add_neg]; exact hu_eq
  have hgcd_ge : ∀ i j : Fin 6, i ≠ j → d ≤ Nat.gcd (g1 j - g1 i).val N := by
    intro i j hij
    have hsub : g1 j - g1 i = u * (g0 j - g0 i) := by dsimp [g1]; ring
    rw [hsub, gcd_val_unit_mul hu_gcd]
    exact hp_min (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
  -- Collect the 4 remaining indices `Finset.univ \ {i0, i1}` and sort their `ZMod.val`s.
  let remIdx : Finset (Fin 6) := (Finset.univ.erase i0).erase i1
  have hrem_card : remIdx.card = 4 := by
    have hi1_in : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    have h1 : remIdx.card + 1 = (Finset.univ.erase i0).card := Finset.card_erase_add_one hi1_in
    have h2 := Finset.card_erase_add_one (Finset.mem_univ i0)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  let e4 : Fin 4 ≃ {x // x ∈ remIdx} := (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
  let r0 : Fin 4 → ZMod N := fun k => g1 (e4 k).val
  have hr0_inj : Function.Injective r0 := fun a b h => e4.injective (Subtype.ext (hinj1 h))
  let σ4 : Equiv.Perm (Fin 4) := Tuple.sort (fun k => (r0 k).val)
  let r : Fin 4 → ZMod N := r0 ∘ σ4
  let v : Fin 4 → ℕ := fun k => (r k).val
  have hv_mono : Monotone v := Tuple.monotone_sort (fun k => (r0 k).val)
  have hv_inj : Function.Injective v := fun a b h =>
    σ4.injective (hr0_inj (ZMod.val_injective N h))
  have hv_sm : StrictMono v := hv_mono.strictMono_of_injective hv_inj
  have hv_lt : ∀ k : Fin 4, v k < N := fun k => ZMod.val_lt (r k)
  have hr_cast : ∀ k : Fin 4, r k = (v k : ZMod N) := fun k => (ZMod.natCast_zmod_val (r k)).symm
  have hr_ne0 : ∀ k : Fin 4, r k ≠ 0 := by
    intro k h0
    have hmem := (e4 (σ4 k)).property
    have hneq : (e4 (σ4 k)).val ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
    exact hneq (hinj1 (h0.trans hg1_i0.symm))
  have hr_ned : ∀ k : Fin 4, r k ≠ (d : ZMod N) := by
    intro k hd
    have hmem := (e4 (σ4 k)).property
    have hneq : (e4 (σ4 k)).val ≠ i1 := (Finset.mem_erase.mp hmem).1
    exact hneq (hinj1 (hd.trans hg1_i1.symm))
  have hv_pos : ∀ k : Fin 4, 0 < v k := fun k =>
    Nat.pos_of_ne_zero (fun h => hr_ne0 k ((ZMod.val_eq_zero _).mp h))
  have hv_ned : ∀ k : Fin 4, v k ≠ d := by
    intro k hEq
    apply hr_ned k
    rw [hr_cast k, hEq]
  -- Build permutation `τ : Equiv.Perm (Fin 6)` placing `i0, i1, e4 (σ4 0..3)` at `0..5`.
  let toIdx : Fin 6 → Fin 6 := ![i0, i1, (e4 (σ4 0)).val, (e4 (σ4 1)).val,
    (e4 (σ4 2)).val, (e4 (σ4 3)).val]
  have htoIdx_inj : Function.Injective toIdx := by
    intro a b hab
    have hnot0 : ∀ k : Fin 4, (e4 (σ4 k)).val ≠ i0 := fun k =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (e4 (σ4 k)).property).2).1
    have hnot1 : ∀ k : Fin 4, (e4 (σ4 k)).val ≠ i1 := fun k =>
      (Finset.mem_erase.mp (e4 (σ4 k)).property).1
    have hinj4 : ∀ j k : Fin 4, (e4 (σ4 j)).val = (e4 (σ4 k)).val → j = k := fun j k h =>
      σ4.injective (e4.injective (Subtype.ext h))
    fin_cases a <;> fin_cases b <;> dsimp [toIdx] at hab ⊢ <;>
      first | rfl | exact absurd hab hi01 | exact absurd hab hi01.symm |
        exact absurd hab (hnot0 _).symm | exact absurd hab (hnot0 _) |
        exact absurd hab (hnot1 _).symm | exact absurd hab (hnot1 _) |
        (have := hinj4 _ _ hab; simp at this)
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective toIdx
    ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨htoIdx_inj, rfl⟩)
  have hg_std : ValidTuple (![(0 : ZMod N), (d : ZMod N), (v 0 : ZMod N),
      (v 1 : ZMod N), (v 2 : ZMod N), (v 3 : ZMod N)]) := by
    have hperm := validTuple_comp_perm hg1 τ
    have heq : g1 ∘ τ = ![(0 : ZMod N), (d : ZMod N), (v 0 : ZMod N),
        (v 1 : ZMod N), (v 2 : ZMod N), (v 3 : ZMod N)] := by
      ext j
      fin_cases j
      · simp [τ, toIdx, hg1_i0]
      · simp [τ, toIdx, hg1_i1]
      · exact hr_cast 0
      · exact hr_cast 1
      · exact hr_cast 2
      · exact hr_cast 3
    rwa [heq] at hperm
  have v01 : v 0 < v 1 := hv_sm (show (0 : Fin 4) < 1 by decide)
  have v12 : v 1 < v 2 := hv_sm (show (1 : Fin 4) < 2 by decide)
  have v23 : v 2 < v 3 := hv_sm (show (2 : Fin 4) < 3 by decide)
  by_cases hd1 : d = 1
  · left
    rw [hd1] at hg_std hv_ned
    simp only [Nat.cast_one] at hg_std
    have hv0_ge2 : 2 ≤ v 0 := by have := hv_pos 0; have := hv_ned 0; omega
    by_cases hrefl : v 0 + v 3 ≤ N + 1
    · exact ⟨v 0, v 1, v 2, v 3, hv0_ge2, v01, v12, v23, by omega, hg_std⟩
    · -- Apply reflection `x ↦ 1 - x` and swap indices `0 ↔ 1`, `2 ↔ 5`, `3 ↔ 4`.
      let w0 := N + 1 - v 3
      let w1 := N + 1 - v 2
      let w2 := N + 1 - v 1
      let w3 := N + 1 - v 0
      have hv3_lt : v 3 < N := hv_lt 3
      have hw_cast : ∀ x : ℕ, 2 ≤ x → x < N → (1 : ZMod N) - (x : ZMod N) = ((N + 1 - x : ℕ) : ZMod N) := by
        intro x hx2 hxN
        rw [Nat.cast_sub (by omega : x ≤ N + 1), Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
      have hrefl_val := validTuple_const_sub hg_std (1 : ZMod N)
      let flip : Equiv.Perm (Fin 6) := Equiv.ofBijective (![1, 0, 5, 4, 3, 2] : Fin 6 → Fin 6)
        (by decide)
      have hperm := validTuple_comp_perm hrefl_val flip
      have heq_flip : (fun i => (1 : ZMod N) - (![(0 : ZMod N), (1 : ZMod N), (v 0 : ZMod N),
          (v 1 : ZMod N), (v 2 : ZMod N), (v 3 : ZMod N)]) i) ∘ flip =
          ![(0 : ZMod N), (1 : ZMod N), (w0 : ZMod N), (w1 : ZMod N), (w2 : ZMod N), (w3 : ZMod N)] := by
        ext j
        fin_cases j <;>
          simp [flip, w0, w1, w2, w3, hw_cast (v 0) (by omega) (hv_lt 0),
            hw_cast (v 1) (by omega) (hv_lt 1), hw_cast (v 2) (by omega) (hv_lt 2),
            hw_cast (v 3) (by omega) (hv_lt 3)]
      rw [heq_flip] at hperm
      refine ⟨w0, w1, w2, w3, by omega, by omega, by omega, by omega, by omega, hperm⟩
  · right
    have hd_gt1 : 1 < d := by omega
    have hgcd_0 : ∀ k : Fin 4, d ≤ Nat.gcd (v k) N := by
      intro k
      have h := hgcd_ge i0 (e4 (σ4 k)).val (fun heq =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp (e4 (σ4 k)).property).2).1 heq.symm)
      rw [hg1_i0, sub_zero] at h
      exact h
    have hgcd_d : ∀ k : Fin 4, d ≤ Nat.gcd (if d ≤ v k then v k - d else d - v k) N := by
      intro k
      have h := hgcd_ge i1 (e4 (σ4 k)).val (fun heq =>
        (Finset.mem_erase.mp (e4 (σ4 k)).property).1 heq.symm)
      rw [hg1_i1] at h
      have hrk : g1 (e4 (σ4 k)).val = (v k : ZMod N) := hr_cast k
      rw [hrk, gcd_sub_zmod_eq (hv_lt k) hd_lt] at h
      exact h
    have hgcd_pair : ∀ j k : Fin 4, j < k → d ≤ Nat.gcd (v k - v j) N := by
      intro j k hjk
      have hneq : (e4 (σ4 j)).val ≠ (e4 (σ4 k)).val := fun heq =>
        ne_of_lt hjk (σ4.injective (e4.injective (Subtype.ext heq)))
      have h := hgcd_ge (e4 (σ4 j)).val (e4 (σ4 k)).val hneq
      have hrj : g1 (e4 (σ4 j)).val = (v j : ZMod N) := hr_cast j
      have hrk : g1 (e4 (σ4 k)).val = (v k : ZMod N) := hr_cast k
      rw [hrj, hrk, gcd_sub_zmod_eq (hv_lt k) (hv_lt j),
        ite_eq_left_iff.mpr (fun hle => absurd (le_of_lt (hv_sm hjk)) hle)] at h
      exact h
    exact ⟨d, v 0, v 1, v 2, v 3, hd_gt1, hd_lt, hd_dvd,
      hv_pos 0, v01, v12, v23, hv_lt 3,
      hv_ned 0, hv_ned 1, hv_ned 2, hv_ned 3,
      hgcd_0 0, hgcd_0 1, hgcd_0 2, hgcd_0 3,
      hgcd_d 0, hgcd_d 1, hgcd_d 2, hgcd_d 3,
      hgcd_pair 0 1 (by decide), hgcd_pair 0 2 (by decide), hgcd_pair 0 3 (by decide),
      hgcd_pair 1 2 (by decide), hgcd_pair 1 3 (by decide), hgcd_pair 2 3 (by decide),
      hg_std⟩

/-! ### Section 3: Pure-Kernel Certificate Verifiers & Soundness -/

/-- Check a single precomputed witness `wid` from table `wt` for difference list `l`. -/
def checkW (N : ℕ) (wt : List (List ℕ)) (l : List ℕ) (wid : ℕ) : Bool :=
  let ks := wt.getD wid []
  ks.length == l.length && ks.sum ≤ l.length + 1 &&
  match ks with
  | k :: _ => k != 1 && dot ks l % N == l.sum % N
  | [] => false

theorem checkW_sound {N : ℕ} {wt : List (List ℕ)} {l : List ℕ} {wid : ℕ}
    (h : checkW N wt l wid = true) : Inv N l := by
  dsimp [checkW] at h
  generalize hks : wt.getD wid [] = ks at h
  cases ks with
  | nil => simp at h
  | cons k rest =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hlen, hsum⟩, hk1, hmod⟩ := h
    exact ⟨k :: rest, hlen, hsum, ⟨k, List.mem_cons_self, hk1⟩, hmod⟩

/-- Base-64 character decoder (`0-9 A-Z a-z + /`). -/
def dec64 (c : Char) : ℕ :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then n - 48
  else if 65 ≤ n && n ≤ 90 then n - 55
  else if 97 ≤ n && n ≤ 122 then n - 61
  else if n == 43 then 62
  else 63

/-- Read one 2-char base-64 integer from the certificate stream. -/
def readPair : List Char → Option (ℕ × List Char)
  | c1 :: c2 :: rest => some (dec64 c1 * 64 + dec64 c2, rest)
  | _ => none

/-- Structural loop over `[lo, lo + fuel)`. -/
def loopRange (step : ℕ → List Char → Option (List Char)) :
    ℕ → ℕ → List Char → Option (List Char)
  | 0, _, s => some s
  | fuel + 1, x, s =>
    match step x s with
    | none => none
    | some s' => loopRange step fuel (x + 1) s'

theorem loopRange_sound {step : ℕ → List Char → Option (List Char)}
    {P : ℕ → Prop}
    (hstep : ∀ x s s', step x s = some s' → P x) :
    ∀ fuel lo s s', loopRange step fuel lo s = some s' →
      ∀ x, lo ≤ x → x < lo + fuel → P x := by
  intro fuel
  induction fuel with
  | zero => intro lo s s' _ x h1 h2; omega
  | succ fuel ih =>
    intro lo s s' h x h1 h2
    dsimp [loopRange] at h
    cases hst : step lo s with
    | none => simp [hst] at h
    | some s1 =>
      rw [hst] at h
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · exact hstep lo s s1 hst
      · exact ih (lo + 1) s1 s' h x (by omega) (by omega)

/-- Certificate verifier for `d = 1` with reflection `b₂ + b₅ ≤ N + 1`. -/
def verifyD1 (N : ℕ) (wt : List (List ℕ)) :
    ℕ → List ℕ → ℕ → ℕ → List Char → Option (List Char)
  | 0, l, lo, hi, st =>
    if hi < lo then some st
    else loopRange (fun x s =>
      match readPair s with
      | some (wid, s1) => if wid != 0 && checkW N wt (x :: l) wid then some s1 else none
      | _ => none) (hi + 1 - lo) lo st
  | d + 1, l, lo, hi, st =>
    if hi < lo then some st
    else loopRange (fun x s =>
      let l' := x :: l
      match readPair s with
      | some (0, s1) =>
        let nextHi := if d == 2 then N + 1 - x else hi
        verifyD1 N wt d l' (x + 1) nextHi s1
      | some (wid, s1) => if checkW N wt l' wid then some s1 else none
      | _ => none) (hi + 1 - lo) lo st

/-- Top-level `d = 1` certificate checker. -/
def checkCertD1 (N : ℕ) (wt : List (List ℕ)) (s : String) : Bool :=
  match readPair s.toList with
  | some (0, rest) =>
    match verifyD1 N wt 3 [1] 2 ((N + 1) / 2) rest with
    | some [] => true
    | _ => false
  | _ => false

theorem verifyD1_zero_sound {N : ℕ} {wt : List (List ℕ)} {l : List ℕ} {lo hi : ℕ}
    {st st' : List Char} (h : verifyD1 N wt 0 l lo hi st = some st')
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) : Inv N (x :: l) := by
  dsimp [verifyD1] at h
  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (by omega))] at h
  refine loopRange_sound (P := fun y => Inv N (y :: l)) ?_ (hi + 1 - lo) lo st st' h x hlo (by omega)
  intro y s s1 hstep
  cases hr : readPair s with
  | none => simp [hr] at hstep
  | some p =>
    rcases p with ⟨wid, s2⟩
    simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hstep
    split_ifs at hstep with hchk
    exact checkW_sound hchk.2

theorem verifyD1_succ_sound {N : ℕ} {wt : List (List ℕ)} {d : ℕ} {l : List ℕ} {lo hi : ℕ}
    {st st' : List Char} (h : verifyD1 N wt (d + 1) l lo hi st = some st')
    {x : ℕ} (hlo : lo ≤ x) (hhi : x ≤ hi) :
    Inv N (x :: l) ∨ ∃ s1 s2, verifyD1 N wt d (x :: l) (x + 1) (if d == 2 then N + 1 - x else hi) s1 = some s2 := by
  dsimp [verifyD1] at h
  rw [ite_eq_right_iff.mpr (fun hlt => absurd hlt (by omega))] at h
  refine loopRange_sound (P := fun y => Inv N (y :: l) ∨
      ∃ s1 s2, verifyD1 N wt d (y :: l) (y + 1) (if d == 2 then N + 1 - y else hi) s1 = some s2)
    ?_ (hi + 1 - lo) lo st st' h x hlo (by omega)
  intro y s s' hstep
  cases hr : readPair s with
  | none => simp [hr] at hstep
  | some p =>
    rcases p with ⟨wid, s1⟩
    rw [hr] at hstep
    cases wid with
    | zero => exact Or.inr ⟨s1, s', hstep⟩
    | succ wid' =>
      simp only at hstep
      split_ifs at hstep with hchk
      exact Or.inl (checkW_sound hchk)

theorem checkCertD1_sound {N : ℕ} {wt : List (List ℕ)} {s : String}
    (hc : checkCertD1 N wt s = true)
    {b2 b3 b4 b5 : ℕ} (h2 : 2 ≤ b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5)
    (h5 : b5 ≤ N + 1 - b2) : Inv N [b5, b4, b3, b2, 1] := by
  dsimp [checkCertD1] at hc
  cases hr : readPair s.toList with
  | none => simp [hr] at hc
  | some p =>
    rcases p with ⟨w0, rest⟩
    rw [hr] at hc
    cases w0 with
    | succ _ => simp at hc
    | zero =>
      cases hv : verifyD1 N wt 3 [1] 2 ((N + 1) / 2) rest with
      | none => simp [hv] at hc
      | some rem =>
        have hb2_hi : b2 ≤ (N + 1) / 2 := by omega
        rcases verifyD1_succ_sound hv (x := b2) h2 hb2_hi with hinv | ⟨s1, s2, hv2⟩
        · exact ((hinv.cons b3).cons b4).cons b5
        simp only [beq_self_eq_true, ↓reduceIte] at hv2
        rcases verifyD1_succ_sound hv2 (x := b3) (by omega) (by omega) with hinv | ⟨s3, s4, hv1⟩
        · exact (hinv.cons b4).cons b5
        simp only [show (1 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv1
        rcases verifyD1_succ_sound hv1 (x := b4) (by omega) (by omega) with hinv | ⟨s5, s6, hv0⟩
        · exact hinv.cons b5
        simp only [show (0 == 2) = false by decide, Bool.false_eq_true, ↓reduceIte] at hv0
        exact verifyD1_zero_sound hv0 (x := b5) (by omega) (by omega)

/-- Structural loop over suffixes `(x, rest)` of a list `xs`. -/
def loopSuffixes (step : ℕ → List ℕ → List Char → Option (List Char)) :
    List ℕ → List Char → Option (List Char)
  | [], st => some st
  | x :: xs, st =>
    match step x xs st with
    | none => none
    | some s' => loopSuffixes step xs s'

theorem loopSuffixes_sound {step : ℕ → List ℕ → List Char → Option (List Char)}
    {P : ℕ → List ℕ → Prop}
    (hstep : ∀ x rest s s', step x rest s = some s' → P x rest) :
    ∀ xs st st', loopSuffixes step xs st = some st' →
      ∀ a ∈ xs, ∃ rest, (∀ y ∈ rest, y ∈ xs) ∧
        (xs.Pairwise (· < ·) → rest.Pairwise (· < ·) ∧ ∀ y ∈ xs, a < y → y ∈ rest) ∧
        P a rest := by
  intro xs
  induction xs with
  | nil => intro _ _ _ a ha; cases ha
  | cons x tail ih =>
    intro st st' h a ha
    dsimp [loopSuffixes] at h
    cases hst : step x tail st with
    | none => simp [hst] at h
    | some s1 =>
      rw [hst] at h
      rcases List.mem_cons.mp ha with rfl | hmem
      · refine ⟨tail, fun y hy => List.mem_cons_of_mem _ hy, ?_, hstep a tail st s1 hst⟩
        intro hpw
        refine ⟨(List.pairwise_cons.mp hpw).2, fun y hy hlt => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · omega
        · exact hyt
      · obtain ⟨rest, hsub, hpw_imp, hPa⟩ := ih s1 st' h a hmem
        refine ⟨rest, fun y hy => List.mem_cons_of_mem _ (hsub y hy), ?_, hPa⟩
        intro hpw
        have hhead := (List.pairwise_cons.mp hpw).1
        have htail := (List.pairwise_cons.mp hpw).2
        obtain ⟨hpw_rest, hgt⟩ := hpw_imp htail
        refine ⟨hpw_rest, fun y hy hlt => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hyt
        · have := hhead a hmem; omega
        · exact hgt y hyt hlt

/-- Structural list loop for `d > 1` candidate lists (purely structural on `dep` and `xs`). -/
def verifyList (N d : ℕ) (wt : List (List ℕ)) :
    ℕ → List ℕ → List ℕ → List Char → Option (List Char)
  | 0, l, xs, st =>
    loopSuffixes (fun x _ s =>
      match readPair s with
      | some (wid, s1) => if wid != 0 && checkW N wt (x :: l) wid then some s1 else none
      | _ => none) xs st
  | dep + 1, l, xs, st =>
    loopSuffixes (fun x rest s =>
      let l' := x :: l
      match readPair s with
      | some (0, s1) =>
        let xs' := rest.filter fun y => d ≤ Nat.gcd (y - x) N
        verifyList N d wt dep l' xs' s1
      | some (wid, s1) => if checkW N wt l' wid then some s1 else none
      | _ => none) xs st

theorem verifyList_zero_sound {N d : ℕ} {wt : List (List ℕ)} {l : List ℕ} :
    ∀ xs st st', verifyList N d wt 0 l xs st = some st' →
      ∀ x ∈ xs, Inv N (x :: l) := by
  intro xs st st' h x hx
  dsimp [verifyList] at h
  obtain ⟨_, _, _, hinv⟩ := loopSuffixes_sound (P := fun y _ => Inv N (y :: l)) (by
    intro y _ s s1 hstep
    cases hr : readPair s with
    | none => simp [hr] at hstep
    | some p =>
      rcases p with ⟨wid, s2⟩
      simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hstep
      split_ifs at hstep with hchk
      exact checkW_sound hchk.2) xs st st' h x hx
  exact hinv

theorem verifyList_succ_sound {N d dep : ℕ} {wt : List (List ℕ)} {l : List ℕ} :
    ∀ xs st st', xs.Pairwise (· < ·) →
      verifyList N d wt (dep + 1) l xs st = some st' →
      ∀ a ∈ xs, Inv N (a :: l) ∨
        ∃ rest s1 s2, rest.Pairwise (· < ·) ∧
          (∀ y ∈ xs, a < y → d ≤ Nat.gcd (y - a) N → y ∈ rest) ∧
          verifyList N d wt dep (a :: l) rest s1 = some s2 := by
  intro xs st st' hpw h a ha
  dsimp [verifyList] at h
  obtain ⟨tail, _, hpw_imp, hPa⟩ := loopSuffixes_sound (P := fun y rest =>
      Inv N (y :: l) ∨
        ∃ s1 s2, verifyList N d wt dep (y :: l) (rest.filter fun z => d ≤ Nat.gcd (z - y) N) s1 = some s2) (by
    intro y rest s s' hstep
    cases hr : readPair s with
    | none => simp [hr] at hstep
    | some p =>
      rcases p with ⟨wid, s1⟩
      rw [hr] at hstep
      cases wid with
      | zero => exact Or.inr ⟨s1, s', hstep⟩
      | succ wid' =>
        simp only at hstep
        split_ifs at hstep with hchk
        exact Or.inl (checkW_sound hchk)) xs st st' h a ha
  obtain ⟨hpw_tail, hgt⟩ := hpw_imp hpw
  rcases hPa with hinv | ⟨s1, s2, hv⟩
  · exact Or.inl hinv
  · refine Or.inr ⟨tail.filter (fun z => d ≤ Nat.gcd (z - a) N), s1, s2, hpw_tail.filter _, ?_, hv⟩
    intro y hy hlt hgcd
    exact List.mem_filter.mpr ⟨hgt y hy hlt, decide_eq_true hgcd⟩

/-- Sorted candidate list for a divisor `d > 1` of `N`. -/
def candsDiv (N d : ℕ) : List ℕ :=
  (List.range N).filter fun x =>
    0 < x && x != d && d ≤ Nat.gcd x N &&
      d ≤ Nat.gcd (if d ≤ x then x - d else d - x) N

/-- Verify all divisors `d > 1` dividing `N` in one certificate stream. -/
def verifyAllDivs (N : ℕ) (wt : List (List ℕ)) : List ℕ → List Char → Option (List Char)
  | [], st => some st
  | d :: ds, st =>
    let cs := candsDiv N d
    if cs.length < 4 then verifyAllDivs N wt ds st
    else
      match readPair st with
      | some (0, s1) =>
        match verifyList N d wt 3 [d] cs s1 with
        | some s2 => verifyAllDivs N wt ds s2
        | none => none
      | _ => none

def divsGt1 (N : ℕ) : List ℕ :=
  (List.range N).filter fun d => 1 < d && N % d == 0

/-- Top-level `d > 1` certificate checker covering all divisors `1 < d < N` of `N`. -/
def checkCertDivs (N : ℕ) (wt : List (List ℕ)) (s : String) : Bool :=
  match verifyAllDivs N wt (divsGt1 N) s.toList with
  | some [] => true
  | _ => false

theorem verifyAllDivs_sound {N : ℕ} {wt : List (List ℕ)} :
    ∀ ds st st', verifyAllDivs N wt ds st = some st' →
      ∀ d ∈ ds, (candsDiv N d).length < 4 ∨
        ∃ s1 s2, verifyList N d wt 3 [d] (candsDiv N d) s1 = some s2 := by
  intro ds
  induction ds with
  | nil => intro _ _ _ d hd; cases hd
  | cons d rest ih =>
    intro st st' h d' hd'
    dsimp [verifyAllDivs] at h
    split_ifs at h with hlt
    · rcases List.mem_cons.mp hd' with rfl | hmem
      · exact Or.inl hlt
      · exact ih st st' h d' hmem
    · cases hr : readPair st with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨w0, s1⟩
        rw [hr] at h
        cases w0 with
        | succ _ => simp at h
        | zero =>
          simp only at h
          cases hv : verifyList N d wt 3 [d] (candsDiv N d) s1 with
          | none => simp [hv] at h
          | some s2 =>
            rw [hv] at h; simp only at h
            rcases List.mem_cons.mp hd' with rfl | hmem
            · exact Or.inr ⟨s1, s2, hv⟩
            · exact ih s2 st' h d' hmem

theorem checkCertDivs_sound {N : ℕ} {wt : List (List ℕ)} {s : String}
    (hc : checkCertDivs N wt s = true)
    {d b2 b3 b4 b5 : ℕ} (hd1 : 1 < d) (hdN : d < N) (hddvd : d ∣ N)
    (hb2_pos : 0 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5) (hb5_lt : b5 < N)
    (h2d : b2 ≠ d) (h3d : b3 ≠ d) (h4d : b4 ≠ d) (h5d : b5 ≠ d)
    (hg2 : d ≤ Nat.gcd b2 N) (hg3 : d ≤ Nat.gcd b3 N) (hg4 : d ≤ Nat.gcd b4 N) (hg5 : d ≤ Nat.gcd b5 N)
    (hgd2 : d ≤ Nat.gcd (if d ≤ b2 then b2 - d else d - b2) N)
    (hgd3 : d ≤ Nat.gcd (if d ≤ b3 then b3 - d else d - b3) N)
    (hgd4 : d ≤ Nat.gcd (if d ≤ b4 then b4 - d else d - b4) N)
    (hgd5 : d ≤ Nat.gcd (if d ≤ b5 then b5 - d else d - b5) N)
    (hg23 : d ≤ Nat.gcd (b3 - b2) N) (hg24 : d ≤ Nat.gcd (b4 - b2) N) (hg25 : d ≤ Nat.gcd (b5 - b2) N)
    (hg34 : d ≤ Nat.gcd (b4 - b3) N) (hg35 : d ≤ Nat.gcd (b5 - b3) N) (hg45 : d ≤ Nat.gcd (b5 - b4) N) :
    Inv N [b5, b4, b3, b2, d] := by
  dsimp [checkCertDivs] at hc
  cases hv_all : verifyAllDivs N wt (divsGt1 N) s.toList with
  | none => simp [hv_all] at hc
  | some rem =>
    have hd_mem : d ∈ divsGt1 N := by
      simp [divsGt1, List.mem_filter, List.mem_range, hdN, hd1, Nat.mod_eq_zero_of_dvd hddvd]
    have hmem_cands : ∀ x, 0 < x → x < N → x ≠ d → d ≤ Nat.gcd x N →
        d ≤ Nat.gcd (if d ≤ x then x - d else d - x) N → x ∈ candsDiv N d := by
      intro x hx0 hxN hxd hgx hgxd
      simp [candsDiv, List.mem_filter, List.mem_range, hx0, hxN, hxd, hgx, hgxd]
    have hb2_in : b2 ∈ candsDiv N d := hmem_cands b2 hb2_pos (by omega) h2d hg2 hgd2
    have hb3_in : b3 ∈ candsDiv N d := hmem_cands b3 (by omega) (by omega) h3d hg3 hgd3
    have hb4_in : b4 ∈ candsDiv N d := hmem_cands b4 (by omega) (by omega) h4d hg4 hgd4
    have hb5_in : b5 ∈ candsDiv N d := hmem_cands b5 (by omega) hb5_lt h5d hg5 hgd5
    have hpw0 : (candsDiv N d).Pairwise (· < ·) := (List.pairwise_lt_range).filter _
    rcases verifyAllDivs_sound (divsGt1 N) s.toList rem hv_all d hd_mem with hlen4 | ⟨s1, s2, hv3⟩
    · exfalso
      have hnodup : (candsDiv N d).Nodup := hpw0.imp (fun {a b} h => ne_of_lt h)
      have hsub4 : ({b2, b3, b4, b5} : Finset ℕ) ⊆ (candsDiv N d).toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard4 : ({b2, b3, b4, b5} : Finset ℕ).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt h45]
        · simp [ne_of_lt h34, ne_of_lt (lt_trans h34 h45)]
        · simp [ne_of_lt h23, ne_of_lt (lt_trans h23 h34), ne_of_lt (lt_trans (lt_trans h23 h34) h45)]
      have hle := Finset.card_le_card hsub4
      rw [hcard4, List.toFinset_card_of_nodup hnodup] at hle
      omega
    · rcases verifyList_succ_sound (candsDiv N d) s1 s2 hpw0 hv3 b2 hb2_in with
        hinv | ⟨r2, s3, s4, hpw2, hsub2, hv2⟩
      · exact ((hinv.cons b3).cons b4).cons b5
      have hb3_r2 : b3 ∈ r2 := hsub2 b3 hb3_in h23 hg23
      have hb4_r2 : b4 ∈ r2 := hsub2 b4 hb4_in (lt_trans h23 h34) hg24
      have hb5_r2 : b5 ∈ r2 := hsub2 b5 hb5_in (lt_trans (lt_trans h23 h34) h45) hg25
      rcases verifyList_succ_sound r2 s3 s4 hpw2 hv2 b3 hb3_r2 with
        hinv | ⟨r3, s5, s6, hpw3, hsub3, hv1⟩
      · exact (hinv.cons b4).cons b5
      have hb4_r3 : b4 ∈ r3 := hsub3 b4 hb4_r2 h34 hg34
      have hb5_r3 : b5 ∈ r3 := hsub3 b5 hb5_r2 (lt_trans h34 h45) hg35
      rcases verifyList_succ_sound r3 s5 s6 hpw3 hv1 b4 hb4_r3 with
        hinv | ⟨r4, s7, s8, _, hsub4, hv0⟩
      · exact hinv.cons b5
      have hb5_r4 : b5 ∈ r4 := hsub4 b5 hb5_r3 h45 hg45
      exact verifyList_zero_sound r4 s7 s8 hv0 b5 hb5_r4

/-- **Master Soundness Theorem for `n = 6` Pure-Kernel Certificates**:
If `hunit` holds for `N > 0` and both `checkCertD1 N wt s1 = true` and
`checkCertDivs N wt s2 = true`, then no 6-subset of `ZMod N` is valid. -/
theorem not_isValidMod_six_of_cert {N : ℕ} (hN : 0 < N)
    (hunit : ∀ x : ZMod N, ∃ u : ZMod N, Nat.gcd u.val N = 1 ∧ u * x = ((Nat.gcd x.val N : ℕ) : ZMod N))
    (wt : List (List ℕ)) (s1 s2 : String)
    (hc1 : checkCertD1 N wt s1 = true) (hc2 : checkCertDivs N wt s2 = true)
    (A : Finset (ZMod N)) (hcard : #A = 6) : ¬ IsValidMod A := by
  intro hval
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  rcases exists_normal_form_six hN hunit A hcard hval with
    ⟨b2, b3, b4, b5, h2, h23, h34, h45, h5, hg⟩ |
    ⟨d, b2, b3, b4, b5, hd1, hdN, hddvd, hb2_pos, h23, h34, h45, hb5_lt,
      h2d, h3d, h4d, h5d, hg2, hg3, hg4, hg5, hgd2, hgd3, hgd4, hgd5,
      hg23, hg24, hg25, hg34, hg35, hg45, hg⟩
  · exact not_validTuple_of_inv_five (checkCertD1_sound hc1 h2 h23 h34 h45 h5) (by simpa using hg)
  · exact not_validTuple_of_inv_five
      (checkCertDivs_sound hc2 hd1 hdN hddvd hb2_pos h23 h34 h45 hb5_lt
        h2d h3d h4d h5d hg2 hg3 hg4 hg5 hgd2 hgd3 hgd4 hgd5
        hg23 hg24 hg25 hg34 hg35 hg45) hg

end MinModulusGap.N6Core
