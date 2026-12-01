import MinModulusGap
import MinModulusGapN6Core

/-!
# Pure-Kernel Certificate Verifiers for `G44 = ZMod 2 × ZMod 2 × ZMod 11` and `G45 = ZMod 3 × ZMod 3 × ZMod 5`

This module provides the symmetry reductions and pure-kernel (`decide +kernel`, zero `native_decide`)
soundness proofs for refuting valid 6-tuples in the only two non-cyclic finite abelian groups
of order in `[42, 47]`:
- `G44 = ZMod 2 × ZMod 2 × ZMod 11` (order 44, assuming no order-2 differences),
- `G45 = ZMod 3 × ZMod 3 × ZMod 5` (order 45, odd order).
-/

open Finset

namespace MinModulusGap.T6Core

open MinModulusGap.N5 (validTuple_comp_perm)
open MinModulusGap.N6Core (validTuple_add_const dec64 readPair loopRange loopRange_sound
  loopSuffixes loopSuffixes_sound)

abbrev G44 := ZMod 2 × ZMod 2 × ZMod 11
abbrev G45 := ZMod 3 × ZMod 3 × ZMod 5

/-! ### Section 1: Generic Hereditary Invalidity (`InvG`) -/

def sumList {G : Type*} [AddCommGroup G] (dec : ℕ → G) : List ℕ → G
  | [] => 0
  | x :: xs => dec x + sumList dec xs

def sumSmul {G : Type*} [AddCommGroup G] (dec : ℕ → G) : List ℕ → List ℕ → G
  | k :: ks, x :: xs => k • dec x + sumSmul dec ks xs
  | _, _ => 0

def InvG {G : Type*} [AddCommGroup G] (dec : ℕ → G) (l : List ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length = l.length ∧ ks.sum ≤ l.length + 1 ∧ (∃ k ∈ ks, k ≠ 1) ∧
    sumSmul dec ks l = sumList dec l

theorem InvG.cons {G : Type*} [AddCommGroup G] {dec : ℕ → G} {l : List ℕ}
    (y : ℕ) (h : InvG dec l) : InvG dec (y :: l) := by
  obtain ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, heq⟩ := h
  refine ⟨1 :: ks, by simp [hlen], by simp; omega, ⟨k, List.mem_cons_of_mem _ hk, hk1⟩, ?_⟩
  simp [sumSmul, sumList, heq]

theorem not_validTuple_of_invG_five {G : Type*} [AddCommGroup G] {dec : ℕ → G}
    {b1 b2 b3 b4 b5 : ℕ} (hinv : InvG dec [b5, b4, b3, b2, b1]) :
    ¬ ValidTuple (![(0 : G), dec b1, dec b2, dec b3, dec b4, dec b5]) := by
  intro hg
  obtain ⟨ks, hlen, hsum, ⟨k, hkmem, hk1⟩, heq⟩ := hinv
  obtain ⟨c5, c4, c3, c2, c1, rfl⟩ : ∃ c5 c4 c3 c2 c1, ks = [c5, c4, c3, c2, c1] := by
    match ks, hlen with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [sumSmul, sumList, add_zero] at heq
  let K : Fin 6 → ℕ := ![6 - (c1 + c2 + c3 + c4 + c5), c1, c2, c3, c4, c5]
  have hKsum : ∑ i, K i = 6 := by
    rw [Fin.sum_univ_six]
    dsimp [K]
    omega
  have hKval : ∑ i, K i • (![(0 : G), dec b1, dec b2, dec b3, dec b4, dec b5]) i =
      ∑ i, (![(0 : G), dec b1, dec b2, dec b3, dec b4, dec b5]) i := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six]
    dsimp [K]
    simp only [smul_zero, zero_add]
    have h1 : c1 • dec b1 + c2 • dec b2 + c3 • dec b3 + c4 • dec b4 + c5 • dec b5 =
        c5 • dec b5 + (c4 • dec b4 + (c3 • dec b3 + (c2 • dec b2 + c1 • dec b1))) := by abel
    have h2 : dec b1 + dec b2 + dec b3 + dec b4 + dec b5 =
        dec b5 + (dec b4 + (dec b3 + (dec b2 + dec b1))) := by abel
    rw [h1, h2, heq]
  have hall := hg K hKsum hKval
  have e1 : c1 = 1 := hall 1
  have e2 : c2 = 1 := hall 2
  have e3 : c3 = 1 := hall 3
  have e4 : c4 = 1 := hall 4
  have e5 : c5 = 1 := hall 5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### Section 2: Encoding, Witness Checking, and Normal Form for `G44` -/

def decode44 (x : ℕ) : G44 :=
  (((x / 22 : ℕ) : ZMod 2), (((x / 11) % 2 : ℕ) : ZMod 2), ((x % 11 : ℕ) : ZMod 11))

def encode44 (p : G44) : ℕ :=
  p.1.val * 22 + p.2.1.val * 11 + p.2.2.val

lemma decode44_encode44 (p : G44) : decode44 (encode44 p) = p := by
  rcases p with ⟨a, b, c⟩
  have ha : a.val < 2 := a.val_lt
  have hb : b.val < 2 := b.val_lt
  have hc : c.val < 11 := c.val_lt
  apply Prod.ext
  · dsimp [decode44, encode44]
    have h1 : (a.val * 22 + b.val * 11 + c.val) / 22 = a.val := by omega
    rw [h1, ZMod.natCast_zmod_val]
  · apply Prod.ext
    · dsimp [decode44, encode44]
      have h2 : (a.val * 22 + b.val * 11 + c.val) / 11 % 2 = b.val := by omega
      rw [h2, ZMod.natCast_zmod_val]
    · dsimp [decode44, encode44]
      have h3 : (a.val * 22 + b.val * 11 + c.val) % 11 = c.val := by omega
      rw [h3, ZMod.natCast_zmod_val]

def dotF (f : ℕ → ℕ) : List ℕ → List ℕ → ℕ
  | k :: ks, x :: xs => k * f x + dotF f ks xs
  | _, _ => 0

def sumF (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => f x + sumF f xs

private lemma sumSmul_decode44 (ks l : List ℕ) :
    sumSmul decode44 ks l =
      (((dotF (fun x => x / 22) ks l : ℕ) : ZMod 2),
       ((dotF (fun x => (x / 11) % 2) ks l : ℕ) : ZMod 2),
       ((dotF (fun x => x % 11) ks l : ℕ) : ZMod 11)) := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [sumSmul, dotF, ih xs, decode44, Prod.smul_mk, Prod.mk_add_mk,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]

private lemma sumList_decode44 (l : List ℕ) :
    sumList decode44 l =
      (((sumF (fun x => x / 22) l : ℕ) : ZMod 2),
       ((sumF (fun x => (x / 11) % 2) l : ℕ) : ZMod 2),
       ((sumF (fun x => x % 11) l : ℕ) : ZMod 11)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, sumF, ih, decode44, Prod.mk_add_mk, Nat.cast_add]

def checkW44 (wt : List (List ℕ)) (l : List ℕ) (wid : ℕ) : Bool :=
  let ks := wt.getD wid []
  ks.length == l.length && ks.sum ≤ l.length + 1 &&
  match ks with
  | k :: _ =>
    k != 1 &&
    dotF (fun x => x / 22) ks l % 2 == sumF (fun x => x / 22) l % 2 &&
    dotF (fun x => (x / 11) % 2) ks l % 2 == sumF (fun x => (x / 11) % 2) l % 2 &&
    dotF (fun x => x % 11) ks l % 11 == sumF (fun x => x % 11) l % 11
  | [] => false

theorem checkW44_sound {wt : List (List ℕ)} {l : List ℕ} {wid : ℕ}
    (h : checkW44 wt l wid = true) : InvG decode44 l := by
  dsimp [checkW44] at h
  generalize hks : wt.getD wid [] = ks at h
  cases ks with
  | nil => simp at h
  | cons k rest =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hlen, hsum⟩, ⟨⟨⟨hk1, h1⟩, h2⟩, h3⟩⟩ := h
    refine ⟨k :: rest, hlen, hsum, ⟨k, List.mem_cons_self, hk1⟩, ?_⟩
    rw [sumSmul_decode44, sumList_decode44]
    refine Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1)
      (Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2)
        ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h3))

private lemma exists_addEquiv_zmod2_sq (p : ZMod 2 × ZMod 2) :
    ∃ e : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2), e p = (0, 0) ∨ e p = (0, 1) := by
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · exact ⟨AddEquiv.refl _, Or.inl rfl⟩
  · exact ⟨AddEquiv.refl _, Or.inr rfl⟩
  · let e : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
      { toFun := fun q => (q.2, q.1), invFun := fun q => (q.2, q.1),
        left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl,
        map_add' := fun ⟨_, _⟩ ⟨_, _⟩ => rfl }
    exact ⟨e, Or.inr rfl⟩
  · let e : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2) :=
      { toFun := fun q => (q.1 + q.2, q.2), invFun := fun q => (q.1 + q.2, q.2),
        left_inv := fun ⟨x, y⟩ => by ext <;> simp [add_assoc, CharTwo.add_self_eq_zero],
        right_inv := fun ⟨x, y⟩ => by ext <;> simp [add_assoc, CharTwo.add_self_eq_zero],
        map_add' := fun ⟨x1, y1⟩ ⟨x2, y2⟩ => by ext <;> dsimp <;> ring }
    exact ⟨e, Or.inr (by change (1 + 1, 1) = (0, 1); decide)⟩

/-- Normal form for a valid 6-tuple in `G44` with no order-2 differences:
up to translation and `Aut(G44)`, `g 0 = 0`, `g 1 = decode44 1` or `decode44 12`,
and the remaining 4 elements have strictly increasing `ZMod 11` coordinates `2 ≤ c2 < c3 < c4 < c5 ≤ 10`. -/
theorem exists_normal_form_G44 (g : Fin 6 → G44) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin 6, i ≠ j → 2 • (g i - g j) ≠ 0) :
    ∃ (b1 : ℕ), (b1 = 1 ∨ b1 = 12) ∧
    ∃ (v2 v3 v4 v5 c2 c3 c4 c5 : ℕ),
      v2 < 4 ∧ v3 < 4 ∧ v4 < 4 ∧ v5 < 4 ∧
      2 ≤ c2 ∧ c2 < c3 ∧ c3 < c4 ∧ c4 < c5 ∧ c5 < 11 ∧
      ValidTuple (![(0 : G44), decode44 b1, decode44 (v2 * 11 + c2),
        decode44 (v3 * 11 + c3), decode44 (v4 * 11 + c4), decode44 (v5 * 11 + c5)]) := by
  classical
  -- Step 1: Translate by `-g 0` so `g1 0 = 0`.
  let g1 : Fin 6 → G44 := fun i => g i + (-g 0)
  have hg1 : ValidTuple g1 := validTuple_add_const hg (-g 0)
  have hg1_0 : g1 0 = 0 := by simp [g1]
  have h11_inj : Function.Injective (fun i : Fin 6 => (g1 i).2.2) := by
    intro i j hij
    by_contra hne
    apply hno2 i j hne
    have hdiff : g i - g j = g1 i - g1 j := by dsimp [g1]; abel
    rw [hdiff]
    apply Prod.ext
    · change 2 • ((g1 i).1 - (g1 j).1) = (0 : ZMod 2)
      rw [two_smul]; exact CharTwo.add_self_eq_zero _
    · apply Prod.ext
      · change 2 • ((g1 i).2.1 - (g1 j).2.1) = (0 : ZMod 2)
        rw [two_smul]; exact CharTwo.add_self_eq_zero _
      · change 2 • ((g1 i).2.2 - (g1 j).2.2) = (0 : ZMod 11)
        dsimp at hij; rw [hij, sub_self, smul_zero]
  -- Step 2: Scale `ZMod 11` by `((g1 1).2.2)⁻¹` so `(g2 1).2.2 = 1`, and normalize `(ZMod 2)^2`.
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hc1_ne : (g1 1).2.2 ≠ 0 := by
    intro h0
    have heq : (g1 1).2.2 = (g1 0).2.2 := by rw [h0, hg1_0]; rfl
    exact (by decide : (1 : Fin 6) ≠ 0) (h11_inj heq)
  let u : ZMod 11 := ((g1 1).2.2)⁻¹
  have hu_mul : u * (g1 1).2.2 = 1 := inv_mul_cancel₀ hc1_ne
  have hu_ne : u ≠ 0 := inv_ne_zero hc1_ne
  obtain ⟨e2, he2⟩ := exists_addEquiv_zmod2_sq ((g1 1).1, (g1 1).2.1)
  let e11 : ZMod 11 ≃+ ZMod 11 :=
    { toFun := fun c => u * c
      invFun := fun c => (g1 1).2.2 * c
      left_inv := fun c => by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc1_ne, one_mul]
      right_inv := fun c => by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc1_ne, one_mul]
      map_add' := fun c1 c2 => mul_add u c1 c2 }
  let eG : G44 ≃+ G44 :=
    AddEquiv.prodAssoc.symm.trans ((e2.prodCongr e11).trans AddEquiv.prodAssoc)
  let g2 : Fin 6 → G44 := fun i => eG (g1 i)
  have hg2 : ValidTuple g2 := validTuple_comp_addEquiv eG hg1
  have hg2_0 : g2 0 = 0 := by dsimp [g2]; rw [hg1_0, map_zero]
  have hg2_11_inj : Function.Injective (fun i : Fin 6 => (g2 i).2.2) := by
    intro i j hij
    exact h11_inj (mul_left_cancel₀ hu_ne hij)
  have hg2_1_c : (g2 1).2.2 = 1 := hu_mul
  have hb1 : g2 1 = decode44 1 ∨ g2 1 = decode44 12 := by
    rcases he2 with h00 | h01
    · left
      change ((e2 ((g1 1).1, (g1 1).2.1)).1, (e2 ((g1 1).1, (g1 1).2.1)).2, u * (g1 1).2.2) = (0, 0, 1)
      rw [h00, hu_mul]
    · right
      change ((e2 ((g1 1).1, (g1 1).2.1)).1, (e2 ((g1 1).1, (g1 1).2.1)).2, u * (g1 1).2.2) = (0, 1, 1)
      rw [h01, hu_mul]
  -- Step 3: Sort `g2 2, g2 3, g2 4, g2 5` by their distinct `ZMod 11` coordinates.
  let idx4 : Fin 4 → Fin 6 := ![2, 3, 4, 5]
  let σ4 : Equiv.Perm (Fin 4) := Tuple.sort (fun k => (g2 (idx4 k)).2.2.val)
  let r : Fin 4 → G44 := fun k => g2 (idx4 (σ4 k))
  let c : Fin 4 → ℕ := fun k => (r k).2.2.val
  let v : Fin 4 → ℕ := fun k => (r k).1.val * 2 + (r k).2.1.val
  have hc_mono : Monotone c := Tuple.monotone_sort (fun k => (g2 (idx4 k)).2.2.val)
  have hc_inj : Function.Injective c := by
    intro a b h
    have h1 := hg2_11_inj (ZMod.val_injective 11 h)
    have h2 : idx4 (σ4 a) = idx4 (σ4 b) := h1
    have hidx_inj : Function.Injective idx4 := by decide
    exact σ4.injective (hidx_inj h2)
  have hc_sm : StrictMono c := hc_mono.strictMono_of_injective hc_inj
  have hc_ge2 : ∀ k : Fin 4, 2 ≤ c k := by
    intro k
    have hne0 : c k ≠ 0 := by
      intro h0
      have h1 : (r k).2.2 = (g2 0).2.2 := by
        rw [hg2_0]; exact (ZMod.val_eq_zero _).mp h0
      have h2 := hg2_11_inj h1
      have : idx4 (σ4 k) ≠ 0 := by generalize σ4 k = t; fin_cases t <;> decide
      exact this h2
    have hne1 : c k ≠ 1 := by
      intro h1
      have h2 : (r k).2.2 = (g2 1).2.2 := by
        rw [hg2_1_c]; exact ZMod.val_injective 11 (by rw [ZMod.val_one]; exact h1)
      have h3 := hg2_11_inj h2
      have : idx4 (σ4 k) ≠ 1 := by generalize σ4 k = t; fin_cases t <;> decide
      exact this h3
    omega
  have hv_lt4 : ∀ k : Fin 4, v k < 4 := by
    intro k
    have h1 : (r k).1.val < 2 := (r k).1.val_lt
    have h2 : (r k).2.1.val < 2 := (r k).2.1.val_lt
    dsimp [v]; omega
  have hr_dec : ∀ k : Fin 4, decode44 (v k * 11 + c k) = r k := by
    intro k
    have h1 : v k * 11 + c k = encode44 (r k) := by dsimp [v, c, encode44]; ring
    rw [h1, decode44_encode44]
  let toIdx : Fin 6 → Fin 6 := ![0, 1, idx4 (σ4 0), idx4 (σ4 1), idx4 (σ4 2), idx4 (σ4 3)]
  have htoIdx_inj : Function.Injective toIdx := by
    have hne0 : ∀ k : Fin 4, idx4 (σ4 k) ≠ 0 := fun k => by generalize σ4 k = t; fin_cases t <;> decide
    have hne1 : ∀ k : Fin 4, idx4 (σ4 k) ≠ 1 := fun k => by generalize σ4 k = t; fin_cases t <;> decide
    have hidx_inj : Function.Injective (fun k : Fin 4 => idx4 (σ4 k)) := by
      intro a b h; exact σ4.injective ((by decide : Function.Injective idx4) h)
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [toIdx] at hab ⊢ <;>
      first | rfl | exact absurd hab (by decide) | exact absurd hab (hne0 _).symm | exact absurd hab (hne0 _) |
        exact absurd hab (hne1 _).symm | exact absurd hab (hne1 _) |
        (have := hidx_inj hab; simp at this)
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective toIdx
    ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨htoIdx_inj, rfl⟩)
  have hg_std := validTuple_comp_perm hg2 τ
  rcases hb1 with hb1_eq | hb1_eq
  · refine ⟨1, Or.inl rfl, v 0, v 1, v 2, v 3, c 0, c 1, c 2, c 3,
      hv_lt4 0, hv_lt4 1, hv_lt4 2, hv_lt4 3,
      hc_ge2 0, hc_sm (by decide), hc_sm (by decide), hc_sm (by decide), (r 3).2.2.val_lt, ?_⟩
    have heq : g2 ∘ τ = ![(0 : G44), decode44 1, decode44 (v 0 * 11 + c 0),
        decode44 (v 1 * 11 + c 1), decode44 (v 2 * 11 + c 2), decode44 (v 3 * 11 + c 3)] := by
      funext j; fin_cases j
      · simp [τ, toIdx, hg2_0]
      · simp [τ, toIdx, hb1_eq]
      · simpa [τ, toIdx, r] using (hr_dec 0).symm
      · simpa [τ, toIdx, r] using (hr_dec 1).symm
      · simpa [τ, toIdx, r] using (hr_dec 2).symm
      · simpa [τ, toIdx, r] using (hr_dec 3).symm
    rwa [heq] at hg_std
  · refine ⟨12, Or.inr rfl, v 0, v 1, v 2, v 3, c 0, c 1, c 2, c 3,
      hv_lt4 0, hv_lt4 1, hv_lt4 2, hv_lt4 3,
      hc_ge2 0, hc_sm (by decide), hc_sm (by decide), hc_sm (by decide), (r 3).2.2.val_lt, ?_⟩
    have heq : g2 ∘ τ = ![(0 : G44), decode44 12, decode44 (v 0 * 11 + c 0),
        decode44 (v 1 * 11 + c 1), decode44 (v 2 * 11 + c 2), decode44 (v 3 * 11 + c 3)] := by
      funext j; fin_cases j
      · simp [τ, toIdx, hg2_0]
      · simp [τ, toIdx, hb1_eq]
      · simpa [τ, toIdx, r] using (hr_dec 0).symm
      · simpa [τ, toIdx, r] using (hr_dec 1).symm
      · simpa [τ, toIdx, r] using (hr_dec 2).symm
      · simpa [τ, toIdx, r] using (hr_dec 3).symm
    rwa [heq] at hg_std

/-- Pure-kernel certificate verifier for `G44`. -/
def verify44 (wt : List (List ℕ)) :
    ℕ → List ℕ → ℕ → List Char → Option (List Char)
  | 0, l, c_lo, st =>
    if 11 ≤ c_lo then some st
    else loopRange (fun c s =>
      loopRange (fun v s' =>
        match readPair s' with
        | some (wid, s1) => if wid != 0 && checkW44 wt ((v * 11 + c) :: l) wid then some s1 else none
        | _ => none) 4 0 s) (11 - c_lo) c_lo st
  | d + 1, l, c_lo, st =>
    if 11 - (d + 1) ≤ c_lo then some st
    else loopRange (fun c s =>
      loopRange (fun v s' =>
        let l' := (v * 11 + c) :: l
        match readPair s' with
        | some (0, s1) => verify44 wt d l' (c + 1) s1
        | some (wid, s1) => if checkW44 wt l' wid then some s1 else none
        | _ => none) 4 0 s) (11 - (d + 1) - c_lo) c_lo st

def checkCert44 (wt : List (List ℕ)) (b1 : ℕ) (s : String) : Bool :=
  match readPair s.toList with
  | some (0, rest) =>
    match verify44 wt 3 [b1] 2 rest with
    | some [] => true
    | _ => false
  | _ => false

theorem verify44_zero_sound {wt : List (List ℕ)} {l : List ℕ} {c_lo : ℕ} {st st' : List Char}
    (h : verify44 wt 0 l c_lo st = some st')
    {v c : ℕ} (hv : v < 4) (hlo : c_lo ≤ c) (hhi : c < 11) :
    InvG decode44 ((v * 11 + c) :: l) := by
  dsimp [verify44] at h
  rw [ite_eq_right_iff.mpr (fun hge => absurd hge (by omega))] at h
  have hc := loopRange_sound (P := fun c' =>
      ∀ v' < 4, InvG decode44 ((v' * 11 + c') :: l)) (by
    intro c' s s1 hstep v' hv'
    refine loopRange_sound (P := fun v'' => InvG decode44 ((v'' * 11 + c') :: l)) ?_ 4 0 s s1 hstep v' (by omega) (by omega)
    intro v'' s2 s3 hst
    cases hr : readPair s2 with
    | none => simp [hr] at hst
    | some p =>
      rcases p with ⟨wid, s4⟩
      simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hst
      split_ifs at hst with hchk
      exact checkW44_sound hchk.2) (11 - c_lo) c_lo st st' h c hlo (by omega)
  exact hc v hv

theorem verify44_succ_sound {wt : List (List ℕ)} {d : ℕ} {l : List ℕ} {c_lo : ℕ} {st st' : List Char}
    (h : verify44 wt (d + 1) l c_lo st = some st')
    {v c : ℕ} (hv : v < 4) (hlo : c_lo ≤ c) (hhi : c < 11 - (d + 1)) :
    InvG decode44 ((v * 11 + c) :: l) ∨
      ∃ s1 s2, verify44 wt d ((v * 11 + c) :: l) (c + 1) s1 = some s2 := by
  dsimp [verify44] at h
  rw [ite_eq_right_iff.mpr (fun hge => absurd hge (by omega))] at h
  have hc := loopRange_sound (P := fun c' =>
      ∀ v' < 4, InvG decode44 ((v' * 11 + c') :: l) ∨
        ∃ s1 s2, verify44 wt d ((v' * 11 + c') :: l) (c' + 1) s1 = some s2) (by
    intro c' s s1 hstep v' hv'
    refine loopRange_sound (P := fun v'' =>
        InvG decode44 ((v'' * 11 + c') :: l) ∨
          ∃ s1 s2, verify44 wt d ((v'' * 11 + c') :: l) (c' + 1) s1 = some s2)
      ?_ 4 0 s s1 hstep v' (by omega) (by omega)
    intro v'' s2 s3 hst
    cases hr : readPair s2 with
    | none => simp [hr] at hst
    | some p =>
      rcases p with ⟨wid, s4⟩
      rw [hr] at hst
      cases wid with
      | zero => exact Or.inr ⟨s4, s3, hst⟩
      | succ wid' =>
        simp only at hst
        split_ifs at hst with hchk
        exact Or.inl (checkW44_sound hchk)) (11 - (d + 1) - c_lo) c_lo st st' h c hlo (by omega)
  exact hc v hv

theorem checkCert44_sound {wt : List (List ℕ)} {b1 : ℕ} {s : String}
    (hc : checkCert44 wt b1 s = true)
    {v2 v3 v4 v5 c2 c3 c4 c5 : ℕ}
    (hv2 : v2 < 4) (hv3 : v3 < 4) (hv4 : v4 < 4) (hv5 : v5 < 4)
    (hc2 : 2 ≤ c2) (h23 : c2 < c3) (h34 : c3 < c4) (h45 : c4 < c5) (hc5 : c5 < 11) :
    InvG decode44 [v5 * 11 + c5, v4 * 11 + c4, v3 * 11 + c3, v2 * 11 + c2, b1] := by
  dsimp [checkCert44] at hc
  cases hr : readPair s.toList with
  | none => simp [hr] at hc
  | some p =>
    rcases p with ⟨w0, rest⟩
    rw [hr] at hc
    cases w0 with
    | succ _ => simp at hc
    | zero =>
      cases hv : verify44 wt 3 [b1] 2 rest with
      | none => simp [hv] at hc
      | some rem =>
        rcases verify44_succ_sound hv (v := v2) (c := c2) hv2 hc2 (by omega) with hinv | ⟨s1, s2, hv2'⟩
        · exact ((hinv.cons _).cons _).cons _
        rcases verify44_succ_sound hv2' (v := v3) (c := c3) hv3 (by omega) (by omega) with hinv | ⟨s3, s4, hv1'⟩
        · exact (hinv.cons _).cons _
        rcases verify44_succ_sound hv1' (v := v4) (c := c4) hv4 (by omega) (by omega) with hinv | ⟨s5, s6, hv0'⟩
        · exact hinv.cons _
        exact verify44_zero_sound hv0' (v := v5) (c := c5) hv5 (by omega) hc5

theorem not_validTuple_G44_of_cert (wt : List (List ℕ)) (s0 s1 : String)
    (hc0 : checkCert44 wt 1 s0 = true) (hc1 : checkCert44 wt 12 s1 = true)
    (g : Fin 6 → G44) (hg : ValidTuple g)
    (hno2 : ∀ i j : Fin 6, i ≠ j → 2 • (g i - g j) ≠ 0) : False := by
  obtain ⟨b1, hb1, v2, v3, v4, v5, c2, c3, c4, c5,
    hv2, hv3, hv4, hv5, hc2, h23, h34, h45, hc5, hg_std⟩ :=
    exists_normal_form_G44 g hg hno2
  rcases hb1 with rfl | rfl
  · exact not_validTuple_of_invG_five
      (checkCert44_sound hc0 hv2 hv3 hv4 hv5 hc2 h23 h34 h45 hc5) hg_std
  · exact not_validTuple_of_invG_five
      (checkCert44_sound hc1 hv2 hv3 hv4 hv5 hc2 h23 h34 h45 hc5) hg_std

/-! ### Section 3: Encoding, Witness Checking, and Normal Form for `G45` -/

def decode45 (x : ℕ) : G45 :=
  (((x / 15 : ℕ) : ZMod 3), (((x / 5) % 3 : ℕ) : ZMod 3), ((x % 5 : ℕ) : ZMod 5))

def encode45 (p : G45) : ℕ :=
  p.1.val * 15 + p.2.1.val * 5 + p.2.2.val

lemma encode45_lt (p : G45) : encode45 p < 45 := by
  rcases p with ⟨a, b, c⟩
  have ha : a.val < 3 := a.val_lt
  have hb : b.val < 3 := b.val_lt
  have hc : c.val < 5 := c.val_lt
  dsimp [encode45]; omega

lemma decode45_encode45 (p : G45) : decode45 (encode45 p) = p := by
  rcases p with ⟨a, b, c⟩
  have ha : a.val < 3 := a.val_lt
  have hb : b.val < 3 := b.val_lt
  have hc : c.val < 5 := c.val_lt
  apply Prod.ext
  · dsimp [decode45, encode45]
    have h1 : (a.val * 15 + b.val * 5 + c.val) / 15 = a.val := by omega
    rw [h1, ZMod.natCast_zmod_val]
  · apply Prod.ext
    · dsimp [decode45, encode45]
      have h2 : (a.val * 15 + b.val * 5 + c.val) / 5 % 3 = b.val := by omega
      rw [h2, ZMod.natCast_zmod_val]
    · dsimp [decode45, encode45]
      have h3 : (a.val * 15 + b.val * 5 + c.val) % 5 = c.val := by omega
      rw [h3, ZMod.natCast_zmod_val]

lemma encode45_injective : Function.Injective encode45 :=
  Function.LeftInverse.injective decode45_encode45

private lemma sumSmul_decode45 (ks l : List ℕ) :
    sumSmul decode45 ks l =
      (((dotF (fun x => x / 15) ks l : ℕ) : ZMod 3),
       ((dotF (fun x => (x / 5) % 3) ks l : ℕ) : ZMod 3),
       ((dotF (fun x => x % 5) ks l : ℕ) : ZMod 5)) := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [sumSmul, dotF, ih xs, decode45, Prod.smul_mk, Prod.mk_add_mk,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]

private lemma sumList_decode45 (l : List ℕ) :
    sumList decode45 l =
      (((sumF (fun x => x / 15) l : ℕ) : ZMod 3),
       ((sumF (fun x => (x / 5) % 3) l : ℕ) : ZMod 3),
       ((sumF (fun x => x % 5) l : ℕ) : ZMod 5)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList, sumF, ih, decode45, Prod.mk_add_mk, Nat.cast_add]

def checkW45 (wt : List (List ℕ)) (l : List ℕ) (wid : ℕ) : Bool :=
  let ks := wt.getD wid []
  ks.length == l.length && ks.sum ≤ l.length + 1 &&
  match ks with
  | k :: _ =>
    k != 1 &&
    dotF (fun x => x / 15) ks l % 3 == sumF (fun x => x / 15) l % 3 &&
    dotF (fun x => (x / 5) % 3) ks l % 3 == sumF (fun x => (x / 5) % 3) l % 3 &&
    dotF (fun x => x % 5) ks l % 5 == sumF (fun x => x % 5) l % 5
  | [] => false

theorem checkW45_sound {wt : List (List ℕ)} {l : List ℕ} {wid : ℕ}
    (h : checkW45 wt l wid = true) : InvG decode45 l := by
  dsimp [checkW45] at h
  generalize hks : wt.getD wid [] = ks at h
  cases ks with
  | nil => simp at h
  | cons k rest =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨hlen, hsum⟩, ⟨⟨⟨hk1, h1⟩, h2⟩, h3⟩⟩ := h
    refine ⟨k :: rest, hlen, hsum, ⟨k, List.mem_cons_self, hk1⟩, ?_⟩
    rw [sumSmul_decode45, sumList_decode45]
    refine Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1)
      (Prod.ext ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2)
        ((ZMod.natCast_eq_natCast_iff' _ _ _).mpr h3))

private lemma exists_addEquiv_zmod3_sq (p : ZMod 3 × ZMod 3) (hp : p ≠ 0) :
    ∃ e : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3), e p = (1, 0) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases p with ⟨a, b⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun h => hp (by subst h; rfl)
    let e : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) :=
      { toFun := fun q => (b⁻¹ * q.2, q.1)
        invFun := fun q => (q.2, b * q.1)
        left_inv := fun ⟨x, y⟩ => by ext <;> dsimp; rw [← mul_assoc, mul_inv_cancel₀ hb, one_mul]
        right_inv := fun ⟨x, y⟩ => by ext <;> dsimp; rw [← mul_assoc, inv_mul_cancel₀ hb, one_mul]
        map_add' := fun ⟨x1, y1⟩ ⟨x2, y2⟩ => by ext <;> dsimp <;> ring }
    refine ⟨e, ?_⟩
    change (b⁻¹ * b, 0) = (1, 0)
    rw [inv_mul_cancel₀ hb]
  · let s : ZMod 3 := b * a⁻¹
    let e : (ZMod 3 × ZMod 3) ≃+ (ZMod 3 × ZMod 3) :=
      { toFun := fun q => (a⁻¹ * q.1, q.2 - s * q.1)
        invFun := fun q => (a * q.1, q.2 + s * (a * q.1))
        left_inv := fun ⟨x, y⟩ => by
          ext <;> dsimp
          · rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
          · rw [← mul_assoc a, mul_inv_cancel₀ ha, one_mul, sub_add_cancel]
        right_inv := fun ⟨x, y⟩ => by
          ext <;> dsimp
          · rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          · rw [add_sub_cancel_right]
        map_add' := fun ⟨x1, y1⟩ ⟨x2, y2⟩ => by ext <;> dsimp <;> ring }
    refine ⟨e, ?_⟩
    change (a⁻¹ * a, b - s * a) = (1, 0)
    dsimp [s]
    rw [inv_mul_cancel₀ ha, mul_assoc, inv_mul_cancel₀ ha, mul_one, sub_self]

/-- Normal form for any valid 6-tuple in `G45`: by Pigeonhole on `ZMod 5` and `GL_2(F_3)`,
up to translation and `Aut(G45)`, `g 0 = 0`, `g 1 = decode45 15 = (1, 0, 0)`, and the remaining
4 elements have strictly increasing `encode45` values in `[1..44] \ {15}`. -/
theorem exists_normal_form_G45 (g : Fin 6 → G45) (hg : ValidTuple g) :
    ∃ (b2 b3 b4 b5 : ℕ),
      0 < b2 ∧ b2 < b3 ∧ b3 < b4 ∧ b4 < b5 ∧ b5 < 45 ∧
      b2 ≠ 15 ∧ b3 ≠ 15 ∧ b4 ≠ 15 ∧ b5 ≠ 15 ∧
      ValidTuple (![(0 : G45), decode45 15, decode45 b2, decode45 b3, decode45 b4, decode45 b5]) := by
  classical
  -- Step 1: Pigeonhole on `ZMod 5` (`6 > 5`) gives `i0 ≠ i1` with `(g i0).2.2 = (g i1).2.2`.
  have hnot_inj : ¬ Function.Injective (fun i : Fin 6 => (g i).2.2) := by
    intro hinj
    have hle := Fintype.card_le_of_injective _ hinj
    simp at hle
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i0, i1, h5eq, hi01⟩ := hnot_inj
  -- Step 2: Translate by `-g i0` and apply `GL_2(F_3)` mapping `((g1 i1).1, (g1 i1).2.1)` to `(1, 0)`.
  let g1 : Fin 6 → G45 := fun i => g i + (-g i0)
  have hg1 : ValidTuple g1 := validTuple_add_const hg (-g i0)
  have hinj1 : Function.Injective g1 := validTuple_injective g1 hg1
  have hg1_i0 : g1 i0 = 0 := by simp [g1]
  have hg1_i1_c : (g1 i1).2.2 = 0 := by
    change (g i1).2.2 + -(g i0).2.2 = 0
    rw [h5eq, add_neg_cancel]
  have hg1_i1_ne : ((g1 i1).1, (g1 i1).2.1) ≠ (0, 0) := by
    intro h0
    apply hi01
    apply hinj1
    rw [hg1_i0]
    exact Prod.ext (congrArg Prod.fst h0).symm (Prod.ext (congrArg Prod.snd h0).symm hg1_i1_c.symm)
  obtain ⟨e3, he3⟩ := exists_addEquiv_zmod3_sq ((g1 i1).1, (g1 i1).2.1) hg1_i1_ne
  let eG : G45 ≃+ G45 :=
    AddEquiv.prodAssoc.symm.trans ((e3.prodCongr (AddEquiv.refl (ZMod 5))).trans AddEquiv.prodAssoc)
  let g2 : Fin 6 → G45 := fun i => eG (g1 i)
  have hg2 : ValidTuple g2 := validTuple_comp_addEquiv eG hg1
  have hinj2 : Function.Injective g2 := validTuple_injective g2 hg2
  have hg2_i0 : g2 i0 = 0 := by dsimp [g2]; rw [hg1_i0, map_zero]
  have hg2_i1 : g2 i1 = decode45 15 := by
    change ((e3 ((g1 i1).1, (g1 i1).2.1)).1, (e3 ((g1 i1).1, (g1 i1).2.1)).2, (g1 i1).2.2) = (1, 0, 0)
    rw [he3, hg1_i1_c]
  -- Step 3: Collect the 4 remaining indices and sort by `encode45`.
  let remIdx : Finset (Fin 6) := (Finset.univ.erase i0).erase i1
  have hrem_card : remIdx.card = 4 := by
    have hi1_in : i1 ∈ Finset.univ.erase i0 := Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ _⟩
    have h1 : remIdx.card + 1 = (Finset.univ.erase i0).card := Finset.card_erase_add_one hi1_in
    have h2 := Finset.card_erase_add_one (Finset.mem_univ i0)
    simp only [Finset.card_univ, Fintype.card_fin] at h2
    omega
  let e4 : Fin 4 ≃ {x // x ∈ remIdx} := (Fintype.equivFinOfCardEq (by simp [hrem_card])).symm
  let r0 : Fin 4 → G45 := fun k => g2 (e4 k).val
  have hr0_inj : Function.Injective r0 := fun a b h => e4.injective (Subtype.ext (hinj2 h))
  let σ4 : Equiv.Perm (Fin 4) := Tuple.sort (fun k => encode45 (r0 k))
  let r : Fin 4 → G45 := r0 ∘ σ4
  let v : Fin 4 → ℕ := fun k => encode45 (r k)
  have hv_mono : Monotone v := Tuple.monotone_sort (fun k => encode45 (r0 k))
  have hv_inj : Function.Injective v := fun a b h => σ4.injective (hr0_inj (encode45_injective h))
  have hv_sm : StrictMono v := hv_mono.strictMono_of_injective hv_inj
  have hv_pos : ∀ k : Fin 4, 0 < v k := by
    intro k
    have hne : r k ≠ 0 := by
      intro h0
      have hnot0 : (e4 (σ4 k)).val ≠ i0 :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (e4 (σ4 k)).property).2).1
      exact hnot0 (hinj2 (h0.trans hg2_i0.symm))
    have hvne : v k ≠ 0 := by
      intro h0
      apply hne
      have hdec : decode45 (v k) = decode45 0 := congrArg decode45 h0
      dsimp [v] at hdec
      rw [decode45_encode45] at hdec
      exact hdec
    omega
  have hv_ne15 : ∀ k : Fin 4, v k ≠ 15 := by
    intro k h15
    have hnot1 : (e4 (σ4 k)).val ≠ i1 :=
      (Finset.mem_erase.mp (e4 (σ4 k)).property).1
    have hdec : r k = decode45 15 := by
      have : decode45 (v k) = decode45 15 := congrArg decode45 h15
      simpa [v, decode45_encode45] using this
    exact hnot1 (hinj2 (hdec.trans hg2_i1.symm))
  let toIdx : Fin 6 → Fin 6 := ![i0, i1, (e4 (σ4 0)).val, (e4 (σ4 1)).val,
    (e4 (σ4 2)).val, (e4 (σ4 3)).val]
  have htoIdx_inj : Function.Injective toIdx := by
    have hnot0 : ∀ k : Fin 4, (e4 (σ4 k)).val ≠ i0 := fun k =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp (e4 (σ4 k)).property).2).1
    have hnot1 : ∀ k : Fin 4, (e4 (σ4 k)).val ≠ i1 := fun k =>
      (Finset.mem_erase.mp (e4 (σ4 k)).property).1
    have hinj4 : ∀ j k : Fin 4, (e4 (σ4 j)).val = (e4 (σ4 k)).val → j = k := fun j k h =>
      σ4.injective (e4.injective (Subtype.ext h))
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [toIdx] at hab ⊢ <;>
      first | rfl | exact absurd hab hi01 | exact absurd hab hi01.symm |
        exact absurd hab (hnot0 _).symm | exact absurd hab (hnot0 _) |
        exact absurd hab (hnot1 _).symm | exact absurd hab (hnot1 _) |
        (have := hinj4 _ _ hab; simp at this)
  let τ : Equiv.Perm (Fin 6) := Equiv.ofBijective toIdx
    ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨htoIdx_inj, rfl⟩)
  have hg_std := validTuple_comp_perm hg2 τ
  refine ⟨v 0, v 1, v 2, v 3,
    hv_pos 0, hv_sm (by decide), hv_sm (by decide), hv_sm (by decide), encode45_lt (r 3),
    hv_ne15 0, hv_ne15 1, hv_ne15 2, hv_ne15 3, ?_⟩
  have heq : g2 ∘ τ = ![(0 : G45), decode45 15, decode45 (v 0), decode45 (v 1),
      decode45 (v 2), decode45 (v 3)] := by
    funext j; fin_cases j
    · simp [τ, toIdx, hg2_i0]
    · simp [τ, toIdx, hg2_i1]
    · simpa [τ, toIdx, r, v] using (decode45_encode45 (r 0)).symm
    · simpa [τ, toIdx, r, v] using (decode45_encode45 (r 1)).symm
    · simpa [τ, toIdx, r, v] using (decode45_encode45 (r 2)).symm
    · simpa [τ, toIdx, r, v] using (decode45_encode45 (r 3)).symm
  rwa [heq] at hg_std

/-- Pure-kernel certificate verifier for `G45`. -/
def elems45 : List ℕ :=
  (List.range 45).filter fun x => 0 < x && x != 15

def verify45 (wt : List (List ℕ)) :
    ℕ → List ℕ → List ℕ → List Char → Option (List Char)
  | 0, l, xs, st =>
    loopSuffixes (fun x _ s =>
      match readPair s with
      | some (wid, s1) => if wid != 0 && checkW45 wt (x :: l) wid then some s1 else none
      | _ => none) xs st
  | dep + 1, l, xs, st =>
    loopSuffixes (fun x rest s =>
      if rest.length < dep + 1 then some s
      else
        let l' := x :: l
        match readPair s with
        | some (0, s1) => verify45 wt dep l' rest s1
        | some (wid, s1) => if checkW45 wt l' wid then some s1 else none
        | _ => none) xs st

def checkCert45 (wt : List (List ℕ)) (s : String) : Bool :=
  match readPair s.toList with
  | some (0, rest) =>
    match verify45 wt 3 [15] elems45 rest with
    | some [] => true
    | _ => false
  | _ => false

theorem verify45_zero_sound {wt : List (List ℕ)} {l : List ℕ} :
    ∀ xs st st', verify45 wt 0 l xs st = some st' →
      ∀ x ∈ xs, InvG decode45 (x :: l) := by
  intro xs st st' h x hx
  dsimp [verify45] at h
  obtain ⟨_, _, _, hinv⟩ := loopSuffixes_sound (P := fun y _ => InvG decode45 (y :: l)) (by
    intro y _ s s1 hstep
    cases hr : readPair s with
    | none => simp [hr] at hstep
    | some p =>
      rcases p with ⟨wid, s2⟩
      simp only [hr, Bool.and_eq_true, bne_iff_ne, ne_eq] at hstep
      split_ifs at hstep with hchk
      exact checkW45_sound hchk.2) xs st st' h x hx
  exact hinv

theorem verify45_succ_sound {wt : List (List ℕ)} {dep : ℕ} {l : List ℕ} :
    ∀ xs st st', xs.Pairwise (· < ·) →
      verify45 wt (dep + 1) l xs st = some st' →
      ∀ a ∈ xs, ∃ rest, rest.Pairwise (· < ·) ∧
        (∀ y ∈ xs, a < y → y ∈ rest) ∧
        (rest.length < dep + 1 ∨
          InvG decode45 (a :: l) ∨
          ∃ s1 s2, verify45 wt dep (a :: l) rest s1 = some s2) := by
  intro xs st st' hpw h a ha
  dsimp [verify45] at h
  obtain ⟨tail, _, hpw_imp, hPa⟩ := loopSuffixes_sound (P := fun y rest =>
      rest.length < dep + 1 ∨
        InvG decode45 (y :: l) ∨
        ∃ s1 s2, verify45 wt dep (y :: l) rest s1 = some s2) (by
    intro y rest s s' hstep
    split_ifs at hstep with hlen
    · exact Or.inl hlen
    · cases hr : readPair s with
      | none => simp [hr] at hstep
      | some p =>
        rcases p with ⟨wid, s1⟩
        rw [hr] at hstep
        cases wid with
        | zero => exact Or.inr (Or.inr ⟨s1, s', hstep⟩)
        | succ wid' =>
          simp only at hstep
          split_ifs at hstep with hchk
          exact Or.inr (Or.inl (checkW45_sound hchk))) xs st st' h a ha
  obtain ⟨hpw_tail, hgt⟩ := hpw_imp hpw
  exact ⟨tail, hpw_tail, hgt, hPa⟩

private lemma length_ge_of_distinct_mem {xs : List ℕ} (hpw : xs.Pairwise (· < ·))
    {s : Finset ℕ} (hsub : ∀ y ∈ s, y ∈ xs) : s.card ≤ xs.length := by
  have hnodup : xs.Nodup := hpw.imp (fun {a b} h => ne_of_lt h)
  have hsub' : s ⊆ xs.toFinset := fun y hy => List.mem_toFinset.mpr (hsub y hy)
  have hle := Finset.card_le_card hsub'
  rwa [List.toFinset_card_of_nodup hnodup] at hle

theorem checkCert45_sound {wt : List (List ℕ)} {s : String}
    (hc : checkCert45 wt s = true)
    {b2 b3 b4 b5 : ℕ} (hb2 : 0 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5)
    (hb5 : b5 < 45) (h2ne : b2 ≠ 15) (h3ne : b3 ≠ 15) (h4ne : b4 ≠ 15) (h5ne : b5 ≠ 15) :
    InvG decode45 [b5, b4, b3, b2, 15] := by
  dsimp [checkCert45] at hc
  cases hr : readPair s.toList with
  | none => simp [hr] at hc
  | some p =>
    rcases p with ⟨w0, rest⟩
    rw [hr] at hc
    cases w0 with
    | succ _ => simp at hc
    | zero =>
      cases hv3 : verify45 wt 3 [15] elems45 rest with
      | none => simp [hv3] at hc
      | some rem =>
        have hpw0 : elems45.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
        have hmem : ∀ x, 0 < x → x < 45 → x ≠ 15 → x ∈ elems45 := fun x h0 h45' hne => by
          simp [elems45, List.mem_filter, List.mem_range, h0, h45', hne]
        have hb2_in : b2 ∈ elems45 := hmem b2 hb2 (by omega) h2ne
        have hb3_in : b3 ∈ elems45 := hmem b3 (by omega) (by omega) h3ne
        have hb4_in : b4 ∈ elems45 := hmem b4 (by omega) (by omega) h4ne
        have hb5_in : b5 ∈ elems45 := hmem b5 (by omega) hb5 h5ne
        obtain ⟨r2, hpw2, hsub2, hres2⟩ := verify45_succ_sound elems45 rest rem hpw0 hv3 b2 hb2_in
        have hb3_r2 : b3 ∈ r2 := hsub2 b3 hb3_in h23
        have hb4_r2 : b4 ∈ r2 := hsub2 b4 hb4_in (lt_trans h23 h34)
        have hb5_r2 : b5 ∈ r2 := hsub2 b5 hb5_in (lt_trans (lt_trans h23 h34) h45)
        rcases hres2 with hlen3 | hinv | ⟨s1, s2, hv2⟩
        · exfalso
          have hcard3 : ({b3, b4, b5} : Finset ℕ).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [ne_of_lt h45]
            · simp [ne_of_lt h34, ne_of_lt (lt_trans h34 h45)]
          have hle := length_ge_of_distinct_mem hpw2 (s := {b3, b4, b5}) (by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl | rfl <;> assumption)
          omega
        · exact ((hinv.cons b3).cons b4).cons b5
        obtain ⟨r3, hpw3, hsub3, hres3⟩ := verify45_succ_sound r2 s1 s2 hpw2 hv2 b3 hb3_r2
        have hb4_r3 : b4 ∈ r3 := hsub3 b4 hb4_r2 h34
        have hb5_r3 : b5 ∈ r3 := hsub3 b5 hb5_r2 (lt_trans h34 h45)
        rcases hres3 with hlen2 | hinv | ⟨s3, s4, hv1⟩
        · exfalso
          have hcard2 : ({b4, b5} : Finset ℕ).card = 2 := Finset.card_pair (ne_of_lt h45)
          have hle := length_ge_of_distinct_mem hpw3 (s := {b4, b5}) (by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> assumption)
          omega
        · exact (hinv.cons b4).cons b5
        obtain ⟨r4, hpw4, hsub4, hres4⟩ := verify45_succ_sound r3 s3 s4 hpw3 hv1 b4 hb4_r3
        have hb5_r4 : b5 ∈ r4 := hsub4 b5 hb5_r3 h45
        rcases hres4 with hlen1 | hinv | ⟨s5, s6, hv0⟩
        · exfalso
          have hle := length_ge_of_distinct_mem hpw4 (s := {b5}) (by intro y hy; rw [Finset.mem_singleton.mp hy]; exact hb5_r4)
          simp at hle; omega
        · exact hinv.cons b5
        exact verify45_zero_sound r4 s5 s6 hv0 b5 hb5_r4

theorem not_validTuple_G45_of_cert (wt : List (List ℕ)) (s : String)
    (hc : checkCert45 wt s = true) (g : Fin 6 → G45) (hg : ValidTuple g) : False := by
  obtain ⟨b2, b3, b4, b5, hb2, h23, h34, h45, hb5, h2ne, h3ne, h4ne, h5ne, hg_std⟩ :=
    exists_normal_form_G45 g hg
  exact not_validTuple_of_invG_five
    (checkCert45_sound hc hb2 h23 h34 h45 hb5 h2ne h3ne h4ne h5ne) hg_std

end MinModulusGap.T6Core
