import MinModulusGapC7Core
import MinModulusGapAHDefs

/-!
# Soundness of the half-turn-free search (A-type conjecture, `n = 5, 6, 7`)

Reuses the bitset semantics (`Sound`, `Rival`, `rival_spec`, `sound_extend`, …) of
`MinModulusGapC7Core`; adds the half-turn pruning, a translation-only normal form for general
`n`, and a variant of `normalize` that carries the half-turn-free property.
-/

open Finset

namespace MinModulusGap.AHCore

open MinModulusGap.C7Defs MinModulusGap.C7Core MinModulusGap.AHDefs

/-! ### Search steps -/

theorem halfBad_spec {N x : ℕ} {l : List ℕ} (h : halfBad N x l = true) :
    ∃ a ∈ l, (2 * subMod N x a) % N = 0 := by
  simpa [halfBad] using h

theorem pruneH_false {N e c g T x : ℕ} {ur : Bool} {l sig : List ℕ}
    (hH : ∀ a ∈ l, (2 * subMod N x a) % N ≠ 0) (hP : prune N e c g ur l T x sig = false) :
    pruneH N e c g ur l T x sig = false := by
  have h1 : halfBad N x l = false := by
    cases h : halfBad N x l
    · rfl
    · obtain ⟨a, ha, h0⟩ := halfBad_spec h
      exact absurd h0 (hH a ha)
  simp only [pruneH, h1, hP, Bool.or_false]

theorem walkH {N mask e c g n fuel T lo x : ℕ} {ur : Bool} {l sig : List ℕ} (hN : 0 < N)
    (h : searchH N mask e c g n ur (fuel + 1) l T sig lo = true) (hx : lo ≤ x) (hxN : x < N)
    (hS : Sound N l sig) (hT : T % N = l.sum % N) (hP : pruneH N e c g ur l T x sig = false) :
    l.length + 1 < n ∧
      searchH N mask e c g n ur fuel (x :: l) ((T + x) % N) (extend N mask x sig) (x + 1) = true ∧
      Sound N (x :: l) (extend N mask x sig) ∧ (T + x) % N % N = (x :: l).sum % N := by
  simp only [searchH, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at this
  rcases this with hp | ⟨hlen, hs⟩
  · rw [hP] at hp; exact absurd hp (by decide)
  · refine ⟨hlen, hs, sound_extend hN hS, ?_⟩
    rw [Nat.mod_mod, List.sum_cons, Nat.add_comm x]
    exact Nat.ModEq.add_right x hT

theorem walkTopH {N mask e c g n fuel T lo hi x : ℕ} {ur : Bool} {l sig : List ℕ} (hN : 0 < N)
    (h : searchTopH N mask e c g n ur fuel l T sig lo hi = true) (hx : lo ≤ x) (hxh : x ≤ hi)
    (hS : Sound N l sig) (hT : T % N = l.sum % N) (hP : pruneH N e c g ur l T x sig = false) :
    l.length + 1 < n ∧
      searchH N mask e c g n ur fuel (x :: l) ((T + x) % N) (extend N mask x sig) (x + 1) = true ∧
      Sound N (x :: l) (extend N mask x sig) ∧ (T + x) % N % N = (x :: l).sum % N := by
  simp only [searchTopH, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at this
  rcases this with hp | ⟨hlen, hs⟩
  · rw [hP] at hp; exact absurd hp (by decide)
  · refine ⟨hlen, hs, sound_extend hN hS, ?_⟩
    rw [Nat.mod_mod, List.sum_cons, Nat.add_comm x]
    exact Nat.ModEq.add_right x hT

theorem walkLastH {N mask e c g n T lo x : ℕ} {ur : Bool} {l sig : List ℕ}
    (h : searchH N mask e c g n ur 1 l T sig lo = true) (hx : lo ≤ x) (hxN : x < N)
    (hlen : l.length + 1 = n) (hP : pruneH N e c g ur l T x sig = false) : False := by
  simp only [searchH, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at this
  rcases this with hp | ⟨hl, -⟩
  · rw [hP] at hp; exact absurd hp (by decide)
  · omega

theorem tRange_spec {N n blo bhi : ℕ} (h : checkTRange N n blo bhi = true) (b : ℕ)
    (h1 : blo ≤ b) (h2 : b ≤ bhi) : checkT N n b (b + 1) (N - 1) = true := by
  simp only [checkTRange, List.all_eq_true, List.mem_range] at h
  have := h (b - blo) (by omega)
  rwa [show blo + (b - blo) = b by omega] at this

theorem unitRangeH_spec {N e clo chi : ℕ} (h : checkUnitRangeH N e clo chi = true) (c : ℕ)
    (h1 : clo ≤ c) (h2 : c ≤ chi) : checkUnitH N e c (c + 1) (N - 1) = true := by
  simp only [checkUnitRangeH, List.all_eq_true, List.mem_range] at h
  have := h (c - clo) (by omega)
  rwa [show clo + (c - clo) = c by omega] at this

/-! ### Half-turn-free tuples -/

section Half

variable {N : ℕ} [NeZero N]

/-- No two entries differ by an element of order dividing 2. -/
def HalfFree {n : ℕ} (s : Fin n → ZMod N) : Prop := ∀ i j : Fin n, i ≠ j → 2 • (s j - s i) ≠ 0

theorem half_ne_of_halfFree {n : ℕ} {s : Fin n → ZMod N} (hs : HalfFree s) {i j : Fin n}
    (hij : i ≠ j) : (2 * subMod N (s j).val (s i).val) % N ≠ 0 := by
  intro h
  apply hs i j hij
  rw [subMod_val] at h
  have hc : ((2 * (s j - s i).val : ℕ) : ZMod N) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h
  push_cast [ZMod.natCast_zmod_val] at hc
  rw [two_nsmul, ← two_mul]; exact hc

omit [NeZero N] in
/-- A valid finset gives a valid enumeration by its own elements. -/
theorem isValidMod_to_validTuple_mem {n : ℕ} {A : Finset (ZMod N)} (hcard : #A = n)
    (hval : IsValidMod A) : ∃ g : Fin n → ZMod N, Function.Injective g ∧ ValidTuple g ∧
      ∀ i, g i ∈ A := by
  classical
  let e : Fin n ≃ {x // x ∈ A} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun i => (e i).val, fun i j hij => e.injective (Subtype.ext hij), ?_,
    fun i => (e i).property⟩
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

theorem exists_sortedN {n : ℕ} {g : Fin n → ZMod N} (hinj : Function.Injective g)
    (hg : ValidTuple g) :
    ∃ σ : Equiv.Perm (Fin n), ValidTuple (g ∘ σ) ∧ StrictMono (fun i => (g (σ i)).val) := by
  refine ⟨Tuple.sort (fun i => (g i).val), MinModulusGap.N5.validTuple_comp_perm hg _, ?_⟩
  have hmono : Monotone ((fun i => (g i).val) ∘ Tuple.sort (fun i => (g i).val)) :=
    Tuple.monotone_sort _
  exact hmono.strictMono_of_injective
    (fun i j hij => (Tuple.sort _).injective (hinj (ZMod.val_injective N hij)))

/-- Translation-only normal form: valid, increasing values, first value `0`, half-turn free. -/
theorem normalizeT {n : ℕ} {g : Fin (n + 1) → ZMod N} (hinj : Function.Injective g)
    (hg : ValidTuple g) (hh : HalfFree g) :
    ∃ s : Fin (n + 1) → ZMod N, ValidTuple s ∧ StrictMono (fun i => (s i).val) ∧
      (s 0).val = 0 ∧ HalfFree s := by
  set t : Fin (n + 1) → ZMod N := fun k => 1 * (g k - g 0) with ht_def
  have ht : ValidTuple t := validTuple_affine hg (g 0) 1 isUnit_one
  have htinj : Function.Injective t := fun a b hab => hinj (by simpa [t] using hab)
  have hth : HalfFree t := fun i j hij => by
    have := hh i j hij; simpa [t] using this
  obtain ⟨σ, hs, hsm⟩ := exists_sortedN htinj ht
  refine ⟨t ∘ σ, hs, hsm, ?_, fun i j hij => hth (σ i) (σ j) (fun h => hij (σ.injective h))⟩
  have := hsm.monotone (Fin.zero_le (σ.symm 0))
  simp only [Equiv.apply_symm_apply] at this
  have h0 : t 0 = 0 := by simp [t]
  rw [h0, ZMod.val_zero] at this
  exact Nat.le_zero.mp this

theorem normalizeH (hN1 : 1 < N) {g : Fin 7 → ZMod N} (hinj : Function.Injective g)
    (hg : ValidTuple g) (hh : HalfFree g) :
    ∃ s : Fin 7 → ZMod N, ValidTuple s ∧ StrictMono (fun i => (s i).val) ∧ (s 0).val = 0 ∧
      HalfFree s ∧
      (((s 1).val = 1 ∧ ∀ a b y : Fin 7, ∀ w : ZMod N, w * (s b - s a) = 1 → y ≠ a → y ≠ b →
          (s 2).val ≤ (w * (s y - s a)).val) ∨
        (1 < (s 1).val ∧ (s 1).val ∣ N ∧
          ∀ i j : Fin 7, i ≠ j → (s 1).val ≤ Nat.gcd (s j - s i).val N)) := by
  classical
  have hpos : 0 < N := by omega
  have : Fact (1 < N) := ⟨hN1⟩
  have hex : ∃ G, ∃ i j : Fin 7, i ≠ j ∧ Nat.gcd (g j - g i).val N = G :=
    ⟨_, 0, 1, by decide, rfl⟩
  obtain ⟨i0, j0, hij0, hG0⟩ := Nat.find_spec hex
  have hGmin : ∀ i j : Fin 7, i ≠ j → Nat.find hex ≤ Nat.gcd (g j - g i).val N :=
    fun i j h => Nat.find_min' hex ⟨i, j, h, rfl⟩
  have hd0 : g j0 - g i0 ≠ 0 := sub_ne_zero.mpr (fun h => hij0 (hinj h).symm)
  have hval0 : (0 : ZMod N).val = 0 := ZMod.val_zero
  -- common facts about sorting an injective valid tuple containing `0`
  have sort0 : ∀ (t : Fin 7 → ZMod N) (σ : Equiv.Perm (Fin 7)) (p : Fin 7),
      StrictMono (fun i => (t (σ i)).val) → t p = 0 → (t (σ 0)).val = 0 := by
    intro t σ p hsm hp
    have := hsm.monotone (Fin.zero_le (σ.symm p))
    simp only [Equiv.apply_symm_apply, hp, hval0] at this
    omega
  by_cases hG1 : Nat.find hex = 1
  · ---------------- unit root ----------------
    have hunit : IsUnit (g j0 - g i0) := by
      rw [← ZMod.natCast_zmod_val (g j0 - g i0), ZMod.isUnit_iff_coprime]
      show Nat.gcd _ N = 1
      rw [hG0, hG1]
    obtain ⟨k0, hk0i, hk0j⟩ := MinModulusGap.C7Core.exists_third i0 j0
    have hQ : ∃ c, ∃ p q i : Fin 7, ∃ u : ZMod N, u * (g q - g p) = 1 ∧ i ≠ p ∧ i ≠ q ∧
        (u * (g i - g p)).val = c :=
      ⟨_, i0, j0, k0, _, hunit.val_inv_mul, hk0i, hk0j, rfl⟩
    obtain ⟨p, q, i1, u, hu1, hip, hiq, hc⟩ := Nat.find_spec hQ
    have hcmin : ∀ (p' q' i' : Fin 7) (u' : ZMod N), u' * (g q' - g p') = 1 → i' ≠ p' →
        i' ≠ q' → Nat.find hQ ≤ (u' * (g i' - g p')).val :=
      fun p' q' i' u' h1 h2 h3 => Nat.find_min' hQ ⟨p', q', i', u', h1, h2, h3, rfl⟩
    have huu : IsUnit u := IsUnit.of_mul_eq_one _ hu1
    set t : Fin 7 → ZMod N := fun k => u * (g k - g p) with ht_def
    have ht : ValidTuple t := validTuple_affine hg (g p) u huu
    have htinj : Function.Injective t := by
      intro a b hab
      exact hinj (sub_left_inj.mp (huu.mul_left_cancel hab))
    have htp : t p = 0 := by simp [t]
    have htq : t q = 1 := hu1
    have hdiff : ∀ a b : Fin 7, t b - t a = u * (g b - g a) := fun a b => by simp [t]; ring
    obtain ⟨σ, hs, hsm⟩ := exists_sortedN htinj ht
    have hs0 : (t (σ 0)).val = 0 := sort0 t σ p hsm htp
    have hHF : HalfFree (t ∘ σ) := fun i j hij => by
      have h1 := hh (σ i) (σ j) (fun h => hij (σ.injective h))
      show 2 • (t (σ j) - t (σ i)) ≠ 0
      rw [hdiff, ← mul_smul_comm]
      intro h0; exact h1 ((huu.mul_right_eq_zero).mp h0)
    refine ⟨t ∘ σ, hs, hsm, hs0, hHF, Or.inl ⟨?_, ?_⟩⟩
    · -- `(s 1).val = 1`
      have hk1 : (t (σ (σ.symm q))).val = 1 := by simp [htq, ZMod.val_one]
      have hne : σ.symm q ≠ 0 := by
        intro h; rw [h] at hk1; omega
      have h1le : (1 : Fin 7) ≤ σ.symm q := by
        rcases Fin.eq_zero_or_eq_succ (σ.symm q) with h | ⟨j, hj⟩
        · exact absurd h hne
        · rw [hj]; exact Fin.succ_pos j |>.le.trans' (le_refl _) |> fun _ => by
            simp [Fin.le_def, Fin.succ]
      have hle := hsm.monotone h1le
      have hlt := hsm (show (0 : Fin 7) < 1 by decide)
      simp only [Function.comp] at hle hlt ⊢
      rw [hk1] at hle
      omega
    · -- canonical third point
      intro a b y w hw hya hyb
      have hc2 : 2 ≤ Nat.find hQ := by
        rw [← hc]
        have hne0 : t i1 ≠ 0 := fun h => hip (htinj (h.trans htp.symm))
        have hne1 : t i1 ≠ 1 := fun h => hiq (htinj (h.trans htq.symm))
        have h0 : (t i1).val ≠ 0 := fun h => hne0 ((ZMod.val_eq_zero _).mp h)
        have h1 : (t i1).val ≠ 1 := fun h => hne1 (ZMod.val_injective N (by rw [h, ZMod.val_one]))
        show 2 ≤ (u * (g i1 - g p)).val
        have : (t i1).val = (u * (g i1 - g p)).val := rfl
        omega
      have hs2 : (t (σ 2)).val ≤ Nat.find hQ := by
        have hk2 : (t (σ (σ.symm i1))).val = Nat.find hQ := by simp [← hc, t]
        have hs1 : (t (σ 1)).val ≤ 1 := by
          have hk1 : (t (σ (σ.symm q))).val = 1 := by simp [htq, ZMod.val_one]
          by_contra hgt
          have h1lt : σ.symm q < 1 := by
            rw [← hsm.lt_iff_lt]; omega
          have h0 : σ.symm q = 0 := by omega
          rw [h0] at hk1; omega
        have h2le : (2 : Fin 7) ≤ σ.symm i1 := by
          by_contra hlt
          push Not at hlt
          have hle : σ.symm i1 ≤ 1 := by omega
          have := hsm.monotone hle
          omega
        have := hsm.monotone h2le
        omega
      have hmin := hcmin (σ a) (σ b) (σ y) (w * u)
        (by rw [mul_assoc, ← hdiff]; exact hw)
        (fun h => hya (σ.injective h)) (fun h => hyb (σ.injective h))
      have heq : (w * u * (g (σ y) - g (σ a))) = w * (t (σ y) - t (σ a)) := by
        rw [mul_assoc, ← hdiff]
      rw [heq] at hmin
      simp only [Function.comp]
      omega
  · ---------------- non-unit root ----------------
    have hGpos : 0 < Nat.find hex := by
      rw [← hG0]; exact Nat.gcd_pos_of_pos_right _ hpos
    obtain ⟨u, hu, huG⟩ := exists_unit_mul_eq_gcd (g j0 - g i0)
    rw [hG0] at huG
    set G := Nat.find hex with hGdef
    set t : Fin 7 → ZMod N := fun k => u * (g k - g i0) with ht_def
    have ht : ValidTuple t := validTuple_affine hg (g i0) u hu
    have htinj : Function.Injective t := by
      intro a b hab
      exact hinj (sub_left_inj.mp (hu.mul_left_cancel hab))
    have hti : t i0 = 0 := by simp [t]
    have htj : t j0 = (G : ZMod N) := huG
    have hdiff : ∀ a b : Fin 7, t b - t a = u * (g b - g a) := fun a b => by simp [t]; ring
    have hgcd : ∀ a b : Fin 7, a ≠ b → G ≤ Nat.gcd (t b - t a).val N := by
      intro a b hab
      rw [hdiff, gcd_val_unit_mul _ _ hu]
      exact hGmin a b hab
    have hGlt : G < N := by
      have hv : 0 < (g j0 - g i0).val := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hd0)
      calc G = Nat.gcd (g j0 - g i0).val N := hG0.symm
        _ ≤ (g j0 - g i0).val := Nat.gcd_le_left _ hv
        _ < N := ZMod.val_lt _
    have hGval : (t j0).val = G := by rw [htj, ZMod.val_natCast_of_lt hGlt]
    obtain ⟨σ, hs, hsm⟩ := exists_sortedN htinj ht
    have hs0 : (t (σ 0)).val = 0 := sort0 t σ i0 hsm hti
    have hs00 : t (σ 0) = 0 := (ZMod.val_eq_zero _).mp hs0
    have hs1 : (t (σ 1)).val = G := by
      apply le_antisymm
      · -- `G` is attained at `σ.symm j0 ≠ 0`
        have hk : (t (σ (σ.symm j0))).val = G := by simpa using hGval
        have hne : σ.symm j0 ≠ 0 := by intro h; rw [h] at hk; omega
        have h1le : (1 : Fin 7) ≤ σ.symm j0 := by
          rcases Fin.eq_zero_or_eq_succ (σ.symm j0) with h | ⟨j, hj⟩
          · exact absurd h hne
          · rw [hj]; simp [Fin.le_def, Fin.succ]
        have := hsm.monotone h1le
        omega
      · have hne : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
        have h := hgcd (σ 0) (σ 1) hne
        rw [hs00, sub_zero] at h
        have hv : 0 < (t (σ 1)).val := by
          have := hsm (show (0 : Fin 7) < 1 by decide); simp only at this; omega
        exact h.trans (Nat.gcd_le_left _ hv)
    have hHF : HalfFree (t ∘ σ) := fun i j hij => by
      have h1 := hh (σ i) (σ j) (fun h => hij (σ.injective h))
      show 2 • (t (σ j) - t (σ i)) ≠ 0
      rw [hdiff, ← mul_smul_comm]
      intro h0; exact h1 ((hu.mul_right_eq_zero).mp h0)
    refine ⟨t ∘ σ, hs, hsm, hs0, hHF, Or.inr ⟨?_, ?_, ?_⟩⟩
    · simp only [Function.comp]; rw [hs1]; omega
    · simp only [Function.comp]; rw [hs1, ← hG0]; exact Nat.gcd_dvd_right _ _
    · intro i j hij
      simp only [Function.comp]; rw [hs1]
      exact hgcd (σ i) (σ j) (fun h => hij (σ.injective h))


end Half

/-! ### Rival multisets of the full set, sizes 5 and 6 -/

section Full

variable {N : ℕ} [NeZero N]

theorem not_rival_full5 {s : Fin 5 → ZMod N} (hs : ValidTuple s) :
    ¬ Rival N [(s 4).val, (s 3).val, (s 2).val, (s 1).val, (s 0).val] := by
  rintro ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, hmod⟩
  obtain ⟨k4, k3, k2, k1, k0, rfl⟩ : ∃ k4 k3 k2 k1 k0, ks = [k4, k3, k2, k1, k0] := by
    match ks, hlen with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [dot, List.sum_cons, List.sum_nil] at hmod
  obtain ⟨K, hK⟩ : ∃ K : Fin 5 → ℕ, K = ![k0, k1, k2, k3, k4] := ⟨_, rfl⟩
  have K0 : K 0 = k0 := by rw [hK]; rfl
  have K1 : K 1 = k1 := by rw [hK]; rfl
  have K2 : K 2 = k2 := by rw [hK]; rfl
  have K3 : K 3 = k3 := by rw [hK]; rfl
  have K4 : K 4 = k4 := by rw [hK]; rfl
  have hKsum : ∑ i, K i = 5 := by rw [Fin.sum_univ_five, K0, K1, K2, K3, K4]; omega
  have hKval : ∑ i, K i • s i = ∑ i, s i := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hmod
    push_cast [ZMod.natCast_zmod_val] at hc
    rw [Fin.sum_univ_five, Fin.sum_univ_five, K0, K1, K2, K3, K4]
    simp only [nsmul_eq_mul]
    linear_combination hc
  have hall := hs K hKsum hKval
  have e0 := K0 ▸ hall 0
  have e1 := K1 ▸ hall 1
  have e2 := K2 ▸ hall 2
  have e3 := K3 ▸ hall 3
  have e4 := K4 ▸ hall 4
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega

theorem not_rival_full6 {s : Fin 6 → ZMod N} (hs : ValidTuple s) :
    ¬ Rival N [(s 5).val, (s 4).val, (s 3).val, (s 2).val, (s 1).val, (s 0).val] := by
  rintro ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, hmod⟩
  obtain ⟨k5, k4, k3, k2, k1, k0, rfl⟩ :
      ∃ k5 k4 k3 k2 k1 k0, ks = [k5, k4, k3, k2, k1, k0] := by
    match ks, hlen with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [dot, List.sum_cons, List.sum_nil] at hmod
  obtain ⟨K, hK⟩ : ∃ K : Fin 6 → ℕ, K = ![k0, k1, k2, k3, k4, k5] := ⟨_, rfl⟩
  have K0 : K 0 = k0 := by rw [hK]; rfl
  have K1 : K 1 = k1 := by rw [hK]; rfl
  have K2 : K 2 = k2 := by rw [hK]; rfl
  have K3 : K 3 = k3 := by rw [hK]; rfl
  have K4 : K 4 = k4 := by rw [hK]; rfl
  have K5 : K 5 = k5 := by rw [hK]; rfl
  have hKsum : ∑ i, K i = 6 := by rw [Fin.sum_univ_six, K0, K1, K2, K3, K4, K5]; omega
  have hKval : ∑ i, K i • s i = ∑ i, s i := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hmod
    push_cast [ZMod.natCast_zmod_val] at hc
    rw [Fin.sum_univ_six, Fin.sum_univ_six, K0, K1, K2, K3, K4, K5]
    simp only [nsmul_eq_mul]
    linear_combination hc
  have hall := hs K hKsum hKval
  have e0 := K0 ▸ hall 0
  have e1 := K1 ▸ hall 1
  have e2 := K2 ▸ hall 2
  have e3 := K3 ▸ hall 3
  have e4 := K4 ▸ hall 4
  have e5 := K5 ▸ hall 5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

end Full

/-! ### Soundness for `n = 5, 6` (translation-only normal form) -/

section Small

variable {N : ℕ} [NeZero N]

/-- Half-turn-free valid 5-subsets are ruled out by `checkT N 5` chunks. -/
theorem not_isValidMod_T5 (hN : 5 < N)
    (hT : ∀ b1 b2, 0 < b1 → b1 < b2 → b2 < N →
      ∃ lo hi, lo ≤ b2 ∧ b2 ≤ hi ∧ checkT N 5 b1 lo hi = true)
    {A : Finset (ZMod N)} (hA : #A = 5)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A := by
  intro hval
  have hpos : 0 < N := by omega
  obtain ⟨g, hinj, hg, hmem⟩ := isValidMod_to_validTuple_mem hA hval
  have hh : HalfFree g := fun i j hij =>
    hHT (g j) (hmem j) (g i) (hmem i) (fun h => hij (hinj h).symm)
  obtain ⟨s, hs, hsm, hs0, hsh⟩ := normalizeT (n := 4) hinj hg hh
  have hNR := not_rival_full5 hs
  set v : Fin 5 → ℕ := fun i => (s i).val with hv
  have hlt : ∀ i, v i < N := fun i => ZMod.val_lt _
  have v01 : v 0 < v 1 := hsm (by decide)
  have v12 : v 1 < v 2 := hsm (by decide)
  have v23 : v 2 < v 3 := hsm (by decide)
  have v34 : v 3 < v 4 := hsm (by decide)
  have hv0 : v 0 = 0 := hs0
  have hNR' : ¬ Rival N [v 4, v 3, v 2, v 1, 0] := by rw [← hv0]; exact hNR
  have pr : ∀ (pre l sig : List ℕ) (T : ℕ) (kx : Fin 5), Sound N l sig → T % N = l.sum % N →
      pre ++ v kx :: l = [v 4, v 3, v 2, v 1, 0] →
      (∀ a ∈ l, ∃ k : Fin 5, a = v k ∧ k ≠ kx) →
      pruneH N 0 0 1 false l T (v kx) sig = false := by
    intro pre l sig T kx hS hT heq hl
    refine pruneH_false (fun a ha => ?_) (prune_false hpos hS hT
      (fun hr => hNR' (heq ▸ hr.append pre)) (fun _ _ => Nat.gcd_pos_of_pos_right _ hpos)
      (fun h => absurd h (by decide)))
    obtain ⟨k, rfl, hk⟩ := hl a ha
    exact half_ne_of_halfFree hsh hk
  have S0 : Sound N [0] sig0 := sound_sig0 N
  obtain ⟨lo, hi, hl1, hl2, hchk⟩ := hT (v 1) (v 2) (by omega) v12 (hlt 2)
  simp only [checkT, Bool.or_eq_true] at hchk
  rcases hchk with h | h
  · rw [pr [v 4, v 3, v 2] [0] sig0 0 1 S0 (by simp) rfl
      (fun a ha => ⟨0, by simp at ha; rw [ha, hv0], by decide⟩)] at h
    exact absurd h (by decide)
  · have S1 : Sound N [v 1, 0] (extend N (2 ^ N - 1) (v 1) sig0) := sound_extend hpos S0
    have T1 : v 1 % N % N = [v 1, 0].sum % N := by simp
    obtain ⟨-, h2, S2, T2⟩ := walkTopH hpos h hl1 hl2 S1 T1
      (pr [v 4, v 3] _ _ _ 2 S1 T1 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))
    obtain ⟨-, h3, S3, T3⟩ := walkH hpos h2 (by omega) (hlt 3) S2 T2
      (pr [v 4] _ _ _ 3 S2 T2 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨2, rfl, by decide⟩
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))
    exact walkLastH h3 (by omega) (hlt 4) rfl (pr [] _ _ _ 4 S3 T3 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨3, rfl, by decide⟩
        · exact ⟨2, rfl, by decide⟩
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))

/-- Half-turn-free valid 6-subsets are ruled out by `checkT N 6` chunks. -/
theorem not_isValidMod_T6 (hN : 6 < N)
    (hT : ∀ b1 b2, 0 < b1 → b1 < b2 → b2 < N →
      ∃ lo hi, lo ≤ b2 ∧ b2 ≤ hi ∧ checkT N 6 b1 lo hi = true)
    {A : Finset (ZMod N)} (hA : #A = 6)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A := by
  intro hval
  have hpos : 0 < N := by omega
  obtain ⟨g, hinj, hg, hmem⟩ := isValidMod_to_validTuple_mem hA hval
  have hh : HalfFree g := fun i j hij =>
    hHT (g j) (hmem j) (g i) (hmem i) (fun h => hij (hinj h).symm)
  obtain ⟨s, hs, hsm, hs0, hsh⟩ := normalizeT (n := 5) hinj hg hh
  have hNR := not_rival_full6 hs
  set v : Fin 6 → ℕ := fun i => (s i).val with hv
  have hlt : ∀ i, v i < N := fun i => ZMod.val_lt _
  have v01 : v 0 < v 1 := hsm (by decide)
  have v12 : v 1 < v 2 := hsm (by decide)
  have v23 : v 2 < v 3 := hsm (by decide)
  have v34 : v 3 < v 4 := hsm (by decide)
  have v45 : v 4 < v 5 := hsm (by decide)
  have hv0 : v 0 = 0 := hs0
  have hNR' : ¬ Rival N [v 5, v 4, v 3, v 2, v 1, 0] := by rw [← hv0]; exact hNR
  have pr : ∀ (pre l sig : List ℕ) (T : ℕ) (kx : Fin 6), Sound N l sig → T % N = l.sum % N →
      pre ++ v kx :: l = [v 5, v 4, v 3, v 2, v 1, 0] →
      (∀ a ∈ l, ∃ k : Fin 6, a = v k ∧ k ≠ kx) →
      pruneH N 0 0 1 false l T (v kx) sig = false := by
    intro pre l sig T kx hS hT heq hl
    refine pruneH_false (fun a ha => ?_) (prune_false hpos hS hT
      (fun hr => hNR' (heq ▸ hr.append pre)) (fun _ _ => Nat.gcd_pos_of_pos_right _ hpos)
      (fun h => absurd h (by decide)))
    obtain ⟨k, rfl, hk⟩ := hl a ha
    exact half_ne_of_halfFree hsh hk
  have S0 : Sound N [0] sig0 := sound_sig0 N
  obtain ⟨lo, hi, hl1, hl2, hchk⟩ := hT (v 1) (v 2) (by omega) v12 (hlt 2)
  simp only [checkT, Bool.or_eq_true] at hchk
  rcases hchk with h | h
  · rw [pr [v 5, v 4, v 3, v 2] [0] sig0 0 1 S0 (by simp) rfl
      (fun a ha => ⟨0, by simp at ha; rw [ha, hv0], by decide⟩)] at h
    exact absurd h (by decide)
  · have S1 : Sound N [v 1, 0] (extend N (2 ^ N - 1) (v 1) sig0) := sound_extend hpos S0
    have T1 : v 1 % N % N = [v 1, 0].sum % N := by simp
    obtain ⟨-, h2, S2, T2⟩ := walkTopH hpos h hl1 hl2 S1 T1
      (pr [v 5, v 4, v 3] _ _ _ 2 S1 T1 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))
    obtain ⟨-, h3, S3, T3⟩ := walkH hpos h2 (by omega) (hlt 3) S2 T2
      (pr [v 5, v 4] _ _ _ 3 S2 T2 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact ⟨2, rfl, by decide⟩
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))
    obtain ⟨-, h4, S4, T4⟩ := walkH hpos h3 (by omega) (hlt 4) S3 T3
      (pr [v 5] _ _ _ 4 S3 T3 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact ⟨3, rfl, by decide⟩
        · exact ⟨2, rfl, by decide⟩
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))
    exact walkLastH h4 (by omega) (hlt 5) rfl (pr [] _ _ _ 5 S4 T4 rfl (by
        intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact ⟨4, rfl, by decide⟩
        · exact ⟨3, rfl, by decide⟩
        · exact ⟨2, rfl, by decide⟩
        · exact ⟨1, rfl, by decide⟩
        · exact ⟨0, hv0.symm, by decide⟩))

end Small

/-! ### Soundness for `n = 7` (affine normal form + half-turn pruning) -/

section Seven

variable {N : ℕ} [NeZero N]

theorem not_isValidMod_H7 (hN : 96 ≤ N) (e : ℕ)
    (hU : ∀ c d, 2 ≤ c → c < d → d < N →
      ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnitH N e c dlo dhi = true)
    (hR : ∀ g x, 1 < g → g < x → x < N → g ∣ N →
      ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRootH N g lo hi = true)
    {A : Finset (ZMod N)} (hA : #A = 7)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A := by
  intro hval
  have hpos : 0 < N := by omega
  obtain ⟨g0, hinj0, hg0, hmem⟩ := isValidMod_to_validTuple_mem hA hval
  have hh : HalfFree g0 := fun i j hij =>
    hHT (g0 j) (hmem j) (g0 i) (hmem i) (fun h => hij (hinj0 h).symm)
  obtain ⟨s, hs, hsm, hs0, hsh, hcase⟩ := normalizeH (by omega) hinj0 hg0 hh
  have hNR := not_rival_full hs
  set v : Fin 7 → ℕ := fun i => (s i).val with hv
  have hlt : ∀ i, v i < N := fun i => ZMod.val_lt _
  have hsub : ∀ i j, subMod N (v j) (v i) = (s j - s i).val := fun i j => subMod_val _ _
  have v01 : v 0 < v 1 := hsm (by decide)
  have v12 : v 1 < v 2 := hsm (by decide)
  have v23 : v 2 < v 3 := hsm (by decide)
  have v34 : v 3 < v 4 := hsm (by decide)
  have v45 : v 4 < v 5 := hsm (by decide)
  have v56 : v 5 < v 6 := hsm (by decide)
  have hv0 : v 0 = 0 := hs0
  have S0 : Sound N [0] sig0 := sound_sig0 N
  have halfOK : ∀ (x : ℕ) (kx : Fin 7) (l : List ℕ), x = v kx →
      (∀ a ∈ l, ∃ k : Fin 7, a = v k ∧ k ≠ kx) → ∀ a ∈ l, (2 * subMod N x a) % N ≠ 0 := by
    intro x kx l hx hl a ha
    obtain ⟨k, rfl, hk⟩ := hl a ha
    rw [hx]; exact half_ne_of_halfFree hsh hk
  rcases hcase with ⟨hs1, hcan⟩ | ⟨hg1, hgdvd, hgcd⟩
  · ------------- unit root -------------
    have hv1 : v 1 = 1 := hs1
    have hNR' : ¬ Rival N [v 6, v 5, v 4, v 3, v 2, 1, 0] := by
      rw [← hv1, ← hv0]; exact hNR
    have memFull : ∀ a ∈ [v 6, v 5, v 4, v 3, v 2, 1, 0], ∃ k : Fin 7, a = v k := by
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with h | h | h | h | h | h | h
      · exact ⟨6, h⟩
      · exact ⟨5, h⟩
      · exact ⟨4, h⟩
      · exact ⟨3, h⟩
      · exact ⟨2, h⟩
      · exact ⟨1, h.trans hv1.symm⟩
      · exact ⟨0, h.trans hv0.symm⟩
    have hC : ∀ lst : List ℕ, (∀ a ∈ lst, ∃ k : Fin 7, a = v k) →
        nonCanon N e (v 2) lst = false := by
      intro lst hmem'
      cases h : nonCanon N e (v 2) lst
      · rfl
      · obtain ⟨a, ha, b, hb, y, hy, hab, hya, hyb, w, hw, h2, hc⟩ := nonCanon_spec h
        obtain ⟨ka, rfl⟩ := hmem' a ha
        obtain ⟨kb, rfl⟩ := hmem' b hb
        obtain ⟨ky, rfl⟩ := hmem' y hy
        rw [hsub] at hw h2 hc
        have hW : (w : ZMod N) * (s kb - s ka) = 1 := by
          have h1N : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
          have := (ZMod.natCast_eq_natCast_iff' (w * (s kb - s ka).val) 1 N).mpr (by rw [hw, h1N])
          push_cast [ZMod.natCast_zmod_val] at this
          exact this
        have hz : (s ky - s ka).val * w % N = ((w : ZMod N) * (s ky - s ka)).val := by
          rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, mul_comm]
        have hmin := hcan ka kb ky w hW (fun h => hya (by rw [h])) (fun h => hyb (by rw [h]))
        rw [← hz] at hmin
        have hmin' : v 2 ≤ (s ky - s ka).val * w % N := hmin
        exact absurd hc (by omega)
    have pr : ∀ (pre l sig : List ℕ) (T x : ℕ) (kx : Fin 7), x = v kx → Sound N l sig →
        T % N = l.sum % N → pre ++ x :: l = [v 6, v 5, v 4, v 3, v 2, 1, 0] →
        (∀ a ∈ l, ∃ k : Fin 7, a = v k ∧ k ≠ kx) →
        pruneH N e (v 2) 1 true l T x sig = false := by
      intro pre l sig T x kx hx hS hT heq hl
      refine pruneH_false (halfOK x kx l hx hl) (prune_false hpos hS hT
        (fun hr => hNR' (heq ▸ hr.append pre)) (fun _ _ => Nat.gcd_pos_of_pos_right _ hpos)
        (fun _ => hC _ (fun a ha => memFull a ?_)))
      rw [← heq]; exact List.mem_append_right _ ha
    obtain ⟨dlo, dhi, hd1, hd2, hchk⟩ := hU (v 2) (v 3) (by omega) v23 (hlt 3)
    simp only [checkUnitH, Bool.or_eq_true] at hchk
    have S1 : Sound N [1, 0] (extend N (2 ^ N - 1) 1 sig0) := sound_extend hpos S0
    have S2 : Sound N [v 2, 1, 0] (extend N (2 ^ N - 1) (v 2) (extend N (2 ^ N - 1) 1 sig0)) :=
      sound_extend hpos S1
    rcases hchk with (h | h) | h
    · rw [pr [v 6, v 5, v 4, v 3, v 2] [0] sig0 0 1 1 hv1.symm S0 (by simp) rfl
        (fun a ha => ⟨0, by simp at ha; rw [ha, hv0], by decide⟩)] at h
      exact absurd h (by decide)
    · rw [pr [v 6, v 5, v 4, v 3] [1, 0] _ 1 (v 2) 2 rfl S1 (by simp) rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨1, hv1.symm, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩)] at h
      exact absurd h (by decide)
    · have T2 : (1 + v 2) % N % N = [v 2, 1, 0].sum % N := by simp [Nat.add_comm]
      obtain ⟨-, h3, S3, T3⟩ := walkTopH hpos h hd1 hd2 S2 T2
        (pr [v 6, v 5, v 4] _ _ _ (v 3) 3 rfl S2 T2 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, hv1.symm, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      obtain ⟨-, h4, S4, T4⟩ := walkH hpos h3 (by omega) (hlt 4) S3 T3
        (pr [v 6, v 5] _ _ _ (v 4) 4 rfl S3 T3 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨3, rfl, by decide⟩
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, hv1.symm, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      obtain ⟨-, h5, S5, T5⟩ := walkH hpos h4 (by omega) (hlt 5) S4 T4
        (pr [v 6] _ _ _ (v 5) 5 rfl S4 T4 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, rfl, by decide⟩
          · exact ⟨3, rfl, by decide⟩
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, hv1.symm, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      exact walkLastH h5 (by omega) (hlt 6) rfl (pr [] _ _ _ (v 6) 6 rfl S5 T5 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, rfl, by decide⟩
          · exact ⟨4, rfl, by decide⟩
          · exact ⟨3, rfl, by decide⟩
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, hv1.symm, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
  · ------------- non-unit root -------------
    have hNR' : ¬ Rival N [v 6, v 5, v 4, v 3, v 2, v 1, 0] := by
      rw [← hv0]; exact hNR
    have pr : ∀ (pre l sig : List ℕ) (T : ℕ) (kx : Fin 7), Sound N l sig → T % N = l.sum % N →
        pre ++ v kx :: l = [v 6, v 5, v 4, v 3, v 2, v 1, 0] →
        (∀ a ∈ l, ∃ k : Fin 7, a = v k ∧ k ≠ kx) →
        pruneH N 0 0 (v 1) false l T (v kx) sig = false := by
      intro pre l sig T kx hS hT heq hl
      refine pruneH_false (halfOK (v kx) kx l rfl hl) (prune_false hpos hS hT
        (fun hr => hNR' (heq ▸ hr.append pre)) ?_ (fun h => absurd h (by decide)))
      intro a ha
      obtain ⟨k, rfl, hk⟩ := hl a ha
      rw [hsub]
      exact hgcd k kx hk
    obtain ⟨lo, hi, hl1, hl2, hchk⟩ := hR (v 1) (v 2) hg1 v12 (hlt 2) hgdvd
    simp only [checkRootH, Bool.or_eq_true] at hchk
    have S1 : Sound N [v 1, 0] (extend N (2 ^ N - 1) (v 1) sig0) := sound_extend hpos S0
    rcases hchk with h | h
    · rw [pr [v 6, v 5, v 4, v 3, v 2] [0] sig0 0 1 S0 (by simp) rfl
        (fun a ha => ⟨0, by simp at ha; rw [ha, hv0], by decide⟩)] at h
      exact absurd h (by decide)
    · have T1 : v 1 % N % N = [v 1, 0].sum % N := by simp
      obtain ⟨-, h2, S2, T2⟩ := walkTopH hpos h hl1 hl2 S1 T1
        (pr [v 6, v 5, v 4, v 3] _ _ _ 2 S1 T1 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨1, rfl, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      obtain ⟨-, h3, S3, T3⟩ := walkH hpos h2 (by omega) (hlt 3) S2 T2
        (pr [v 6, v 5, v 4] _ _ _ 3 S2 T2 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, rfl, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      obtain ⟨-, h4, S4, T4⟩ := walkH hpos h3 (by omega) (hlt 4) S3 T3
        (pr [v 6, v 5] _ _ _ 4 S3 T3 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨3, rfl, by decide⟩
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, rfl, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      obtain ⟨-, h5, S5, T5⟩ := walkH hpos h4 (by omega) (hlt 5) S4 T4
        (pr [v 6] _ _ _ 5 S4 T4 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, rfl, by decide⟩
          · exact ⟨3, rfl, by decide⟩
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, rfl, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))
      exact walkLastH h5 (by omega) (hlt 6) rfl (pr [] _ _ _ 6 S5 T5 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, rfl, by decide⟩
          · exact ⟨4, rfl, by decide⟩
          · exact ⟨3, rfl, by decide⟩
          · exact ⟨2, rfl, by decide⟩
          · exact ⟨1, rfl, by decide⟩
          · exact ⟨0, hv0.symm, by decide⟩))

end Seven

end MinModulusGap.AHCore
