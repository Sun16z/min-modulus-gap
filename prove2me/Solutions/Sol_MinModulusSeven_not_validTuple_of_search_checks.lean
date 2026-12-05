import Mathlib
import Definitions.Def_MinModulusValidTuple
import Definitions.Def_MinModulusSevenSearch

/-! Standalone soundness of the cyclic `n = 7` search (ported from `MinModulusGapC7Core`). -/

namespace MinModulusSeven

open Finset MinModulusMission

/-- `ValidTuple` is preserved under additive group isomorphisms. -/
lemma validTuple_comp_addEquiv {n : ℕ} {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {g : Fin n → G} (hg : ValidTuple g) :
    ValidTuple (fun i => e (g i)) := by
  intro k hk hsum
  apply hg k hk
  apply e.injective
  simpa [map_sum, map_nsmul] using hsum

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

/-- Multiplying by a coprime element preserves `Nat.gcd x.val N`. -/
lemma gcd_val_unit_mul {N : ℕ} [NeZero N] {u : ZMod N} (hu : Nat.gcd u.val N = 1) (x : ZMod N) :
    Nat.gcd (u * x).val N = Nat.gcd x.val N := by
  have hval : (u * x).val = (u.val * x.val) % N := ZMod.val_mul u x
  rw [hval, ← Nat.gcd_rec, Nat.gcd_comm]
  have hcop : Nat.Coprime u.val N := hu
  exact hcop.gcd_mul_left_cancel x.val

end MinModulusSeven

namespace MinModulusSeven.C7Core

open MinModulusSeven.C7Defs MinModulusMission

/-- `dot ks bs = ∑ kᵢ bᵢ`. -/
def dot : List ℕ → List ℕ → ℕ
  | k :: ks, b :: bs => k * b + dot ks bs
  | _, _ => 0

/-- Every set bit `r` of size-`j` entry is the residue of a `j`-element multiset of `l`. -/
def Sound (N : ℕ) (l : List ℕ) (sig : List ℕ) : Prop :=
  ∀ j r, (sig.getD j 0).testBit r = true →
    ∃ ks : List ℕ, ks.length = l.length ∧ ks.sum = j ∧ dot ks l % N = r % N

/-- `l` is invalid in its own size: a rival multiset of size `l.length` with the same sum. -/
def Rival (N : ℕ) (l : List ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length = l.length ∧ ks.sum = l.length ∧ (∃ k ∈ ks, k ≠ 1) ∧
    dot ks l % N = l.sum % N

theorem Rival.cons {N : ℕ} {l : List ℕ} (y : ℕ) (h : Rival N l) : Rival N (y :: l) := by
  obtain ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, hmod⟩ := h
  refine ⟨1 :: ks, by simp [hlen], by simp [hsum]; omega, ⟨k, List.mem_cons_of_mem _ hk, hk1⟩, ?_⟩
  show (1 * y + dot ks l) % N = (y + l.sum) % N
  rw [one_mul]
  exact Nat.ModEq.add_left y hmod

theorem Rival.append {N : ℕ} {l : List ℕ} (ys : List ℕ) (h : Rival N l) : Rival N (ys ++ l) := by
  induction ys with
  | nil => simpa using h
  | cons y ys ih => exact ih.cons y

theorem testBit_orRange {f : ℕ → ℕ} {n r : ℕ} (h : (orRange f n).testBit r = true) :
    ∃ t < n, (f t).testBit r = true := by
  induction n with
  | zero => simp [orRange] at h
  | succ n ih =>
    simp only [orRange, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨n, by omega, h⟩
    · obtain ⟨t, ht, h'⟩ := ih h
      exact ⟨t, by omega, h'⟩

/-- A set bit of a rotation comes from bit `r - k` (if `k ≤ r`) or bit `N - k + r`. -/
theorem testBit_rot {N mask b k r : ℕ} (h : (rot N mask b k).testBit r = true) :
    (k ≤ r ∧ b.testBit (r - k) = true) ∨ b.testBit (N - k + r) = true := by
  simp only [rot, Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h.1 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem sound_sig0 (N : ℕ) : Sound N [0] sig0 := by
  intro j r h
  have hj : j < 8 := by
    by_contra hj
    rw [sig0, List.getD_eq_default _ _ (by simp; omega)] at h
    simp at h
  rw [sig0, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate] at h
  have hr : r = 0 := by
    by_contra hr
    rw [Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hr)] at h
    exact absurd h (by decide)
  subst hr
  exact ⟨[j], rfl, by simp, by simp [dot]⟩

theorem sound_extend {N mask x : ℕ} {l sig : List ℕ} (hN : 0 < N) (hs : Sound N l sig) :
    Sound N (x :: l) (extend N mask x sig) := by
  intro j r h
  have hj : j < 8 := by
    by_contra hj
    rw [extend, List.getD_eq_default _ _ (by simp; omega)] at h
    simp at h
  rw [extend, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    List.getElem_range] at h
  obtain ⟨t, ht, h⟩ := testBit_orRange h
  have hk : (t * x) % N < N := Nat.mod_lt _ hN
  rcases testBit_rot h with ⟨hkr, h⟩ | h
  · obtain ⟨ks, hlen, hsum, hmod⟩ := hs _ _ h
    refine ⟨t :: ks, by simp [hlen], by simp [hsum]; omega, ?_⟩
    show (t * x + dot ks l) % N = r % N
    have h1 : t * x + dot ks l ≡ t * x % N + (r - t * x % N) [MOD N] :=
      (Nat.mod_modEq _ _).symm.add hmod
    rw [show t * x % N + (r - t * x % N) = r by omega] at h1
    exact h1
  · obtain ⟨ks, hlen, hsum, hmod⟩ := hs _ _ h
    refine ⟨t :: ks, by simp [hlen], by simp [hsum]; omega, ?_⟩
    show (t * x + dot ks l) % N = r % N
    have h1 : t * x + dot ks l ≡ t * x % N + (N - t * x % N + r) [MOD N] :=
      (Nat.mod_modEq _ _).symm.add hmod
    rw [show t * x % N + (N - t * x % N + r) = N + r by omega] at h1
    exact h1.trans (Nat.add_mod_left N r)

/-- A `true` `rival` gives a rival multiset of the new prefix in its own size. -/
theorem rival_spec {N m T x : ℕ} {l sig : List ℕ} (hN : 0 < N) (hs : Sound N l sig)
    (hm : l.length = m) (hT : T % N = l.sum % N) (h : rival N m T x sig = true) :
    Rival N (x :: l) := by
  simp only [rival, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨t, ht, ht1, h⟩ := h
  obtain ⟨ks, hlen, hsum, hmod⟩ := hs _ _ h
  refine ⟨t :: ks, by simp [hlen], by simp [hsum, hm]; omega,
    ⟨t, List.mem_cons_self, ht1⟩, ?_⟩
  show (t * x + dot ks l) % N = (x + l.sum) % N
  have hk : (t * x) % N < N := Nat.mod_lt _ hN
  have hmod' : dot ks l ≡ T + x + (N - t * x % N) [MOD N] := hmod.trans (Nat.mod_modEq _ _)
  have h1 : t * x + dot ks l ≡ t * x % N + (T + x + (N - t * x % N)) [MOD N] :=
    (Nat.mod_modEq _ _).symm.add hmod'
  rw [show t * x % N + (T + x + (N - t * x % N)) = N + (T + x) by omega] at h1
  have h2 : T + x ≡ l.sum + x [MOD N] := Nat.ModEq.add_right x hT
  have h3 := (h1.trans (Nat.add_mod_left N (T + x))).trans h2
  rw [Nat.add_comm l.sum x] at h3
  exact h3

theorem search_step {N mask e c g fuel T lo x : ℕ} {ur : Bool} {l sig : List ℕ}
    (h : search N mask e c g ur (fuel + 1) l T sig lo = true) (hx : lo ≤ x) (hxN : x < N) :
    prune N e c g ur l T x sig = true ∨
      (l.length + 1 < 7 ∧
        search N mask e c g ur fuel (x :: l) ((T + x) % N) (extend N mask x sig) (x + 1) = true) := by
  simp only [search, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at this
  exact this

theorem searchTop_step {N mask e c g fuel T lo hi x : ℕ} {ur : Bool} {l sig : List ℕ}
    (h : searchTop N mask e c g ur fuel l T sig lo hi = true) (hx : lo ≤ x) (hxh : x ≤ hi) :
    prune N e c g ur l T x sig = true ∨
      (l.length + 1 < 7 ∧
        search N mask e c g ur fuel (x :: l) ((T + x) % N) (extend N mask x sig) (x + 1) = true) := by
  simp only [searchTop, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  have := h (x - lo) (by omega)
  rw [show lo + (x - lo) = x by omega] at this
  exact this

theorem search_zero {N mask e c g T lo : ℕ} {ur : Bool} {l sig : List ℕ} :
    search N mask e c g ur 0 l T sig lo = false := rfl

theorem nonCanon_spec {N e c : ℕ} {s : List ℕ} (h : nonCanon N e c s = true) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ y ∈ s, a ≠ b ∧ y ≠ a ∧ y ≠ b ∧
      ∃ w, (w * subMod N b a) % N = 1 ∧ 2 ≤ (subMod N y a * w) % N ∧ (subMod N y a * w) % N < c := by
  simp only [nonCanon, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨a, ha, b, hb, ⟨hab, hw, y, hy, ⟨hya, hyb⟩, h2, hc⟩⟩ := h
  exact ⟨a, ha, b, hb, y, hy, hab, hya, hyb, _, hw, h2, hc⟩

theorem gcdBad_spec {N g x : ℕ} {l : List ℕ} (h : gcdBad N g x l = true) :
    ∃ a ∈ l, Nat.gcd (subMod N x a) N < g := by
  simpa [gcdBad] using h

/-! ### Part 2: affine normalization of a valid 7-tuple in `ZMod N` -/

section Normalize

open Finset

variable {N : ℕ} [NeZero N]

theorem subMod_val (x y : ZMod N) : subMod N x.val y.val = (x - y).val := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hc : ((subMod N x.val y.val : ℕ) : ZMod N) = x - y := by
    have hle : y.val % N ≤ N := (Nat.mod_lt _ hpos).le
    simp only [subMod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self,
      ZMod.natCast_zmod_val]
    ring
  have hlt : subMod N x.val y.val < N := Nat.mod_lt _ hpos
  rw [← hc, ZMod.val_natCast_of_lt hlt]

/-- Multiplication by a unit, as an additive automorphism. -/
noncomputable def mulEquivOfUnit (u : ZMod N) (hu : IsUnit u) : ZMod N ≃+ ZMod N where
  toFun x := u * x
  invFun x := (hu.unit⁻¹ : (ZMod N)ˣ) * x
  left_inv x := by simp only [← mul_assoc, hu.val_inv_mul, one_mul]
  right_inv x := by simp only [← mul_assoc, hu.mul_val_inv, one_mul]
  map_add' x y := mul_add u x y

omit [NeZero N] in
theorem validTuple_affine {n : ℕ} {g : Fin n → ZMod N} (hg : ValidTuple g) (p u : ZMod N)
    (hu : IsUnit u) : ValidTuple (fun i => u * (g i - p)) := by
  have h := validTuple_comp_addEquiv (mulEquivOfUnit u hu)
    (MinModulusSeven.validTuple_add_const hg (-p))
  simpa [mulEquivOfUnit, sub_eq_add_neg] using h

/-- Every `d` is a unit multiple of `gcd (d.val, N)`. -/
theorem exists_unit_mul_eq_gcd (d : ZMod N) :
    ∃ u : ZMod N, IsUnit u ∧ u * d = ((Nat.gcd d.val N : ℕ) : ZMod N) := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set G := Nat.gcd d.val N with hG
  have hGpos : 0 < G := Nat.gcd_pos_of_pos_right _ hpos
  set M := N / G with hM
  have hGM : G * M = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hMpos : 0 < M := Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hGpos
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hMpos⟩
  have hcop : (d.val / G).Coprime M := Nat.coprime_div_gcd_div_gcd hGpos
  have hdG : G * (d.val / G) = d.val := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hMN : M ∣ N := ⟨G, by rw [mul_comm]; exact hGM.symm⟩
  obtain ⟨U, hU⟩ := ZMod.unitsMap_surjective hMN (ZMod.unitOfCoprime _ hcop)⁻¹
  refine ⟨U, U.isUnit, ?_⟩
  -- in `ZMod M`, `U * (d.val / G) = 1`
  have hc : ((U : ZMod N).cast : ZMod M) = (((ZMod.unitOfCoprime _ hcop)⁻¹ : (ZMod M)ˣ) : ZMod M) := by
    have := congrArg Units.val hU
    rw [ZMod.unitsMap_def, Units.coe_map] at this
    simpa [ZMod.castHom_apply] using this
  have h1 : ((U : ZMod N).cast : ZMod M) * (((d.val / G : ℕ)) : ZMod M) = 1 := by
    rw [hc, ← ZMod.coe_unitOfCoprime _ hcop, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : (U : ZMod N).val * (d.val / G) ≡ 1 [MOD M] := by
    have h1' : (((U : ZMod N).val * (d.val / G) : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by
      rw [Nat.cast_mul, ← ZMod.cast_eq_val, Nat.cast_one]; exact h1
    exact (ZMod.natCast_eq_natCast_iff' _ _ M).mp h1'
  have h3 : G * ((U : ZMod N).val * (d.val / G)) ≡ G * 1 [MOD G * M] :=
    Nat.ModEq.mul_left' G h2
  rw [hGM] at h3
  have h4 : ((G * ((U : ZMod N).val * (d.val / G)) : ℕ) : ZMod N) = ((G * 1 : ℕ) : ZMod N) :=
    (ZMod.natCast_eq_natCast_iff' _ _ N).mpr h3
  calc (U : ZMod N) * d = (((U : ZMod N).val * d.val : ℕ) : ZMod N) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    _ = ((G * ((U : ZMod N).val * (d.val / G)) : ℕ) : ZMod N) := by
        congr 1; nth_rewrite 1 [← hdG]; ring
    _ = (G : ZMod N) := by rw [h4]; simp

/-- Units do not change `gcd (·.val, N)`. -/
theorem gcd_val_unit_mul (u d : ZMod N) (hu : IsUnit u) :
    Nat.gcd (u * d).val N = Nat.gcd d.val N := by
  have hpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hcop : u.val.Coprime N := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu
  rw [ZMod.val_mul, ← Nat.gcd_rec, Nat.gcd_comm, Nat.Coprime.gcd_mul_left_cancel _ hcop]

end Normalize

/-! ### Part 3: the canonical normal form -/

section Canonical

variable {N : ℕ} [NeZero N]

theorem exists_sorted {g : Fin 7 → ZMod N} (hinj : Function.Injective g) (hg : ValidTuple g) :
    ∃ σ : Equiv.Perm (Fin 7), ValidTuple (g ∘ σ) ∧ StrictMono (fun i => (g (σ i)).val) := by
  refine ⟨Tuple.sort (fun i => (g i).val), MinModulusSeven.validTuple_comp_perm hg _, ?_⟩
  have hmono : Monotone ((fun i => (g i).val) ∘ Tuple.sort (fun i => (g i).val)) :=
    Tuple.monotone_sort _
  exact hmono.strictMono_of_injective
    (fun i j hij => (Tuple.sort _).injective (hinj (ZMod.val_injective N hij)))

theorem exists_third (i0 j0 : Fin 7) : ∃ k : Fin 7, k ≠ i0 ∧ k ≠ j0 := by
  classical
  have hc : ({i0, j0} : Finset (Fin 7)).card < (Finset.univ : Finset (Fin 7)).card := by
    calc ({i0, j0} : Finset (Fin 7)).card ≤ 2 := Finset.card_le_two
      _ < 7 := by norm_num
      _ = _ := by simp
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact ⟨k, hk.1, hk.2⟩

/-- **Normal form.** A valid injective 7-tuple can be moved (by an affine map and a reordering)
to a valid tuple `s` with strictly increasing values, `s 0 = 0`, and either
* (unit root) `s 1 = 1` and the third value `(s 2).val` is minimal over all affine
  normalizations sending two entries to `0, 1`; or
* (non-unit root) `(s 1).val = G > 1` divides `N`, and `G` is the least `gcd` of a difference
  with `N`. -/
theorem normalize (hN1 : 1 < N) {g : Fin 7 → ZMod N} (hinj : Function.Injective g)
    (hg : ValidTuple g) :
    ∃ s : Fin 7 → ZMod N, ValidTuple s ∧ StrictMono (fun i => (s i).val) ∧ (s 0).val = 0 ∧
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
    obtain ⟨k0, hk0i, hk0j⟩ := exists_third i0 j0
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
    obtain ⟨σ, hs, hsm⟩ := exists_sorted htinj ht
    have hs0 : (t (σ 0)).val = 0 := sort0 t σ p hsm htp
    refine ⟨t ∘ σ, hs, hsm, hs0, Or.inl ⟨?_, ?_⟩⟩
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
    obtain ⟨σ, hs, hsm⟩ := exists_sorted htinj ht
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
    refine ⟨t ∘ σ, hs, hsm, hs0, Or.inr ⟨?_, ?_, ?_⟩⟩
    · simp only [Function.comp]; rw [hs1]; omega
    · simp only [Function.comp]; rw [hs1, ← hG0]; exact Nat.gcd_dvd_right _ _
    · intro i j hij
      simp only [Function.comp]; rw [hs1]
      exact hgcd (σ i) (σ j) (fun h => hij (σ.injective h))

end Canonical

/-! ### Part 4: following the normal form through the search -/

section Walk

variable {N : ℕ} [NeZero N]

theorem not_rival_full {s : Fin 7 → ZMod N} (hs : ValidTuple s) :
    ¬ Rival N [(s 6).val, (s 5).val, (s 4).val, (s 3).val, (s 2).val, (s 1).val, (s 0).val] := by
  rintro ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, hmod⟩
  obtain ⟨k6, k5, k4, k3, k2, k1, k0, rfl⟩ :
      ∃ k6 k5 k4 k3 k2 k1 k0, ks = [k6, k5, k4, k3, k2, k1, k0] := by
    match ks, hlen with
    | [a, b, c, d, e, f, g'], _ => exact ⟨a, b, c, d, e, f, g', rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [dot, List.sum_cons, List.sum_nil] at hmod
  obtain ⟨K, hK⟩ : ∃ K : Fin 7 → ℕ, K = ![k0, k1, k2, k3, k4, k5, k6] := ⟨_, rfl⟩
  have K0 : K 0 = k0 := by rw [hK]; rfl
  have K1 : K 1 = k1 := by rw [hK]; rfl
  have K2 : K 2 = k2 := by rw [hK]; rfl
  have K3 : K 3 = k3 := by rw [hK]; rfl
  have K4 : K 4 = k4 := by rw [hK]; rfl
  have K5 : K 5 = k5 := by rw [hK]; rfl
  have K6 : K 6 = k6 := by rw [hK]; rfl
  have hKsum : ∑ i, K i = 7 := by
    rw [Fin.sum_univ_seven, K0, K1, K2, K3, K4, K5, K6]; omega
  have hKval : ∑ i, K i • s i = ∑ i, s i := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ N).mpr hmod
    push_cast [ZMod.natCast_zmod_val] at hc
    rw [Fin.sum_univ_seven, Fin.sum_univ_seven, K0, K1, K2, K3, K4, K5, K6]
    simp only [nsmul_eq_mul]
    linear_combination hc
  have hall := hs K hKsum hKval
  have e0 := K0 ▸ hall 0
  have e1 := K1 ▸ hall 1
  have e2 := K2 ▸ hall 2
  have e3 := K3 ▸ hall 3
  have e4 := K4 ▸ hall 4
  have e5 := K5 ▸ hall 5
  have e6 := K6 ▸ hall 6
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

omit [NeZero N] in
theorem prune_false {e c g T x : ℕ} {ur : Bool} {l sig : List ℕ} (hN : 0 < N)
    (hS : Sound N l sig) (hT : T % N = l.sum % N) (hR : ¬ Rival N (x :: l))
    (hG : ∀ a ∈ l, g ≤ Nat.gcd (subMod N x a) N)
    (hC : ur = true → nonCanon N e c (x :: l) = false) :
    prune N e c g ur l T x sig = false := by
  have h1 : rival N l.length T x sig = false := by
    cases h : rival N l.length T x sig
    · rfl
    · exact absurd (rival_spec hN hS rfl hT h) hR
  have h2 : gcdBad N g x l = false := by
    cases h : gcdBad N g x l
    · rfl
    · obtain ⟨a, ha, hlt⟩ := gcdBad_spec h
      exact absurd (hG a ha) (by omega)
  have h3 : (ur && nonCanon N e c (x :: l)) = false := by
    cases ur
    · rfl
    · simp [hC rfl]
  simp only [prune, h1, h2, h3, Bool.or_false]

omit [NeZero N] in
theorem walk {mask e c g fuel T lo x : ℕ} {ur : Bool} {l sig : List ℕ} (hN : 0 < N)
    (h : search N mask e c g ur (fuel + 1) l T sig lo = true) (hx : lo ≤ x) (hxN : x < N)
    (hS : Sound N l sig) (hT : T % N = l.sum % N) (hP : prune N e c g ur l T x sig = false) :
    l.length + 1 < 7 ∧
      search N mask e c g ur fuel (x :: l) ((T + x) % N) (extend N mask x sig) (x + 1) = true ∧
      Sound N (x :: l) (extend N mask x sig) ∧ (T + x) % N % N = (x :: l).sum % N := by
  rcases search_step h hx hxN with hp | ⟨hlen, hs⟩
  · rw [hP] at hp; exact absurd hp (by decide)
  · refine ⟨hlen, hs, sound_extend hN hS, ?_⟩
    rw [Nat.mod_mod, List.sum_cons, Nat.add_comm x]
    exact Nat.ModEq.add_right x hT

omit [NeZero N] in
theorem walkTop {mask e c g fuel T lo hi x : ℕ} {ur : Bool} {l sig : List ℕ} (hN : 0 < N)
    (h : searchTop N mask e c g ur fuel l T sig lo hi = true) (hx : lo ≤ x) (hxh : x ≤ hi)
    (hS : Sound N l sig) (hT : T % N = l.sum % N) (hP : prune N e c g ur l T x sig = false) :
    l.length + 1 < 7 ∧
      search N mask e c g ur fuel (x :: l) ((T + x) % N) (extend N mask x sig) (x + 1) = true ∧
      Sound N (x :: l) (extend N mask x sig) ∧ (T + x) % N % N = (x :: l).sum % N := by
  rcases searchTop_step h hx hxh with hp | ⟨hlen, hs⟩
  · rw [hP] at hp; exact absurd hp (by decide)
  · refine ⟨hlen, hs, sound_extend hN hS, ?_⟩
    rw [Nat.mod_mod, List.sum_cons, Nat.add_comm x]
    exact Nat.ModEq.add_right x hT

omit [NeZero N] in
theorem walkLast {mask e c g T lo x : ℕ} {ur : Bool} {l sig : List ℕ}
    (h : search N mask e c g ur 1 l T sig lo = true) (hx : lo ≤ x) (hxN : x < N)
    (hlen : l.length = 6) (hP : prune N e c g ur l T x sig = false) : False := by
  rcases search_step h hx hxN with hp | ⟨hl, -⟩
  · rw [hP] at hp; exact absurd hp (by decide)
  · omega

/-- **Soundness of the cyclic `n = 7` checks for one modulus `N`.** -/
theorem not_validTuple_of_checks (hN8 : 8 ≤ N) (e : ℕ)
    (hU : ∀ c d, 2 ≤ c → c < d → d < N →
      ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit N e c dlo dhi = true)
    (hR : ∀ g x, 1 < g → g < x → x < N → g ∣ N →
      ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot N g lo hi = true)
    (g0 : Fin 7 → ZMod N) (hinj0 : Function.Injective g0) : ¬ ValidTuple g0 := by
  intro hg0
  have hpos : 0 < N := by omega
  obtain ⟨s, hs, hsm, hs0, hcase⟩ := normalize (by omega) hinj0 hg0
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
      intro lst hmem
      cases h : nonCanon N e (v 2) lst
      · rfl
      · obtain ⟨a, ha, b, hb, y, hy, hab, hya, hyb, w, hw, h2, hc⟩ := nonCanon_spec h
        obtain ⟨ka, rfl⟩ := hmem a ha
        obtain ⟨kb, rfl⟩ := hmem b hb
        obtain ⟨ky, rfl⟩ := hmem y hy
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
    have hG1 : ∀ x (l : List ℕ), ∀ a ∈ l, 1 ≤ Nat.gcd (subMod N x a) N :=
      fun _ _ _ _ => Nat.gcd_pos_of_pos_right _ hpos
    have pr : ∀ (pre l sig : List ℕ) (T x : ℕ), Sound N l sig → T % N = l.sum % N →
        pre ++ x :: l = [v 6, v 5, v 4, v 3, v 2, 1, 0] →
        prune N e (v 2) 1 true l T x sig = false := by
      intro pre l sig T x hS hT heq
      refine prune_false hpos hS hT (fun hr => hNR' (heq ▸ hr.append pre)) (hG1 x l)
        (fun _ => hC _ (fun a ha => memFull a ?_))
      rw [← heq]; exact List.mem_append_right _ ha
    obtain ⟨dlo, dhi, hd1, hd2, hchk⟩ := hU (v 2) (v 3) (by omega) v23 (hlt 3)
    simp only [checkUnit, Bool.or_eq_true] at hchk
    have S1 : Sound N [1, 0] (extend N (2 ^ N - 1) 1 sig0) := sound_extend hpos S0
    have S2 : Sound N [v 2, 1, 0] (extend N (2 ^ N - 1) (v 2) (extend N (2 ^ N - 1) 1 sig0)) :=
      sound_extend hpos S1
    rcases hchk with ((h | h) | h) | h
    · exact hNR' (by
        have := (rival_spec hpos S0 rfl (by simp) h).append [v 6, v 5, v 4, v 3, v 2]
        simpa using this)
    · exact hNR' (by
        have := (rival_spec hpos S1 rfl (by simp) h).append [v 6, v 5, v 4, v 3]
        simpa using this)
    · rw [hC _ (fun a ha => memFull a (by simp at ha ⊢; tauto))] at h
      exact absurd h (by decide)
    · obtain ⟨-, h3, S3, T3⟩ := walkTop hpos h hd1 hd2 S2 (by simp [Nat.add_comm])
        (pr [v 6, v 5, v 4] _ _ _ _ S2 (by simp [Nat.add_comm]) rfl)
      obtain ⟨-, h4, S4, T4⟩ := walk hpos h3 (by omega) (hlt 4) S3 T3
        (pr [v 6, v 5] _ _ _ _ S3 T3 rfl)
      obtain ⟨-, h5, S5, T5⟩ := walk hpos h4 (by omega) (hlt 5) S4 T4
        (pr [v 6] _ _ _ _ S4 T4 rfl)
      exact walkLast h5 (by omega) (hlt 6) rfl (pr [] _ _ _ _ S5 T5 rfl)
  · ------------- non-unit root -------------
    have hNR' : ¬ Rival N [v 6, v 5, v 4, v 3, v 2, v 1, 0] := by
      rw [← hv0]; exact hNR
    have pr : ∀ (pre l sig : List ℕ) (T : ℕ) (kx : Fin 7), Sound N l sig → T % N = l.sum % N →
        pre ++ v kx :: l = [v 6, v 5, v 4, v 3, v 2, v 1, 0] →
        (∀ a ∈ l, ∃ k : Fin 7, a = v k ∧ v k < v kx) →
        prune N 0 0 (v 1) false l T (v kx) sig = false := by
      intro pre l sig T kx hS hT heq hl
      refine prune_false hpos hS hT (fun hr => hNR' (heq ▸ hr.append pre)) ?_
        (fun h => absurd h (by decide))
      intro a ha
      obtain ⟨k, rfl, hk⟩ := hl a ha
      rw [hsub]
      exact hgcd k kx (fun h => by rw [h] at hk; omega)
    obtain ⟨lo, hi, hl1, hl2, hchk⟩ := hR (v 1) (v 2) hg1 v12 (hlt 2) hgdvd
    simp only [checkRoot, Bool.or_eq_true] at hchk
    have S1 : Sound N [v 1, 0] (extend N (2 ^ N - 1) (v 1) sig0) := sound_extend hpos S0
    rcases hchk with h | h
    · exact hNR' (by
        have := (rival_spec hpos S0 rfl (by simp) h).append [v 6, v 5, v 4, v 3, v 2]
        simpa using this)
    · have T1 : v 1 % N % N = [v 1, 0].sum % N := by simp
      obtain ⟨-, h2, S2, T2⟩ := walkTop hpos h hl1 hl2 S1 T1
        (pr [v 6, v 5, v 4, v 3] _ _ _ 2 S1 T1 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl
          · exact ⟨1, rfl, v12⟩
          · exact ⟨0, hv0.symm, by omega⟩))
      obtain ⟨-, h3, S3, T3⟩ := walk hpos h2 (by omega) (hlt 3) S2 T2
        (pr [v 6, v 5, v 4] _ _ _ 3 S2 T2 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl
          · exact ⟨2, rfl, v23⟩
          · exact ⟨1, rfl, by omega⟩
          · exact ⟨0, hv0.symm, by omega⟩))
      obtain ⟨-, h4, S4, T4⟩ := walk hpos h3 (by omega) (hlt 4) S3 T3
        (pr [v 6, v 5] _ _ _ 4 S3 T3 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl
          · exact ⟨3, rfl, v34⟩
          · exact ⟨2, rfl, by omega⟩
          · exact ⟨1, rfl, by omega⟩
          · exact ⟨0, hv0.symm, by omega⟩))
      obtain ⟨-, h5, S5, T5⟩ := walk hpos h4 (by omega) (hlt 5) S4 T4
        (pr [v 6] _ _ _ 5 S4 T4 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact ⟨4, rfl, v45⟩
          · exact ⟨3, rfl, by omega⟩
          · exact ⟨2, rfl, by omega⟩
          · exact ⟨1, rfl, by omega⟩
          · exact ⟨0, hv0.symm, by omega⟩))
      exact walkLast h5 (by omega) (hlt 6) rfl (pr [] _ _ _ 6 S5 T5 rfl (by
          intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨5, rfl, v56⟩
          · exact ⟨4, rfl, by omega⟩
          · exact ⟨3, rfl, by omega⟩
          · exact ⟨2, rfl, by omega⟩
          · exact ⟨1, rfl, by omega⟩
          · exact ⟨0, hv0.symm, by omega⟩))

end Walk

end MinModulusSeven.C7Core

namespace MinModulusSeven

/-- A valid tuple has distinct entries: if `g i = g j` with `i ≠ j`, moving the multiplicity of
`j` onto `i` gives a second multiplicity vector with the same size and sum. -/
theorem injective_of_validTuple {n : ℕ} {G : Type*} [AddCommGroup G] {g : Fin n → G}
    (hg : MinModulusMission.ValidTuple g) : Function.Injective g := by
  classical
  intro i j hij
  by_contra hne
  let k : Fin n → ℕ := fun t => if t = i then 2 else if t = j then 0 else 1
  have hk : ∀ t, k t + (if t = j then 1 else 0) = 1 + (if t = i then 1 else 0) := by
    intro t
    by_cases hti : t = i
    · subst hti; simp [k, hne]
    · by_cases htj : t = j
      · subst htj; simp [k, hti]
      · simp [k, hti, htj]
  have hsum : ∑ t, k t = n := by
    have := congrArg (fun f : Fin n → ℕ => ∑ t, f t) (funext hk)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hws : ∑ t, k t • g t = ∑ t, g t := by
    have := congrArg (fun f : Fin n → ℕ => ∑ t, f t • g t) (funext hk)
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [hij] at this
    exact add_right_cancel this
  have := hg k hsum hws j
  simp [k, Ne.symm hne] at this

end MinModulusSeven

open MinModulusSeven.C7Defs in
theorem solution {N : ℕ} (hN8 : 8 ≤ N) (e : ℕ)
    (hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < N →
      ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit N e c dlo dhi = true)
    (hR : ∀ r x : ℕ, 1 < r → r < x → x < N → r ∣ N →
      ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot N r lo hi = true)
    (g : Fin 7 → ZMod N) : ¬ MinModulusMission.ValidTuple g := by
  have : NeZero N := ⟨by omega⟩
  intro hg
  exact MinModulusSeven.C7Core.not_validTuple_of_checks hN8 e hU hR g
    (MinModulusSeven.injective_of_validTuple hg) hg
