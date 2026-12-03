import MinModulusGapN6Core

/-!
# A-Type Constructions, Four-Point Doubling Obstruction, and Reverse-Folding Rigidity

This module establishes unconditional results on the A-type constructions and reverse-folding
obstructions for Conjecture 1 of José A. R. Fonollosa (arXiv:2607.08366):

1. **All-`n` A-Type Constructions** (`mersenne_coin_rigidity`, `binary_tuple_valid`,
   `odd_candidate_valid`, `mersenne_construction`, `crt_tuple_valid`, `even_candidate_valid`,
   `even_candidate_no_half_turn`, `even_construction`):
   - For every `m ≥ 2` (in particular every odd `n ≥ 3`), `{2^i - 1 : 0 ≤ i < m}` is a valid
     antipodal-free `m`-subset of `ZMod (2^m - 1)`.
   - For every odd `m ≥ 3` (i.e. every even `n = m + 1 ≥ 4`),
     `{0, 1} ∪ {2^m - 2^j : 1 ≤ j ≤ m - 1}` is a valid antipodal-free `n`-subset of
     `ZMod (2^n - 2)`.

2. **Graded-Folding Endpoint Reductions** (`even_gap_only_at_endpoint`, `graded_interval_endpoint`):
   Conditional on the even-size A-type lower bound, the only obstruction to the graded bound
   for even terminal size `s ≥ 4` is whether `M = 2^s - 2` admits a valid one-step lift.

3. **General Four-Point Doubling Obstruction** (`four_point_doubling_obstruction`,
   `zmod_four_point_doubling_obstruction`):
   In any additive commutative group `G` (and specifically for any one-step lift
   `ZMod (4 * h) → ZMod (2 * h)`), if a base set contains four distinct points `d, a, b, c`
   with `2 • (d - b) + h = a - b` and `2 • (a - b) + h = c - b` in `ZMod (2 * h)`, then `d`
   cannot be the duplicated point of any valid one-step lift.

4. **Non-Liftability of the Even A-Type Family** (`crtEvenSet_no_lift`,
   `even_construction_no_lift`, `even_construction_affine_no_lift`):
   For every `m ≥ 3`, the even A-type construction in `ZMod (2 * (2^m - 1))` and every invertible
   affine image of it admit no valid one-step lift in `ZMod (4 * (2^m - 1))`.

5. **Mersenne Over-Folding Obstruction & Step-1 Rigidity**
   (`canonical_binary_not_valid_of_lt_two_pow`, `canonical_binary_shifted_not_valid_of_lt_two_pow`,
   `mersenne_one_step_lift_rigid`):
   - For every `1 ≤ k < n < 2^k` (i.e. `k > ⌊log₂ n⌋`), the canonical binary `n`-tuple
     `{2^i - 1 : 0 ≤ i < n}` in `ZMod (2^n - 2^k)` is not valid.
   - For every `m ≥ 3`, every valid one-step lift of the Mersenne construction
     `{2^i : 0 ≤ i < m} ⊆ ZMod (2^m - 1)` to `ZMod (2 * (2^m - 1))` has all non-duplicated
     elements in the same parity class mod 2 (hence is affinely equivalent to the canonical
     binary lift `{2^i : 0 ≤ i < m + 1}`).
-/

open Finset
open scoped BigOperators

namespace MinModulusGap.FoldObs

/-! ### Section 1: Valid-tuple / Finset bridge and A-type constructions -/

private lemma validTuple_to_isValidMod {N n : ℕ} {g : Fin n → ZMod N} (hg : ValidTuple g) :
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

abbrev mersenneMod (m : ℕ) := 2 ^ m - 1
def binWeight {m : ℕ} (i : Fin m) : ℕ := 2 ^ i.val

private lemma mersenneMod_pos {m : ℕ} (hm : 2 ≤ m) : 0 < mersenneMod m := by
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 0 < m by omega)
  dsimp [mersenneMod]; omega

private lemma coprime_two_mersenne {m : ℕ} (hm : 2 ≤ m) : Nat.Coprime 2 (mersenneMod m) := by
  apply Nat.coprime_two_left.mpr
  apply Nat.odd_iff.mpr
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  dsimp [mersenneMod]; rw [pow_succ]
  have := Nat.two_pow_pos j
  omega

private lemma coprime_four_mersenne {m : ℕ} (hm : 2 ≤ m) : Nat.Coprime 4 (mersenneMod m) := by
  have h2 := coprime_two_mersenne hm
  simpa [show (4 : ℕ) = 2 * 2 by rfl] using h2.mul_left h2

private lemma binWeight_sum (m : ℕ) : ∑ i : Fin m, binWeight i = mersenneMod m := by
  unfold binWeight
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i)]
  simpa using Nat.geomSum_eq (by decide : 2 ≤ 2) m

private lemma two_pow_m_eq_one (m : ℕ) : (2 : ZMod (mersenneMod m)) ^ m = 1 := by
  have h := ZMod.natCast_self (mersenneMod m)
  simp only [mersenneMod, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, sub_eq_zero] at h
  exact h

private lemma binWeight_add {m : ℕ} [NeZero m] (i j : Fin m) :
    (binWeight (i + j) : ZMod (mersenneMod m)) =
      binWeight i * (binWeight j : ZMod (mersenneMod m)) := by
  simp only [binWeight, Nat.cast_pow, Nat.cast_ofNat, Fin.val_add, ← pow_add]
  conv_rhs =>
    rw [← Nat.mod_add_div (i.val + j.val) m, pow_add, pow_mul, two_pow_m_eq_one, one_pow, mul_one]

/-- A nonempty zero-sum made of at most `m` binary coins modulo `2^m - 1` uses each denomination
exactly once. -/
theorem mersenne_coin_rigidity {m : ℕ} (hm : 2 ≤ m) (k : Fin m → ℕ)
    (hpos : 0 < ∑ i, k i) (hsize : ∑ i, k i ≤ m)
    (hz : ∑ i, (k i : ZMod (mersenneMod m)) * (binWeight i : ZMod (mersenneMod m)) = 0) :
    ∀ i, k i = 1 := by
  let : NeZero m := ⟨by omega⟩
  let M := mersenneMod m
  have hM : 0 < M := mersenneMod_pos hm
  let row (j : Fin m) := ∑ i, k i * binWeight (i + j)
  have lower (j : Fin m) : M ≤ row j := by
    have hdiv : M ∣ row j := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simp only [row, Nat.cast_sum, Nat.cast_mul, binWeight_add, ← mul_assoc,
        ← Finset.sum_mul, hz, zero_mul, M]
    have hle : ∑ i, k i ≤ row j := Finset.sum_le_sum fun i _ =>
      Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    exact Nat.le_of_dvd (by omega) hdiv
  have total : ∑ j, row j = (∑ i, k i) * M := by
    dsimp only [row]
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    congr 1
    exact (Equiv.sum_comp (Equiv.addLeft i) binWeight).trans (binWeight_sum m)
  have eqsum : ∑ _ : Fin m, M = ∑ j, row j := by
    rw [total]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin m))) (fun j _ => lower j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, total] at h
    exact le_antisymm h (Nat.mul_le_mul_right M hsize)
  have rows := (Finset.sum_eq_sum_iff_of_le (fun j _ => lower j)).mp eqsum
  have small (i : Fin m) : k i ≤ 1 := by
    let last : Fin m := ⟨m - 1, by omega⟩
    let j := last - i
    have hrow := rows j (mem_univ _)
    have hone : k i * binWeight (i + j) ≤ row j :=
      Finset.single_le_sum (fun a _ => Nat.zero_le (k a * binWeight (a + j))) (mem_univ i)
    have hj : i + j = last := by dsimp [j]; abel
    rw [hj, ← hrow] at hone
    have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    change k i * 2 ^ (m - 1) ≤ 2 ^ m - 1 at hone
    by_contra! hk
    have hl : 2 * 2 ^ (m - 1) ≤ k i * 2 ^ (m - 1) := Nat.mul_le_mul_right _ hk
    rw [← hpow] at hl
    have := Nat.two_pow_pos m
    omega
  have hcount : ∑ i, k i = m := by
    rw [total] at eqsum
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at eqsum
    exact Nat.eq_of_mul_eq_mul_right hM eqsum.symm
  have hone : ∑ i, k i = ∑ _ : Fin m, (1 : ℕ) := by simpa using hcount
  exact fun i => (Finset.sum_eq_sum_iff_of_le (fun a _ => small a)).mp hone i (mem_univ i)

private lemma binWeight_sum_cast (m : ℕ) :
    ∑ i : Fin m, (binWeight i : ZMod (mersenneMod m)) = 0 := by
  rw [← Nat.cast_sum, binWeight_sum, ZMod.natCast_self]

/-- The unshifted binary family `{2^i : 0 ≤ i < m}` is valid modulo `2^m - 1`. -/
theorem binary_tuple_valid {m : ℕ} (hm : 2 ≤ m) :
    ValidTuple (fun i : Fin m => (binWeight i : ZMod (mersenneMod m))) := by
  intro k hsize hsum
  apply mersenne_coin_rigidity hm k (by omega) hsize.le
  simpa only [nsmul_eq_mul, binWeight_sum_cast] using hsum

/-- The shifted odd-size A-type candidate `{2^i - 1 : 0 ≤ i < m}` is valid modulo `2^m - 1`. -/
theorem odd_candidate_valid {m : ℕ} (hm : 2 ≤ m) :
    ValidTuple (fun i : Fin m => (2 : ZMod (mersenneMod m)) ^ i.val - 1) := by
  simpa [binWeight, sub_eq_add_neg] using N6Core.validTuple_add_const (binary_tuple_valid hm) (-1)

/-- For every `m ≥ 2`, `ZMod (2^m - 1)` contains a valid antipodal-free `m`-subset. -/
theorem mersenne_construction {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : Finset (ZMod (2 ^ m - 1)), #A = m ∧ IsValidMod A ∧
      ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y := by
  let f := fun i : Fin m => (binWeight i : ZMod (mersenneMod m))
  obtain ⟨hc, hv⟩ := validTuple_to_isValidMod (binary_tuple_valid hm)
  refine ⟨univ.image f, hc, hv, ?_⟩
  intro x _ y _ h
  rw [two_nsmul, ← two_mul] at h
  have hu : IsUnit (2 : ZMod (mersenneMod m)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr (coprime_two_mersenne hm)
  exact sub_eq_zero.mp (hu.mul_right_inj.mp (h.trans (mul_zero _).symm))

abbrev CRTGroup (m : ℕ) := ZMod 2 × ZMod (mersenneMod m)

def crtTuple (m : ℕ) : Fin (m + 1) → CRTGroup m :=
  Fin.cases 0 (fun i => (1, (binWeight i : ZMod (mersenneMod m))))

/-- The even-size A-type family in Chinese remainder coordinates `ZMod 2 × ZMod (2^m - 1)`. -/
theorem crt_tuple_valid {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    ValidTuple (crtTuple m) := by
  intro k hsize hsum
  let t := ∑ i : Fin m, k i.succ
  have hlen : k 0 + t = m + 1 := by rwa [Fin.sum_univ_succ] at hsize
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := crtTuple m)] at hsum
  simp only [crtTuple, Fin.cases_zero, Fin.cases_succ, nsmul_zero, zero_add] at hsum
  have hfst := congrArg Prod.fst hsum
  have hsnd := congrArg Prod.snd hsum
  simp only [Prod.fst_sum] at hfst
  change (∑ i : Fin m, k i.succ • (1 : ZMod 2)) = ∑ _ : Fin m, (1 : ZMod 2) at hfst
  simp only [nsmul_eq_mul, mul_one, sum_const,
    card_univ, Fintype.card_fin, ← Nat.cast_sum] at hfst
  have hpar : t % 2 = m % 2 := (ZMod.natCast_eq_natCast_iff _ _ 2).mp hfst
  have hmpar := Nat.odd_iff.mp hodd
  have hall := mersenne_coin_rigidity hm (fun i => k i.succ)
    (show 0 < t by omega) (show t ≤ m by omega) (by
      simp only [Prod.snd_sum] at hsnd
      change (∑ i : Fin m, k i.succ • (binWeight i : ZMod (mersenneMod m))) =
        ∑ i : Fin m, (binWeight i : ZMod (mersenneMod m)) at hsnd
      simpa only [nsmul_eq_mul, binWeight_sum_cast] using hsnd)
  have ht : t = m := by simp [t, hall]
  exact Fin.cases (by omega) hall

private lemma two_pow_lt_mersenne {m : ℕ} (hm : 2 ≤ m) (i : Fin m) :
    2 ^ i.val < mersenneMod m := by
  have h1 : 2 ≤ 2 ^ (m - 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (show i.val ≤ m - 1 by omega)
  dsimp [mersenneMod]; omega

private lemma crt_second_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (fun i => (crtTuple m i).2) := by
  have nz (i : Fin m) : (binWeight i : ZMod (mersenneMod m)) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
    have hle := Nat.le_of_dvd (Nat.two_pow_pos i.val) hd
    exact (two_pow_lt_mersenne hm i).not_ge hle
  have inj (i j : Fin m) (h : (binWeight i : ZMod (mersenneMod m)) = binWeight j) : i = j := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mp h
    have : binWeight i = binWeight j := by
      simpa only [Nat.ModEq, binWeight, Nat.mod_eq_of_lt (two_pow_lt_mersenne hm i),
        Nat.mod_eq_of_lt (two_pow_lt_mersenne hm j)] using he
    exact Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) this)
  intro i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp
  · exact fun h => False.elim (nz b h.symm)
  · exact fun h => False.elim (nz a h)
  · exact fun h => congrArg Fin.succ (inj a b h)

/-- For every odd `m ≥ 3`, `ZMod (2 * (2^m - 1))` contains a valid antipodal-free `(m + 1)`-subset. -/
theorem even_construction {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    ∃ A : Finset (ZMod (2 * (2 ^ m - 1))), #A = m + 1 ∧ IsValidMod A ∧
      ∀ x ∈ A, ∀ y ∈ A, 2 • (x - y) = 0 → x = y := by
  classical
  let e := (ZMod.chineseRemainder (coprime_two_mersenne hm)).toAddEquiv.symm
  let g := fun i => e (crtTuple m i)
  obtain ⟨hc, hv⟩ := validTuple_to_isValidMod
    (validTuple_comp_addEquiv e (crt_tuple_valid hm hodd))
  refine ⟨univ.image g, hc, hv, ?_⟩
  intro x hx y hy hxy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have he := congrArg e.symm hxy
  simp only [map_nsmul, map_sub, map_zero, g, AddEquiv.symm_apply_apply] at he
  have hs := congrArg Prod.snd he
  change 2 • ((crtTuple m i).2 - (crtTuple m j).2) = 0 at hs
  rw [two_nsmul, ← two_mul] at hs
  have hu : IsUnit (2 : ZMod (mersenneMod m)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr (coprime_two_mersenne hm)
  have hdiff := hu.mul_right_inj.mp (hs.trans (mul_zero _).symm)
  exact congrArg g (crt_second_injective hm (sub_eq_zero.mp hdiff))

/-- The even A-type candidate in the original coordinates:
`{0, 1} ∪ {2^m - 2^j : 1 ≤ j ≤ m - 1} ⊆ ZMod (2 * (2^m - 1))`. -/
def evenCandidate (m : ℕ) : Fin (m + 1) → ZMod (2 * mersenneMod m) :=
  Fin.cases 1 (fun i => if i.val = 0 then 0 else 2 ^ m - 2 ^ i.val)

private lemma evenCandidate_crt {m : ℕ} (hm : 2 ≤ m) (i : Fin (m + 1)) :
    (ZMod.chineseRemainder (coprime_two_mersenne hm)) (1 - evenCandidate m i) = crtTuple m i := by
  let e := ZMod.chineseRemainder (coprime_two_mersenne hm)
  have hmod2 (j : ℕ) (hj : j ≠ 0) : (2 : ZMod 2) ^ j = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow hj]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [crtTuple, evenCandidate]
  · by_cases hz : j.val = 0
    · simp [crtTuple, evenCandidate, hz, binWeight]; rfl
    · change e (1 - (if j.val = 0 then 0 else 2 ^ m - 2 ^ j.val)) =
        (1, (binWeight j : ZMod (mersenneMod m)))
      rw [ite_eq_right hz]
      simp only [map_sub, map_one, map_pow, map_ofNat]
      apply Prod.ext
      · change 1 - ((2 : ZMod 2) ^ m - 2 ^ j.val) = 1
        rw [hmod2 m (by omega), hmod2 _ hz]; simp
      · change 1 - ((2 : ZMod (mersenneMod m)) ^ m - 2 ^ j.val) =
          (binWeight j : ZMod (mersenneMod m))
        simp [two_pow_m_eq_one, binWeight]

/-- The explicit even A-type candidate is valid for every odd `m ≥ 3`. -/
theorem even_candidate_valid {m : ℕ} (hm : 2 ≤ m) (hodd : Odd m) :
    ValidTuple (evenCandidate m) := by
  let e := (ZMod.chineseRemainder (coprime_two_mersenne hm)).toAddEquiv
  have h := validTuple_comp_addEquiv e.symm (crt_tuple_valid hm hodd)
  have hcoord (i : Fin (m + 1)) : e.symm (crtTuple m i) = 1 - evenCandidate m i := by
    apply e.injective
    exact (e.apply_symm_apply _).trans (evenCandidate_crt hm i).symm
  simpa only [hcoord, sub_sub_cancel] using N6Core.validTuple_const_sub h 1

/-- The explicit even A-type candidate has no half-turn pairs for every `m ≥ 2`. -/
theorem even_candidate_no_half_turn {m : ℕ} (hm : 2 ≤ m) {i j : Fin (m + 1)}
    (h : 2 • (evenCandidate m i - evenCandidate m j) = 0) : i = j := by
  have h' : 2 • ((1 - evenCandidate m i) - (1 - evenCandidate m j)) = 0 := by
    rw [show (1 - evenCandidate m i) - (1 - evenCandidate m j) =
      -(evenCandidate m i - evenCandidate m j) by abel, smul_neg, h, neg_zero]
  have hh := congrArg (ZMod.chineseRemainder (coprime_two_mersenne hm)) h'
  rw [map_nsmul, map_sub, evenCandidate_crt hm i, evenCandidate_crt hm j, map_zero] at hh
  have hs := congrArg Prod.snd hh
  change 2 • ((crtTuple m i).2 - (crtTuple m j).2) = 0 at hs
  rw [two_nsmul, ← two_mul] at hs
  have hu : IsUnit (2 : ZMod (mersenneMod m)) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr (coprime_two_mersenne hm)
  exact crt_second_injective hm (sub_eq_zero.mp (hu.mul_right_inj.mp (hs.trans (mul_zero _).symm)))

/-- Conditional reduction for a folded set: if the even-size A-type lower bound `2^m - 2 ≤ M`
holds, the graded bound `2^(k + m) - 2^k ≤ 2^k * M` can only fail at `M = 2^m - 2`. -/
theorem even_gap_only_at_endpoint {m k M : ℕ} (hm : 2 ≤ m)
    (hA : 2 ^ m - 2 ≤ M) (hbad : 2 ^ k * M < 2 ^ (k + m) - 2 ^ k) : M = 2 ^ m - 2 := by
  have hp : 2 ≤ 2 ^ m := Nat.le_trans (by decide : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra! hne
  have hlow : 2 ^ m - 1 ≤ M := by omega
  have hmul := Nat.mul_le_mul_left (2 ^ k) hlow
  rw [Nat.mul_sub, Nat.mul_one, ← pow_add] at hmul
  omega

/-- Assuming the graded bound, a folded modulus strictly below `2^(k + m)` must equal
`2^k * (2^m - 1)` (isolating the Mersenne terminal modulus `M = 2^m - 1`). -/
theorem graded_interval_endpoint {m k M : ℕ}
    (hgraded : 2 ^ (k + m) - 2 ^ k ≤ 2 ^ k * M) (hsmall : 2 ^ k * M < 2 ^ (k + m)) :
    M = 2 ^ m - 1 := by
  have hp := Nat.two_pow_pos k
  have hm := Nat.two_pow_pos m
  rw [pow_add] at hgraded hsmall
  have hu : M < 2 ^ m := (Nat.mul_lt_mul_left hp).mp hsmall
  have hl : 2 ^ k * (2 ^ m - 1) ≤ 2 ^ k * M := by simpa only [Nat.mul_sub, Nat.mul_one] using hgraded
  have := Nat.le_of_mul_le_mul_left hl hp
  omega

/-! ### Section 2: General Four-Point Doubling Obstruction -/

private lemma validTuple_eq_one_of_int_delta {n : ℕ} {G : Type*} [AddCommGroup G]
    {g : Fin n → G} (hg : ValidTuple g) (k : Fin n → ℕ)
    (hcnt : ∑ s : Fin n, ((k s : ℤ) - 1) = 0)
    (hsum : ∑ s : Fin n, ((k s : ℤ) - 1) • g s = 0) :
    ∀ s, k s = 1 := by
  have hk_sum : ∑ s : Fin n, k s = n := by
    have hZ : ((∑ s : Fin n, k s : ℕ) : ℤ) = (n : ℤ) := by
      have h1 : ∑ s : Fin n, ((k s : ℤ) - 1) = ((∑ s : Fin n, k s : ℕ) : ℤ) - (n : ℤ) := by
        rw [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith
    exact_mod_cast hZ
  have hk_val : ∑ s : Fin n, k s • g s = ∑ s : Fin n, g s := by
    have hcast : ∀ s : Fin n, k s • g s = ((k s : ℤ) - 1) • g s + g s := by
      intro s
      rw [← natCast_zsmul, sub_smul, one_smul, sub_add_cancel]
    calc ∑ s : Fin n, k s • g s
        = ∑ s : Fin n, (((k s : ℤ) - 1) • g s + g s) := Finset.sum_congr rfl fun s _ => hcast s
      _ = (∑ s : Fin n, ((k s : ℤ) - 1) • g s) + ∑ s : Fin n, g s := Finset.sum_add_distrib
      _ = ∑ s : Fin n, g s := by rw [hsum, zero_add]
  exact hg k hk_sum hk_val

/-- **General Four-Point Doubling Obstruction** in any additive commutative group `G`.
If a `ValidTuple g` contains five distinct indices `i₀, i₁, ia, ib, ic` where `τ = g i₁ - g i₀`
has `2 • τ = 0`, `(2 • g ib + g ic) - (g i₀ + g i₁ + g ia) ∈ {0, τ}`, and
`2 • (2 • g ia - g ib - g ic) = τ`, then `False`. -/
theorem four_point_doubling_obstruction {n : ℕ} {G : Type*} [AddCommGroup G]
    {g : Fin n → G} (hg : ValidTuple g)
    {i₀ i₁ ia ib ic : Fin n}
    (h01 : i₀ ≠ i₁) (h0a : i₀ ≠ ia) (h0b : i₀ ≠ ib) (h0c : i₀ ≠ ic)
    (h1a : i₁ ≠ ia) (h1b : i₁ ≠ ib) (h1c : i₁ ≠ ic)
    (hab : ia ≠ ib) (hac : ia ≠ ic) (hbc : ib ≠ ic)
    (h2 : 2 • (g i₁ - g i₀) = 0)
    (hmod : (2 • g ib + g ic) - (g i₀ + g i₁ + g ia) = 0 ∨
            (2 • g ib + g ic) - (g i₀ + g i₁ + g ia) = g i₁ - g i₀)
    (hdbl : 2 • (2 • g ia - g ib - g ic) = g i₁ - g i₀) : False := by
  classical
  rcases hmod with hE2 | hE2
  · let k : Fin n → ℕ := fun s =>
      if s = i₀ ∨ s = i₁ ∨ s = ia then 0
      else if s = ib then 3
      else if s = ic then 2
      else 1
    have hdelta : ∀ s : Fin n, ((k s : ℤ) - 1) =
        (if s = i₀ then -1 else 0) + (if s = i₁ then -1 else 0) +
        (if s = ia then -1 else 0) + (if s = ib then 2 else 0) +
        (if s = ic then 1 else 0) := by
      intro s
      dsimp [k]
      by_cases s0 : s = i₀
      · subst s0; simp [h01, h0a, h0b, h0c]
      · by_cases s1 : s = i₁
        · subst s1; simp [h01.symm, h1a, h1b, h1c]
        · by_cases sa : s = ia
          · subst sa; simp [h0a.symm, h1a.symm, hab, hac]
          · by_cases sb : s = ib
            · subst sb; simp [h0b.symm, h1b.symm, hab.symm, hbc]
            · by_cases sc : s = ic
              · subst sc; simp [h0c.symm, h1c.symm, hac.symm, hbc.symm]
              · simp [s0, s1, sa, sb, sc]
    have hcnt : ∑ s : Fin n, ((k s : ℤ) - 1) = 0 := by
      simp_rw [hdelta]
      simp [Finset.sum_add_distrib]
    have hsum : ∑ s : Fin n, ((k s : ℤ) - 1) • g s = 0 := by
      simp only [hdelta, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h2b : (2 : ℤ) • g ib = 2 • g ib := by simp [two_smul]
      rw [h2b]
      have halg : (-1 : ℤ) • g i₀ + (-1 : ℤ) • g i₁ + (-1 : ℤ) • g ia + 2 • g ib + (1 : ℤ) • g ic =
          (2 • g ib + g ic) - (g i₀ + g i₁ + g ia) := by
        simp only [neg_smul, one_smul]
        abel
      rw [halg, hE2]
    have hk0 := validTuple_eq_one_of_int_delta hg k hcnt hsum i₀
    simp [k] at hk0
  · let k : Fin n → ℕ := fun s =>
      if s = i₀ ∨ s = i₁ ∨ s = ic then 0
      else if s = ia then 4
      else 1
    have hdelta : ∀ s : Fin n, ((k s : ℤ) - 1) =
        (if s = i₀ then -1 else 0) + (if s = i₁ then -1 else 0) +
        (if s = ic then -1 else 0) + (if s = ia then 3 else 0) := by
      intro s
      dsimp [k]
      by_cases s0 : s = i₀
      · subst s0; simp [h01, h0a, h0c]
      · by_cases s1 : s = i₁
        · subst s1; simp [h01.symm, h1a, h1c]
        · by_cases sc : s = ic
          · subst sc; simp [h0c.symm, h1c.symm, hac.symm]
          · by_cases sa : s = ia
            · subst sa; simp [h0a.symm, h1a.symm, hac]
            · simp [s0, s1, sc, sa]
    have hcnt : ∑ s : Fin n, ((k s : ℤ) - 1) = 0 := by
      simp_rw [hdelta]
      simp [Finset.sum_add_distrib]
    have hsum : ∑ s : Fin n, ((k s : ℤ) - 1) • g s = 0 := by
      simp only [hdelta, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have h3a : (3 : ℤ) • g ia = 3 • g ia := by rw [← natCast_zsmul]; rfl
      rw [h3a]
      have halg : (-1 : ℤ) • g i₀ + (-1 : ℤ) • g i₁ + (-1 : ℤ) • g ic + 3 • g ia =
          ((2 • g ib + g ic) - (g i₀ + g i₁ + g ia)) + 2 • (2 • g ia - g ib - g ic) := by
        simp only [neg_smul, one_smul, smul_sub, two_smul, show 3 • g ia = g ia + g ia + g ia by
          rw [succ_nsmul, two_smul]]
        abel
      rw [halg, hE2, hdbl, ← two_smul ℕ, h2]
    have hk0 := validTuple_eq_one_of_int_delta hg k hcnt hsum i₀
    simp [k] at hk0

/-- Canonical reduction ring homomorphism `ZMod (4 * h) →+* ZMod (2 * h)`. -/
def proj4 (h : ℕ) : ZMod (4 * h) →+* ZMod (2 * h) :=
  ZMod.castHom ⟨2, by ring⟩ (ZMod (2 * h))

/-- Canonical reduction ring homomorphism `ZMod (2 * h) →+* ZMod h`. -/
def proj2 (h : ℕ) : ZMod (2 * h) →+* ZMod h :=
  ZMod.castHom ⟨2, by ring⟩ (ZMod h)

private lemma proj4_natCast (h k : ℕ) : proj4 h (k : ZMod (4 * h)) = (k : ZMod (2 * h)) := by
  simp [proj4]

private lemma proj2_natCast (h k : ℕ) : proj2 h (k : ZMod (2 * h)) = (k : ZMod h) := by
  simp [proj2]

private lemma proj4_eq_zero_iff {h : ℕ} (hh : 0 < h) (x : ZMod (4 * h)) :
    proj4 h x = 0 ↔ x = 0 ∨ x = ((2 * h : ℕ) : ZMod (4 * h)) := by
  have : NeZero (4 * h) := ⟨by omega⟩
  have : NeZero (2 * h) := ⟨by omega⟩
  constructor
  · intro hx
    have hval : ((x.val : ℕ) : ZMod (2 * h)) = 0 := by
      simpa [proj4, ZMod.natCast_zmod_val] using hx
    have hdvd : 2 * h ∣ x.val := (ZMod.natCast_eq_zero_iff x.val (2 * h)).mp hval
    obtain ⟨q, hq⟩ := hdvd
    have hlt : x.val < 4 * h := ZMod.val_lt x
    have hq_lt : q < 2 := by nlinarith
    interval_cases q
    · left; rw [← ZMod.natCast_zmod_val x, hq]; simp
    · right; rw [← ZMod.natCast_zmod_val x, hq]; simp
  · rintro (rfl | rfl)
    · simp
    · rw [proj4_natCast, ZMod.natCast_self]

private lemma proj2_eq_zero_iff {h : ℕ} (hh : 0 < h) (x : ZMod (2 * h)) :
    proj2 h x = 0 ↔ x = 0 ∨ x = (h : ZMod (2 * h)) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  have : NeZero h := ⟨by omega⟩
  constructor
  · intro hx
    have hval : ((x.val : ℕ) : ZMod h) = 0 := by
      simpa [proj2, ZMod.natCast_zmod_val] using hx
    have hdvd : h ∣ x.val := (ZMod.natCast_eq_zero_iff x.val h).mp hval
    obtain ⟨q, hq⟩ := hdvd
    have hlt : x.val < 2 * h := ZMod.val_lt x
    have hq_lt : q < 2 := by nlinarith
    interval_cases q
    · left; rw [← ZMod.natCast_zmod_val x, hq]; simp
    · right; rw [← ZMod.natCast_zmod_val x, hq]; simp
  · rintro (rfl | rfl)
    · simp
    · rw [proj2_natCast, ZMod.natCast_self]

private lemma two_smul_eq_half_of_proj4 {h : ℕ} (hh : 0 < h) (x : ZMod (4 * h))
    (hx : proj4 h x = (h : ZMod (2 * h))) :
    2 • x = ((2 * h : ℕ) : ZMod (4 * h)) := by
  have hdiff : proj4 h (x - (h : ZMod (4 * h))) = 0 := by
    rw [map_sub, hx, proj4_natCast, sub_self]
  have h2tau : 2 • ((2 * h : ℕ) : ZMod (4 * h)) = 0 := by
    rw [two_smul, ← Nat.cast_add, show 2 * h + 2 * h = 4 * h by ring, ZMod.natCast_self]
  have h0 : 2 • (x - (h : ZMod (4 * h))) = 0 := by
    rcases (proj4_eq_zero_iff hh _).mp hdiff with hzero | hhalf
    · rw [hzero, smul_zero]
    · rw [hhalf, h2tau]
  rw [smul_sub, sub_eq_zero] at h0
  simpa [two_smul, two_mul] using h0

/-- **Cyclic `ZMod (4 * h)` Four-Point Doubling Obstruction**. -/
theorem zmod_four_point_doubling_obstruction {n h : ℕ} (hh : 0 < h)
    {g : Fin n → ZMod (4 * h)} (hg : ValidTuple g)
    {i₀ i₁ ia ib ic : Fin n}
    (h01 : i₀ ≠ i₁) (h0a : i₀ ≠ ia) (h0b : i₀ ≠ ib) (h0c : i₀ ≠ ic)
    (h1a : i₁ ≠ ia) (h1b : i₁ ≠ ib) (h1c : i₁ ≠ ic)
    (hab : ia ≠ ib) (hac : ia ≠ ic) (hbc : ib ≠ ic)
    (hdup : g i₁ - g i₀ = ((2 * h : ℕ) : ZMod (4 * h)))
    (hchain1 : 2 • (proj4 h (g i₀) - proj4 h (g ib)) + (h : ZMod (2 * h)) =
               proj4 h (g ia) - proj4 h (g ib))
    (hchain2 : 2 • (proj4 h (g ia) - proj4 h (g ib)) + (h : ZMod (2 * h)) =
               proj4 h (g ic) - proj4 h (g ib)) : False := by
  have h2tau : 2 • ((2 * h : ℕ) : ZMod (4 * h)) = 0 := by
    rw [two_smul, ← Nat.cast_add, show 2 * h + 2 * h = 4 * h by ring, ZMod.natCast_self]
  have h2 : 2 • (g i₁ - g i₀) = 0 := by rw [hdup, h2tau]
  have hp1 : proj4 h (g i₁) = proj4 h (g i₀) := by
    have hsub : proj4 h (g i₁ - g i₀) = 0 := by
      rw [hdup, proj4_natCast, ZMod.natCast_self]
    exact sub_eq_zero.mp (by rwa [map_sub] at hsub)
  have hhh : (h : ZMod (2 * h)) + (h : ZMod (2 * h)) = 0 := by
    rw [← Nat.cast_add, show h + h = 2 * h by ring, ZMod.natCast_self]
  have hneg_h : -(h : ZMod (2 * h)) = (h : ZMod (2 * h)) :=
    (eq_neg_of_add_eq_zero_left hhh).symm
  set d := proj4 h (g i₀)
  set a := proj4 h (g ia)
  set b := proj4 h (g ib)
  set c := proj4 h (g ic)
  have hc1 : 2 * (d - b) + (h : ZMod (2 * h)) = a - b := by
    simpa [two_smul, two_mul] using hchain1
  have hc2 : 2 * (a - b) + (h : ZMod (2 * h)) = c - b := by
    simpa [two_smul, two_mul] using hchain2
  have hdbl_proj : proj4 h (2 • g ia - g ib - g ic) = (h : ZMod (2 * h)) := by
    rw [two_smul, map_sub, map_sub, map_add]
    change a + a - b - c = (h : ZMod (2 * h))
    rw [← hneg_h]
    have h0 : a + a - b - c + (h : ZMod (2 * h)) = 0 := by
      have : a + a - b - c + (h : ZMod (2 * h)) = (2 * (a - b) + (h : ZMod (2 * h))) - (c - b) := by
        ring
      rw [this, hc2, sub_self]
    exact eq_neg_of_add_eq_zero_left h0
  have hdbl : 2 • (2 • g ia - g ib - g ic) = g i₁ - g i₀ := by
    rw [hdup]
    exact two_smul_eq_half_of_proj4 hh _ hdbl_proj
  have hmod_proj : proj4 h ((2 • g ib + g ic) - (g i₀ + g i₁ + g ia)) = 0 := by
    rw [two_smul, map_sub, map_add, map_add, map_add, map_add, hp1]
    change b + b + c - (d + d + a) = 0
    have hrew : b + b + c - (d + d + a) =
        ((a - b) + (c - b)) -
          ((2 * (d - b) + (h : ZMod (2 * h))) + (2 * (a - b) + (h : ZMod (2 * h)))) +
        ((h : ZMod (2 * h)) + (h : ZMod (2 * h))) := by ring
    rw [hrew, hc1, hc2, sub_self, zero_add, hhh]
  have hmod : (2 • g ib + g ic) - (g i₀ + g i₁ + g ia) = 0 ∨
      (2 • g ib + g ic) - (g i₀ + g i₁ + g ia) = g i₁ - g i₀ := by
    rw [hdup]
    exact (proj4_eq_zero_iff hh _).mp hmod_proj
  exact four_point_doubling_obstruction hg h01 h0a h0b h0c h1a h1b h1c hab hac hbc h2 hmod hdbl

/-! ### Section 3: Non-liftability of the even A-type family and its affine class -/

private lemma one_step_lift_exists_dup {h : ℕ} (hh : 0 < h)
    {A : Finset (ZMod (2 * h))} {L : Finset (ZMod (4 * h))}
    (hcard : #L = #A + 1) (himg : L.image (proj4 h) = A) :
    ∃ d ∈ A, ∃ d₀ ∈ L, ∃ d₁ ∈ L,
      d₀ ≠ d₁ ∧ proj4 h d₀ = d ∧ proj4 h d₁ = d ∧
      d₁ - d₀ = ((2 * h : ℕ) : ZMod (4 * h)) := by
  classical
  have hnotinj : ¬ Set.InjOn (proj4 h) (L : Set (ZMod (4 * h))) := by
    intro hinj
    have := Finset.card_image_of_injOn hinj
    rw [himg] at this
    omega
  simp only [Set.InjOn, not_forall, exists_prop] at hnotinj
  obtain ⟨d₀, hd₀, d₁, hd₁, hproj_eq, hne⟩ := hnotinj
  refine ⟨proj4 h d₀, ?_, d₀, hd₀, d₁, hd₁, hne, rfl, hproj_eq.symm, ?_⟩
  · rw [← himg]; exact Finset.mem_image_of_mem _ hd₀
  · have hsub0 : proj4 h (d₁ - d₀) = 0 := by rw [map_sub, hproj_eq, sub_self]
    rcases (proj4_eq_zero_iff hh (d₁ - d₀)).mp hsub0 with h0 | hM'
    · exact False.elim (hne (sub_eq_zero.mp h0).symm)
    · exact hM'

private lemma two_mul_pow_succ {m : ℕ} [NeZero m] (i : Fin m) :
    (2 : ZMod (mersenneMod m)) * (2 : ZMod (mersenneMod m)) ^ i.val =
    (2 : ZMod (mersenneMod m)) ^ (i + 1 : Fin m).val := by
  have hm0 : 0 < m := NeZero.pos m
  by_cases hm1 : m = 1
  · subst hm1
    have hi : i.val = 0 := by omega
    have hi1 : (i + 1 : Fin 1).val = 0 := by omega
    rw [hi, hi1, pow_zero, mul_one]
    simpa using two_pow_m_eq_one 1
  · rw [← pow_succ']
    have h1val : (1 : Fin m).val = 1 := by
      change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.val_add, h1val]
    by_cases hlast : i.val + 1 = m
    · rw [hlast, Nat.mod_self, pow_zero, two_pow_m_eq_one]
    · rw [Nat.mod_eq_of_lt (by omega)]

private lemma two_mul_pow_pred {m : ℕ} [NeZero m] (i : Fin m) :
    (2 : ZMod (mersenneMod m)) * (2 : ZMod (mersenneMod m)) ^ (i - 1 : Fin m).val =
    (2 : ZMod (mersenneMod m)) ^ i.val := by
  have h := two_mul_pow_succ (i - 1)
  simpa [sub_add_cancel] using h

private lemma crt4_proj4_compat {m : ℕ} (hm : 2 ≤ m) (x : ZMod (4 * mersenneMod m)) :
    let e2 := ZMod.chineseRemainder (coprime_two_mersenne hm)
    let e4 := ZMod.chineseRemainder (coprime_four_mersenne hm)
    (e2 (proj4 (mersenneMod m) x)).1 = ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) (e4 x).1 ∧
    (e2 (proj4 (mersenneMod m) x)).2 = (e4 x).2 := by
  intro e2 e4
  have h4 : NeZero (4 * mersenneMod m) := ⟨by have := mersenneMod_pos hm; omega⟩
  rw [← ZMod.natCast_zmod_val x]
  simp only [map_natCast, Prod.fst_natCast, Prod.snd_natCast, and_self]

/-- The even A-type family in CRT coordinates `D = (0, 0)`, `P_i = (1, 2^i)`. -/
def crtEvenPoint {m : ℕ} (hm : 2 ≤ m) : Fin (m + 1) → ZMod (2 * mersenneMod m) :=
  fun i => (ZMod.chineseRemainder (coprime_two_mersenne hm)).symm
    (Fin.cases (0, 0) (fun j => (1, (2 : ZMod (mersenneMod m)) ^ j.val)) i)

private lemma crtEvenPoint_injective {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (crtEvenPoint hm) := by
  have nz (j : Fin m) : (2 : ZMod (mersenneMod m)) ^ j.val ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff (2 ^ j.val) (mersenneMod m)).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (Nat.two_pow_pos j.val) hd
    exact (two_pow_lt_mersenne hm j).not_ge hle
  have inj_pow (a b : Fin m)
      (h : (2 : ZMod (mersenneMod m)) ^ a.val = (2 : ZMod (mersenneMod m)) ^ b.val) : a = b := by
    have he := (ZMod.natCast_eq_natCast_iff (2 ^ a.val) (2 ^ b.val) (mersenneMod m)).mp
      (by simpa using h)
    have hnat : 2 ^ a.val = 2 ^ b.val := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt (two_pow_lt_mersenne hm a),
        Nat.mod_eq_of_lt (two_pow_lt_mersenne hm b)] using he
    exact Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) hnat)
  intro i j hij
  have hcrt := (ZMod.chineseRemainder (coprime_two_mersenne hm)).symm.injective hij
  revert hcrt
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · intro _; rfl
  · intro hcrt; exact False.elim (nz b (congrArg Prod.snd hcrt).symm)
  · intro hcrt; exact False.elim (nz a (congrArg Prod.snd hcrt))
  · intro hcrt; exact congrArg Fin.succ (inj_pow a b (congrArg Prod.snd hcrt))

/-- **No Valid One-Step Lift (CRT coordinates)**:
For every `m ≥ 3`, `im(crtEvenPoint hm) ⊆ ZMod (2 * (2^m - 1))` has no valid one-step lift in
`ZMod (4 * (2^m - 1))`. -/
theorem crtEvenSet_no_lift {m : ℕ} (hm : 3 ≤ m) :
    ¬ ∃ L : Finset (ZMod (4 * mersenneMod m)),
      #L = m + 2 ∧ IsValidMod L ∧
      L.image (proj4 (mersenneMod m)) = Finset.univ.image (crtEvenPoint (by omega : 2 ≤ m)) := by
  classical
  let hm2 : 2 ≤ m := by omega
  let : NeZero m := ⟨by omega⟩
  let h := mersenneMod m
  have hh : 0 < h := mersenneMod_pos hm2
  let e2 := ZMod.chineseRemainder (coprime_two_mersenne hm2)
  let e4 := ZMod.chineseRemainder (coprime_four_mersenne hm2)
  let A := Finset.univ.image (crtEvenPoint hm2)
  have hA_card : #A = m + 1 := by
    rw [Finset.card_image_of_injective _ (crtEvenPoint_injective hm2),
      Finset.card_univ, Fintype.card_fin]
  rintro ⟨L, hL_card, hL_val, hL_img⟩
  obtain ⟨d, hdA, d₀, hd₀L, d₁, hd₁L, hdne, hp0, hp1, hdup⟩ :=
    one_step_lift_exists_dup hh (by rw [hA_card]; exact hL_card) hL_img
  obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hdA
  revert hidx
  refine Fin.cases ?_ (fun j => ?_) idx
  · intro hidx
    have hp0_zero : proj4 h d₀ = crtEvenPoint hm2 0 := hp0.trans hidx.symm
    have hp1_zero : proj4 h d₁ = crtEvenPoint hm2 0 := hp1.trans hidx.symm
    have hex_y : ∀ t : Fin m, ∃ y ∈ L, proj4 h y = crtEvenPoint hm2 t.succ := by
      intro t
      have hmem : crtEvenPoint hm2 t.succ ∈ L.image (proj4 h) := by
        rw [hL_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact Finset.mem_image.mp hmem
    choose y hyL hyp using hex_y
    have hy_inj : Function.Injective y := by
      intro a b hab
      have h1 : crtEvenPoint hm2 a.succ = crtEvenPoint hm2 b.succ := by
        rw [← hyp a, ← hyp b, hab]
      exact Fin.succ_injective _ (crtEvenPoint_injective hm2 h1)
    have hy_ne_d0 : ∀ t : Fin m, y t ≠ d₀ := by
      intro t hEq
      have h1 : crtEvenPoint hm2 t.succ = crtEvenPoint hm2 0 := by
        rw [← hyp t, hEq, hp0_zero]
      exact Fin.succ_ne_zero t (crtEvenPoint_injective hm2 h1)
    have hy_ne_d1 : ∀ t : Fin m, y t ≠ d₁ := by
      intro t hEq
      have h1 : crtEvenPoint hm2 t.succ = crtEvenPoint hm2 0 := by
        rw [← hyp t, hEq, hp1_zero]
      exact Fin.succ_ne_zero t (crtEvenPoint_injective hm2 h1)
    have hsubL : insert d₀ (insert d₁ (Finset.univ.image y)) ⊆ L := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with rfl | rfl | ⟨t, rfl⟩
      · exact hd₀L
      · exact hd₁L
      · exact hyL t
    have hd1_not_img : d₁ ∉ Finset.univ.image y := by
      intro hm'; obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm'; exact hy_ne_d1 t ht
    have hd0_not_ins : d₀ ∉ insert d₁ (Finset.univ.image y) := by
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
      exact ⟨hdne, fun t ht => hy_ne_d0 t ht⟩
    have hcard_ins : (insert d₀ (insert d₁ (Finset.univ.image y))).card = m + 2 := by
      rw [Finset.card_insert_of_notMem hd0_not_ins, Finset.card_insert_of_notMem hd1_not_img,
        Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
    have hL_decomp : insert d₀ (insert d₁ (Finset.univ.image y)) = L :=
      Finset.eq_of_subset_of_card_le hsubL (by rw [hcard_ins, hL_card])
    let r : Fin m → ZMod 4 := fun t => (e4 (y t)).1
    have hr_odd : ∀ t : Fin m, r t = 1 ∨ r t = 3 := by
      intro t
      have hcompat := (crt4_proj4_compat hm2 (y t)).1
      rw [hyp t] at hcompat
      have he2_t : (e2 (crtEvenPoint hm2 t.succ)).1 = 1 := by dsimp [e2, crtEvenPoint]; simp
      rw [he2_t] at hcompat
      have hval : ∀ z : ZMod 4, ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) z = 1 → z = 1 ∨ z = 3 := by
        decide
      exact hval (r t) hcompat.symm
    have h2r : ∀ t : Fin m, (2 : ZMod 4) * r t = 2 := by
      intro t; rcases hr_odd t with ht | ht <;> rw [ht] <;> decide
    have hpig : ∃ i j : Fin m, i ≠ j ∧ r i = r j := by
      let i0 : Fin m := ⟨0, by omega⟩
      let i1 : Fin m := ⟨1, by omega⟩
      let i2 : Fin m := ⟨2, by omega⟩
      have h01 : i0 ≠ i1 := by intro h'; have := congrArg Fin.val h'; simp [i0, i1] at this
      have h02 : i0 ≠ i2 := by intro h'; have := congrArg Fin.val h'; simp [i0, i2] at this
      have h12 : i1 ≠ i2 := by intro h'; have := congrArg Fin.val h'; simp [i1, i2] at this
      rcases hr_odd i0 with h0 | h0 <;> rcases hr_odd i1 with h1 | h1 <;>
        rcases hr_odd i2 with h2 | h2
      · exact ⟨i0, i1, h01, h0.trans h1.symm⟩
      · exact ⟨i0, i1, h01, h0.trans h1.symm⟩
      · exact ⟨i0, i2, h02, h0.trans h2.symm⟩
      · exact ⟨i1, i2, h12, h1.trans h2.symm⟩
      · exact ⟨i1, i2, h12, h1.trans h2.symm⟩
      · exact ⟨i0, i2, h02, h0.trans h2.symm⟩
      · exact ⟨i0, i1, h01, h0.trans h1.symm⟩
      · exact ⟨i0, i1, h01, h0.trans h1.symm⟩
    obtain ⟨i, j, hij, hrij⟩ := hpig
    have hd0_even : (e4 d₀).1 = 0 ∨ (e4 d₀).1 = 2 := by
      have hcompat := (crt4_proj4_compat hm2 d₀).1
      rw [hp0_zero] at hcompat
      have he2_0 : (e2 (crtEvenPoint hm2 0)).1 = 0 := by dsimp [e2, crtEvenPoint]; simp
      rw [he2_0] at hcompat
      have hval : ∀ z : ZMod 4, ZMod.castHom (⟨2, rfl⟩ : 2 ∣ 4) (ZMod 2) z = 0 → z = 0 ∨ z = 2 := by
        decide
      exact hval (e4 d₀).1 hcompat.symm
    have h2h_mod4 : (e4 ((2 * h : ℕ) : ZMod (4 * h))).1 = 2 := by
      have hodd_h : Odd h := (Nat.coprime_two_left).mp (coprime_two_mersenne hm2)
      obtain ⟨q, hq⟩ := hodd_h
      have hcast : (e4 ((2 * h : ℕ) : ZMod (4 * h))).1 = ((2 * h : ℕ) : ZMod 4) := by
        rw [map_natCast]; rfl
      rw [hcast, hq, show 2 * (2 * q + 1) = 4 * q + 2 by ring]
      push_cast
      have h40 : (4 : ZMod 4) = 0 := by decide
      rw [h40, zero_mul, zero_add]
    have hd01_fst : (e4 (d₀ + d₁)).1 = 2 := by
      have hd1_eq : d₁ = d₀ + ((2 * h : ℕ) : ZMod (4 * h)) := eq_add_of_sub_eq' hdup
      rw [hd1_eq, map_add, map_add, Prod.fst_add, Prod.fst_add, h2h_mod4]
      rcases hd0_even with h0 | h2
      · rw [h0]; decide
      · rw [h2]; decide
    have hd01_snd : (e4 (d₀ + d₁)).2 = 0 := by
      have hs0 : (e4 d₀).2 = 0 := by
        have h1 := (crt4_proj4_compat hm2 d₀).2
        rw [hp0_zero] at h1
        have he2_0 : (e2 (crtEvenPoint hm2 0)).2 = 0 := by dsimp [e2, crtEvenPoint]; simp
        exact h1.symm.trans he2_0
      have hs1 : (e4 d₁).2 = 0 := by
        have h1 := (crt4_proj4_compat hm2 d₁).2
        rw [hp1_zero] at h1
        have he2_0 : (e2 (crtEvenPoint hm2 0)).2 = 0 := by dsimp [e2, crtEvenPoint]; simp
        exact h1.symm.trans he2_0
      rw [map_add, Prod.snd_add, hs0, hs1, add_zero]
    have hy_snd : ∀ t : Fin m, (e4 (y t)).2 = (2 : ZMod h) ^ t.val := by
      intro t
      have h1 := (crt4_proj4_compat hm2 (y t)).2
      rw [hyp t] at h1
      have he2_t : (e2 (crtEvenPoint hm2 t.succ)).2 = (2 : ZMod h) ^ t.val := by
        dsimp [e2, crtEvenPoint]; simp
      exact h1.symm.trans he2_t
    let kt : Fin m → ℕ := fun t =>
      (if t = i ∨ t = j then 0 else 1) + (if t = i - 1 then 2 else 0) +
      (if t = j - 1 then 2 else 0)
    let mf : ZMod (4 * h) → ℕ := fun x =>
      if hx : ∃ t : Fin m, y t = x then kt (Classical.choose hx) else 0
    have hmf_d0 : mf d₀ = 0 := by
      dsimp [mf]; exact dite_eq_right (fun ⟨t, ht⟩ => False.elim (hy_ne_d0 t ht))
    have hmf_d1 : mf d₁ = 0 := by
      dsimp [mf]; exact dite_eq_right (fun ⟨t, ht⟩ => False.elim (hy_ne_d1 t ht))
    have hmf_y : ∀ t : Fin m, mf (y t) = kt t := by
      intro t
      have hex : ∃ s : Fin m, y s = y t := ⟨t, rfl⟩
      dsimp [mf]
      rw [dite_eq_left hex]
      congr 1
      exact hy_inj (Classical.choose_spec hex)
    have hkt_delta : ∀ t : Fin m, ((kt t : ℤ) - 1) =
        -(if t = i then (1 : ℤ) else 0) - (if t = j then (1 : ℤ) else 0) +
        (if t = i - 1 then (2 : ℤ) else 0) + (if t = j - 1 then (2 : ℤ) else 0) := by
      intro t
      dsimp [kt]
      push_cast
      by_cases ti : t = i
      · subst ti; simp only [true_or, ↓reduceIte, hij]; split_ifs <;> omega
      · by_cases tj : t = j
        · subst tj; simp only [ti, or_true, ↓reduceIte]; split_ifs <;> omega
        · simp only [ti, tj, or_self, ↓reduceIte]; split_ifs <;> omega
    have hmf_sum : ∑ x ∈ L, mf x = #L := by
      rw [hL_card, ← hL_decomp, Finset.sum_insert hd0_not_ins, Finset.sum_insert hd1_not_img,
        hmf_d0, hmf_d1, zero_add, zero_add,
        Finset.sum_image (fun _ _ _ _ h' => hy_inj h')]
      have h1 : ∑ t : Fin m, mf (y t) = ∑ t : Fin m, kt t :=
        Finset.sum_congr rfl fun t _ => hmf_y t
      rw [h1]
      have hZ : ((∑ t : Fin m, kt t : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := by
        have hsub : ∑ t : Fin m, ((kt t : ℤ) - 1) = 2 := by
          simp_rw [hkt_delta]
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hrew : ∑ t : Fin m, ((kt t : ℤ) - 1) = ((∑ t : Fin m, kt t : ℕ) : ℤ) - (m : ℤ) := by
          rw [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        omega
      exact_mod_cast hZ
    have hmf_val : ∑ x ∈ L, (mf x : ZMod (4 * h)) * x = ∑ x ∈ L, x := by
      rw [← hL_decomp]
      rw [Finset.sum_insert hd0_not_ins, Finset.sum_insert hd1_not_img,
        Finset.sum_insert hd0_not_ins, Finset.sum_insert hd1_not_img,
        hmf_d0, hmf_d1, Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
        Finset.sum_image (fun _ _ _ _ h' => hy_inj h'),
        Finset.sum_image (fun _ _ _ _ h' => hy_inj h')]
      have h1 : ∑ t : Fin m, (mf (y t) : ZMod (4 * h)) * y t =
          ∑ t : Fin m, (kt t : ZMod (4 * h)) * y t :=
        Finset.sum_congr rfl fun t _ => by rw [hmf_y t]
      rw [h1]
      suffices hdiff : ∑ t : Fin m, ((kt t : ℤ) - 1) • y t = d₀ + d₁ by
        have hcast : ∀ t : Fin m, (kt t : ZMod (4 * h)) * y t = ((kt t : ℤ) - 1) • y t + y t := by
          intro t
          rw [sub_smul, one_smul, zsmul_eq_mul, Int.cast_natCast, sub_add_cancel]
        calc ∑ t : Fin m, (kt t : ZMod (4 * h)) * y t
            = ∑ t : Fin m, (((kt t : ℤ) - 1) • y t + y t) :=
              Finset.sum_congr rfl fun t _ => hcast t
          _ = (∑ t : Fin m, ((kt t : ℤ) - 1) • y t) + ∑ t : Fin m, y t := Finset.sum_add_distrib
          _ = d₀ + d₁ + ∑ t : Fin m, y t := by rw [hdiff]
          _ = d₀ + (d₁ + ∑ t : Fin m, y t) := by abel
      have hsum_y : ∑ t : Fin m, ((kt t : ℤ) - 1) • y t =
          -y i - y j + (2 : ZMod (4 * h)) * y (i - 1) + (2 : ZMod (4 * h)) * y (j - 1) := by
        simp only [hkt_delta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, one_smul]
        have h2z : ∀ z : ZMod (4 * h), (2 : ℤ) • z = (2 : ZMod (4 * h)) * z := fun z => by
          rw [zsmul_eq_mul]; norm_cast
        rw [h2z, h2z]
      rw [hsum_y]
      apply e4.injective
      apply Prod.ext
      · rw [hd01_fst]
        simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Prod.fst_add, Prod.fst_sub,
          Prod.fst_neg, Prod.fst_mul, Prod.fst_ofNat]
        change -r i - r j + 2 * r (i - 1) + 2 * r (j - 1) = 2
        rw [h2r (i - 1), h2r (j - 1), ← hrij]
        have hrr : -r i - r i = -(2 * r i) := by ring
        rw [hrr, h2r i]
        decide
      · rw [hd01_snd]
        simp only [map_add, map_sub, map_neg, map_mul, map_ofNat, Prod.snd_add, Prod.snd_sub,
          Prod.snd_neg, Prod.snd_mul, Prod.snd_ofNat, hy_snd]
        rw [two_mul_pow_pred i, two_mul_pow_pred j]
        abel
    have hcontra := hL_val mf hmf_sum hmf_val d₀ hd₀L
    rw [hmf_d0] at hcontra
    exact absurd hcontra (by decide)
  · intro hidx
    have hp0_j : proj4 h d₀ = crtEvenPoint hm2 j.succ := hp0.trans hidx.symm
    have hp1_j : proj4 h d₁ = crtEvenPoint hm2 j.succ := hp1.trans hidx.symm
    have hmem_a : crtEvenPoint hm2 (j + 1).succ ∈ L.image (proj4 h) := by
      rw [hL_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem_b : crtEvenPoint hm2 0 ∈ L.image (proj4 h) := by
      rw [hL_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hmem_c : crtEvenPoint hm2 (j + 2).succ ∈ L.image (proj4 h) := by
      rw [hL_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨ya, hyaL, hya_p⟩ := Finset.mem_image.mp hmem_a
    obtain ⟨yb, hybL, hyb_p⟩ := Finset.mem_image.mp hmem_b
    obtain ⟨yc, hycL, hyc_p⟩ := Finset.mem_image.mp hmem_c
    let eL : Fin (m + 2) ≃ {x // x ∈ L} := (Fintype.equivFinOfCardEq (by simp [hL_card])).symm
    let gL : Fin (m + 2) → ZMod (4 * h) := fun s => (eL s).val
    have hgL_val : ValidTuple gL := by
      intro k hk hsum
      let mf : ZMod (4 * h) → ℕ := fun x => if hx : x ∈ L then k (eL.symm ⟨x, hx⟩) else 0
      have hmf_sum : ∑ x ∈ L, mf x = #L := by
        rw [hL_card, ← hk]
        refine (Finset.sum_bij (fun (s : Fin (m + 2)) _ => (eL s).val)
          (fun s _ => (eL s).property)
          (fun s₁ _ s₂ _ h' => eL.injective (Subtype.ext h'))
          (fun x hx => ⟨eL.symm ⟨x, hx⟩, mem_univ _, by simp⟩)
          (fun s _ => by simp [mf, (eL s).property])).symm
      have hmf_val : ∑ x ∈ L, (mf x : ZMod (4 * h)) * x = ∑ x ∈ L, x := by
        have h1 : ∑ x ∈ L, (mf x : ZMod (4 * h)) * x = ∑ s : Fin (m + 2), k s • (eL s).val := by
          refine (Finset.sum_bij (fun (s : Fin (m + 2)) _ => (eL s).val)
            (fun s _ => (eL s).property)
            (fun s₁ _ s₂ _ h' => eL.injective (Subtype.ext h'))
            (fun x hx => ⟨eL.symm ⟨x, hx⟩, mem_univ _, by simp⟩)
            (fun s _ => by simp [mf, (eL s).property, nsmul_eq_mul])).symm
        have h2 : ∑ x ∈ L, x = ∑ s : Fin (m + 2), (eL s).val := by
          refine (Finset.sum_bij (fun (s : Fin (m + 2)) _ => (eL s).val)
            (fun s _ => (eL s).property)
            (fun s₁ _ s₂ _ h' => eL.injective (Subtype.ext h'))
            (fun x hx => ⟨eL.symm ⟨x, hx⟩, mem_univ _, by simp⟩)
            (fun _ _ => rfl)).symm
        rw [h1, h2, hsum]
      have hall := hL_val mf hmf_sum hmf_val
      intro s
      simpa [mf, (eL s).property] using hall (eL s).val (eL s).property
    let i₀ : Fin (m + 2) := eL.symm ⟨d₀, hd₀L⟩
    let i₁ : Fin (m + 2) := eL.symm ⟨d₁, hd₁L⟩
    let ia : Fin (m + 2) := eL.symm ⟨ya, hyaL⟩
    let ib : Fin (m + 2) := eL.symm ⟨yb, hybL⟩
    let ic : Fin (m + 2) := eL.symm ⟨yc, hycL⟩
    have hg0 : gL i₀ = d₀ := by simp [gL, i₀]
    have hg1 : gL i₁ = d₁ := by simp [gL, i₁]
    have hga : gL ia = ya := by simp [gL, ia]
    have hgb : gL ib = yb := by simp [gL, ib]
    have hgc : gL ic = yc := by simp [gL, ic]
    have h1ne0 : (1 : Fin m) ≠ 0 := by
      intro h'; have hv := congrArg Fin.val h'
      change 1 % m = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h2ne0 : (2 : Fin m) ≠ 0 := by
      intro h'; have hv := congrArg Fin.val h'
      change 2 % m = 0 at hv; rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
    have h11 : (1 : Fin m) + 1 = 2 := by
      apply Fin.ext
      change (1 % m + 1 % m) % m = 2 % m
      rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : 2 < m)]
    have hj_j1 : j ≠ j + 1 := fun h' => h1ne0 (by
      have hsub : (j + 1) - j = 0 := sub_eq_zero.mpr h'.symm
      have : (j + 1) - j = (1 : Fin m) := by abel
      exact this.symm.trans hsub)
    have hj_j2 : j ≠ j + 2 := fun h' => h2ne0 (by
      have hsub : (j + 2) - j = 0 := sub_eq_zero.mpr h'.symm
      have : (j + 2) - j = (2 : Fin m) := by abel
      exact this.symm.trans hsub)
    have hj1_j2 : j + 1 ≠ j + 2 := fun h' => h1ne0 (by
      have hsub : (j + 2) - (j + 1) = 0 := sub_eq_zero.mpr h'.symm
      have : (j + 2) - (j + 1) = (1 : Fin m) := by rw [← h11]; abel
      exact this.symm.trans hsub)
    have h01 : i₀ ≠ i₁ := fun h' => hdne (by rw [← hg0, ← hg1, h'])
    have h0a : i₀ ≠ ia := fun h' => hj_j1 (Fin.succ_injective _ (crtEvenPoint_injective hm2
      (by rw [← hp0_j, ← hya_p, ← hg0, ← hga, h'])))
    have h0b : i₀ ≠ ib := fun h' => Fin.succ_ne_zero j (crtEvenPoint_injective hm2
      (by rw [← hp0_j, ← hyb_p, ← hg0, ← hgb, h']))
    have h0c : i₀ ≠ ic := fun h' => hj_j2 (Fin.succ_injective _ (crtEvenPoint_injective hm2
      (by rw [← hp0_j, ← hyc_p, ← hg0, ← hgc, h'])))
    have h1a : i₁ ≠ ia := fun h' => hj_j1 (Fin.succ_injective _ (crtEvenPoint_injective hm2
      (by rw [← hp1_j, ← hya_p, ← hg1, ← hga, h'])))
    have h1b : i₁ ≠ ib := fun h' => Fin.succ_ne_zero j (crtEvenPoint_injective hm2
      (by rw [← hp1_j, ← hyb_p, ← hg1, ← hgb, h']))
    have h1c : i₁ ≠ ic := fun h' => hj_j2 (Fin.succ_injective _ (crtEvenPoint_injective hm2
      (by rw [← hp1_j, ← hyc_p, ← hg1, ← hgc, h'])))
    have hab : ia ≠ ib := fun h' => Fin.succ_ne_zero (j + 1) (crtEvenPoint_injective hm2
      (by rw [← hya_p, ← hyb_p, ← hga, ← hgb, h']))
    have hac : ia ≠ ic := fun h' => hj1_j2 (Fin.succ_injective _ (crtEvenPoint_injective hm2
      (by rw [← hya_p, ← hyc_p, ← hga, ← hgc, h'])))
    have hbc : ib ≠ ic := fun h' => (Fin.succ_ne_zero (j + 2)).symm (crtEvenPoint_injective hm2
      (by rw [← hyb_p, ← hyc_p, ← hgb, ← hgc, h']))
    have he2_h : e2 (h : ZMod (2 * h)) = (1, 0) := by
      apply Prod.ext
      · have hodd_h : Odd h := (Nat.coprime_two_left).mp (coprime_two_mersenne hm2)
        obtain ⟨q, hq⟩ := hodd_h
        have hcast : (e2 (h : ZMod (2 * h))).1 = (h : ZMod 2) := by dsimp [e2]; simp
        rw [hcast, hq]; push_cast
        have h20 : (2 : ZMod 2) = 0 := by decide
        rw [h20, zero_mul, zero_add]
      · have hcast : (e2 (h : ZMod (2 * h))).2 = (h : ZMod h) := by dsimp [e2]; simp
        rw [hcast, ZMod.natCast_self]
    have hstep : ∀ t : Fin m,
        2 • (crtEvenPoint hm2 t.succ - crtEvenPoint hm2 0) + (h : ZMod (2 * h)) =
        crtEvenPoint hm2 (t + 1).succ - crtEvenPoint hm2 0 := by
      intro t
      apply e2.injective
      simp only [map_add, map_nsmul, map_sub, he2_h]
      have ht0 : e2 (crtEvenPoint hm2 0) = (0, 0) := by dsimp [e2, crtEvenPoint]; simp
      have hts : ∀ s : Fin m, e2 (crtEvenPoint hm2 s.succ) = (1, (2 : ZMod h) ^ s.val) := by
        intro s; dsimp [e2, crtEvenPoint]; simp
      rw [ht0, hts t, hts (t + 1)]
      apply Prod.ext
      · simp; decide
      · rw [two_smul]
        simp only [Prod.snd_add, Prod.snd_sub, sub_zero, add_zero]
        rw [← two_mul, two_mul_pow_succ t]
    have hchain1 : 2 • (proj4 h (gL i₀) - proj4 h (gL ib)) + (h : ZMod (2 * h)) =
        proj4 h (gL ia) - proj4 h (gL ib) := by
      rw [hg0, hga, hgb, hp0_j, hya_p, hyb_p]
      exact hstep j
    have hchain2 : 2 • (proj4 h (gL ia) - proj4 h (gL ib)) + (h : ZMod (2 * h)) =
        proj4 h (gL ic) - proj4 h (gL ib) := by
      rw [hga, hgb, hgc, hya_p, hyb_p, hyc_p]
      have h12 : (j + 1) + 1 = j + 2 := by rw [← h11]; abel
      rw [← h12]
      exact hstep (j + 1)
    exact zmod_four_point_doubling_obstruction hh hgL_val
      h01 h0a h0b h0c h1a h1b h1c hab hac hbc
      (by rw [hg0, hg1]; exact hdup) hchain1 hchain2

private lemma isValidMod_affine_image {N : ℕ} {A : Finset (ZMod N)} (hval : IsValidMod A)
    (u : (ZMod N)ˣ) (t : ZMod N) :
    IsValidMod (A.image (fun x => (u : ZMod N) * x + t)) := by
  let f : ZMod N → ZMod N := fun x => (u : ZMod N) * x + t
  have hf_inj : Function.Injective f := by
    intro x y hxy; exact u.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  intro m hm_sum hm_val y hy
  obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hy
  let m' : ZMod N → ℕ := fun x => m (f x)
  have hm'_sum : ∑ x ∈ A, m' x = #A := by
    have h1 := Finset.sum_image (f := m) (g := f) (s := A) (fun _ _ _ _ h' => hf_inj h')
    rw [Finset.card_image_of_injective A hf_inj] at hm_sum
    exact h1.symm.trans hm_sum
  have hm'_val : ∑ x ∈ A, (m' x : ZMod N) * x = ∑ x ∈ A, x := by
    have h1 : ∑ x ∈ A, (m' x : ZMod N) * f x = ∑ x ∈ A, f x := by
      have hl := Finset.sum_image (f := fun z => (m z : ZMod N) * z) (g := f) (s := A)
        (fun _ _ _ _ h' => hf_inj h')
      have hr := Finset.sum_image (f := id) (g := f) (s := A)
        (fun _ _ _ _ h' => hf_inj h')
      simpa [m'] using hl.symm.trans (hm_val.trans hr)
    have hlin : ∑ x ∈ A, (m' x : ZMod N) * ((u : ZMod N) * x + t) =
        (u : ZMod N) * (∑ x ∈ A, (m' x : ZMod N) * x) + (∑ x ∈ A, (m' x : ZMod N)) * t := by
      simp_rw [mul_add, ← mul_assoc, mul_comm _ (u : ZMod N), mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
    have hlin2 : ∑ x ∈ A, ((u : ZMod N) * x + t) =
        (u : ZMod N) * (∑ x ∈ A, x) + (#A : ZMod N) * t := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hcnt : ∑ x ∈ A, (m' x : ZMod N) = (#A : ZMod N) := by
      rw [← Nat.cast_sum, hm'_sum]
    dsimp [f] at h1
    rw [hlin, hlin2, hcnt] at h1
    exact u.isUnit.mul_right_inj.mp (add_right_cancel h1)
  exact hval m' hm'_sum hm'_val a haA

private theorem affine_image_no_lift {h : ℕ} (hh : 0 < h) {A : Finset (ZMod (2 * h))}
    (hno : ¬ ∃ L : Finset (ZMod (4 * h)), #L = #A + 1 ∧ IsValidMod L ∧ L.image (proj4 h) = A)
    (u : (ZMod (2 * h))ˣ) (t : ZMod (2 * h)) :
    ¬ ∃ L : Finset (ZMod (4 * h)),
      #L = #(A.image (fun x => (u : ZMod (2 * h)) * x + t)) + 1 ∧
      IsValidMod L ∧
      L.image (proj4 h) = A.image (fun x => (u : ZMod (2 * h)) * x + t) := by
  have : NeZero (2 * h) := ⟨by omega⟩
  have : NeZero (4 * h) := ⟨by omega⟩
  have hf_inj : Function.Injective (fun x : ZMod (2 * h) => (u : ZMod (2 * h)) * x + t) := by
    intro x y hxy; exact u.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  have hcop2 : Nat.Coprime (u : ZMod (2 * h)).val (2 * h) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have hcop4 : Nat.Coprime (u : ZMod (2 * h)).val (4 * h) := by
    have h2 : Nat.Coprime (u : ZMod (2 * h)).val 2 := hcop2.coprime_dvd_right (dvd_mul_right 2 h)
    have hh' : Nat.Coprime (u : ZMod (2 * h)).val h := hcop2.coprime_dvd_right (dvd_mul_left h 2)
    simpa [show 4 * h = 2 * 2 * h by ring] using (h2.mul_right h2).mul_right hh'
  let u' : (ZMod (4 * h))ˣ := ZMod.unitOfCoprime (u : ZMod (2 * h)).val hcop4
  have hu'_proj : proj4 h (u' : ZMod (4 * h)) = (u : ZMod (2 * h)) := by
    change proj4 h ((u : ZMod (2 * h)).val : ZMod (4 * h)) = (u : ZMod (2 * h))
    rw [proj4_natCast, ZMod.natCast_zmod_val]
  let t' : ZMod (4 * h) := (t.val : ZMod (4 * h))
  have ht'_proj : proj4 h t' = t := by
    dsimp [t']; rw [proj4_natCast, ZMod.natCast_zmod_val]
  let u'inv : ZMod (4 * h) := ↑(u'⁻¹)
  let uinv : ZMod (2 * h) := ↑(u⁻¹)
  let φ : ZMod (4 * h) → ZMod (4 * h) := fun y => u'inv * y + -(u'inv * t')
  have hφ_inj : Function.Injective φ := by
    intro x y hxy; exact u'⁻¹.isUnit.mul_right_inj.mp (add_right_cancel hxy)
  have hφ_proj : ∀ y : ZMod (4 * h), proj4 h (φ y) = uinv * (proj4 h y - t) := by
    intro y
    have hinv_proj : proj4 h u'inv = uinv := by
      have hmul : proj4 h ((u' : ZMod (4 * h)) * u'inv) = 1 := by
        dsimp [u'inv]; rw [Units.mul_inv, map_one]
      rw [map_mul, hu'_proj] at hmul
      exact u.isUnit.mul_right_inj.mp (hmul.trans (Units.mul_inv u).symm)
    dsimp [φ]
    rw [map_add, map_neg, map_mul, map_mul, hinv_proj, ht'_proj]
    ring
  rintro ⟨L, hL_card, hL_val, hL_img⟩
  apply hno
  refine ⟨L.image φ, ?_, isValidMod_affine_image hL_val u'⁻¹ (-(u'inv * t')), ?_⟩
  · rw [Finset.card_image_of_injective L hφ_inj, hL_card,
      Finset.card_image_of_injective A hf_inj]
  · ext z
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, ⟨y, hyL, rfl⟩, rfl⟩
      rw [hφ_proj y]
      have hyA : proj4 h y ∈ A.image (fun x => (u : ZMod (2 * h)) * x + t) := by
        rw [← hL_img]; exact Finset.mem_image_of_mem _ hyL
      obtain ⟨a, haA, ha_eq⟩ := Finset.mem_image.mp hyA
      have hcalc : uinv * (proj4 h y - t) = a := by
        dsimp [uinv]
        rw [← ha_eq, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hcalc]
      exact haA
    · intro hzA
      have hmem : (u : ZMod (2 * h)) * z + t ∈ L.image (proj4 h) := by
        rw [hL_img]; exact Finset.mem_image_of_mem _ hzA
      obtain ⟨y, hyL, hy_eq⟩ := Finset.mem_image.mp hmem
      refine ⟨φ y, ⟨y, hyL, rfl⟩, ?_⟩
      dsimp [uinv] at hφ_proj
      rw [hφ_proj y, hy_eq, add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]

private lemma evenCandidate_image_eq_affine {m : ℕ} (hm : 2 ≤ m) :
    Finset.univ.image (evenCandidate m) =
      (Finset.univ.image (crtEvenPoint hm)).image
        (fun x => ((-1 : (ZMod (2 * mersenneMod m))ˣ) : ZMod _) * x + 1) := by
  let e2 := ZMod.chineseRemainder (coprime_two_mersenne hm)
  have hmod2 (j : ℕ) (hj : j ≠ 0) : (2 : ZMod 2) ^ j = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow hj]
  have hcoord : ∀ i : Fin (m + 1),
      evenCandidate m i =
        ((-1 : (ZMod (2 * mersenneMod m))ˣ) : ZMod _) * crtEvenPoint hm i + 1 := by
    intro i
    apply e2.injective
    have hrhs : e2 (((-1 : (ZMod (2 * mersenneMod m))ˣ) : ZMod _) * crtEvenPoint hm i + 1) =
        (1, 1) - Fin.cases (0, 0) (fun j => (1, (2 : ZMod (mersenneMod m)) ^ j.val)) i := by
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, map_add, map_neg, map_one,
        crtEvenPoint, e2, RingEquiv.apply_symm_apply]
      ext <;> simp [sub_eq_neg_add]
    rw [hrhs]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [evenCandidate, Fin.cases_zero, map_one]; apply Prod.ext <;> simp
    · by_cases hz : j.val = 0
      · simp only [evenCandidate, Fin.cases_succ, hz, ↓reduceIte, map_zero, pow_zero]
        apply Prod.ext <;> simp
      · change e2 (if j.val = 0 then 0 else 2 ^ m - 2 ^ j.val) =
          (1, 1) - (1, (2 : ZMod (mersenneMod m)) ^ j.val)
        rw [ite_eq_right hz]
        simp only [map_sub, map_pow, map_ofNat]
        apply Prod.ext
        · change (2 : ZMod 2) ^ m - (2 : ZMod 2) ^ j.val = 1 - 1
          rw [hmod2 m (by omega), hmod2 j.val hz]; simp
        · change (2 : ZMod (mersenneMod m)) ^ m - (2 : ZMod (mersenneMod m)) ^ j.val =
            1 - (2 : ZMod (mersenneMod m)) ^ j.val
          rw [two_pow_m_eq_one m]
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨crtEvenPoint hm i, ⟨i, rfl⟩, (hcoord i).symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, hcoord i⟩

/-- **No Valid One-Step Lift (Original Coordinates)**:
For every `m ≥ 3` (all even sizes `s = m + 1 ≥ 4`), the explicit even A-type construction has
no valid one-step lift in `ZMod (4 * (2^m - 1))`. -/
theorem even_construction_no_lift {m : ℕ} (hm : 3 ≤ m) :
    ¬ ∃ L : Finset (ZMod (4 * mersenneMod m)),
      #L = #(Finset.univ.image (evenCandidate m)) + 1 ∧
      IsValidMod L ∧
      L.image (proj4 (mersenneMod m)) = Finset.univ.image (evenCandidate m) := by
  have hm2 : 2 ≤ m := by omega
  have hA_card : #(Finset.univ.image (crtEvenPoint hm2)) = m + 1 := by
    rw [Finset.card_image_of_injective _ (crtEvenPoint_injective hm2),
      Finset.card_univ, Fintype.card_fin]
  rw [evenCandidate_image_eq_affine hm2]
  exact affine_image_no_lift (mersenneMod_pos hm2)
    (by rw [hA_card]; exact crtEvenSet_no_lift hm) (-1) 1

/-- **No Valid One-Step Lift (Full Affine Equivalence Class)**:
For every `m ≥ 3` and every invertible affine map `x ↦ u * x + t` on `ZMod (2 * (2^m - 1))`,
the affine image of the even A-type construction has no valid one-step lift in
`ZMod (4 * (2^m - 1))`. -/
theorem even_construction_affine_no_lift {m : ℕ} (hm : 3 ≤ m)
    (u : (ZMod (2 * mersenneMod m))ˣ) (t : ZMod (2 * mersenneMod m)) :
    ¬ ∃ L : Finset (ZMod (4 * mersenneMod m)),
      #L = #((Finset.univ.image (evenCandidate m)).image (fun x => (u : ZMod _) * x + t)) + 1 ∧
      IsValidMod L ∧
      L.image (proj4 (mersenneMod m)) =
        (Finset.univ.image (evenCandidate m)).image (fun x => (u : ZMod _) * x + t) :=
  affine_image_no_lift (mersenneMod_pos (by omega)) (even_construction_no_lift hm) u t

/-! ### Section 4: Mersenne Over-Folding Depth Obstruction and Step-1 Rigidity -/

/-- Binary coin splitting: for every `k ≥ 1` and every `t ∈ [k, 2^k - 1]`, there is a multiset
of `t` powers of two from `{1, 2, ..., 2^(k - 1)}` summing to `2^k - 1`. -/
private lemma exists_binary_coins_sum_pow_sub_one {k : ℕ} (_hk : 1 ≤ k) :
    ∀ t : ℕ, k ≤ t → t ≤ 2 ^ k - 1 →
      ∃ c : Fin k → ℕ, (∑ j : Fin k, c j = t) ∧ (∑ j : Fin k, c j * 2 ^ j.val = 2 ^ k - 1) := by
  intro t hkt ht_le
  obtain ⟨d, rfl⟩ : ∃ d, t = k + d := ⟨t - k, by omega⟩
  induction d with
  | zero =>
    refine ⟨fun _ => 1, by simp, ?_⟩
    simpa [binWeight, mersenneMod] using binWeight_sum k
  | succ d ih =>
    obtain ⟨c, hc_cnt, hc_sum⟩ := ih (by omega) (by omega)
    -- Since `k + d < 2^k - 1`, some denomination `2^j` with `j ≥ 1` has `c j ≥ 1`.
    have hex : ∃ j : Fin k, 0 < j.val ∧ 0 < c j := by
      by_contra hnone
      push Not at hnone
      have hle : ∑ j : Fin k, c j * 2 ^ j.val ≤ ∑ j : Fin k, c j := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj0 : j.val = 0
        · rw [hj0, pow_zero, mul_one]
        · have hc0 : c j = 0 := Nat.eq_zero_of_le_zero (hnone j (by omega))
          rw [hc0, zero_mul]
      omega
    obtain ⟨j, hj_pos, hcj_pos⟩ := hex
    let jprev : Fin k := ⟨j.val - 1, by omega⟩
    have hj_ne : j ≠ jprev := by
      intro h'; have := congrArg Fin.val h'; dsimp [jprev] at this; omega
    let c' : Fin k → ℕ := fun s =>
      if s = j then c s - 1 else if s = jprev then c s + 2 else c s
    refine ⟨c', ?_, ?_⟩
    · have h1 : ∑ s : Fin k, c' s + 1 = ∑ s : Fin k, c s + 2 := by
        have hstep : ∀ s : Fin k, c' s + (if s = j then 1 else 0) =
            c s + (if s = jprev then 2 else 0) := by
          intro s
          dsimp [c']
          by_cases sj : s = j
          · subst sj; simp [hj_ne]; omega
          · by_cases sp : s = jprev
            · subst sp; simp [sj]
            · simp [sj, sp]
        have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun s _ => hstep s)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
        exact hsum
      omega
    · have h2pow : 2 ^ j.val = 2 * 2 ^ jprev.val := by
        dsimp [jprev]
        conv_lhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ']
      have hstep : ∀ s : Fin k, c' s * 2 ^ s.val + (if s = j then 2 ^ j.val else 0) =
          c s * 2 ^ s.val + (if s = jprev then 2 * 2 ^ jprev.val else 0) := by
        intro s
        dsimp [c']
        by_cases sj : s = j
        · subst sj; simp only [↓reduceIte, hj_ne, add_zero]
          have : (c s - 1) * 2 ^ s.val + 2 ^ s.val = c s * 2 ^ s.val := by
            have h1 : 1 ≤ c s := hcj_pos
            zify [h1]; ring
          exact this
        · by_cases sp : s = jprev
          · subst sp; simp only [sj, ↓reduceIte, add_zero]; ring
          · simp [sj, sp]
      have hsum := Finset.sum_congr (s₁ := (univ : Finset (Fin k))) rfl (fun s _ => hstep s)
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum
      omega

/-- **Mersenne Over-Folding Obstruction (Canonical Binary Family)**:
Whenever `1 ≤ k < n < 2^k` (i.e. `k > ⌊log₂ n⌋`), the canonical `k`-times-folded binary `n`-tuple
`i ↦ 2^i` in `ZMod (2^n - 2^k)` is NOT valid. -/
theorem canonical_binary_not_valid_of_lt_two_pow {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hn : n < 2 ^ k) :
    ¬ ValidTuple (fun i : Fin n => (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val) := by
  intro hval
  obtain ⟨c, hc_cnt, hc_sum⟩ := exists_binary_coins_sum_pow_sub_one hk n (by omega) (by omega)
  let K : Fin n → ℕ := fun i => if hi : i.val < k then c ⟨i.val, hi⟩ else 0
  have hK_cnt : ∑ i : Fin n, K i = n := by
    have hbij : ∑ i : Fin n, K i = ∑ j : Fin k, c j := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k) K]
      have hzero : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), K i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hnot : ¬ i.val < k := (Finset.mem_filter.mp hi).2
        dsimp [K]; exact dite_eq_right (fun hlt => False.elim (hnot hlt))
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ _ i₂ _ h' => Fin.ext (congrArg (Fin.val (n := k)) h'))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
        (fun i hi => by
          have hlt : i.val < k := (Finset.mem_filter.mp hi).2
          dsimp [K]; exact dite_eq_left hlt)
    rw [hbij, hc_cnt]
  have hK_val : ∑ i : Fin n, K i • (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val =
      ∑ i : Fin n, (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val := by
    have hlhs : ∑ i : Fin n, K i • (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val =
        ((2 ^ k - 1 : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by
      have hnat : ∑ i : Fin n, K i * 2 ^ i.val = 2 ^ k - 1 := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : Fin n => i.val < k)
          (fun i => K i * 2 ^ i.val)]
        have hzero : ∑ i ∈ univ.filter (fun i : Fin n => ¬ i.val < k), K i * 2 ^ i.val = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot : ¬ i.val < k := (Finset.mem_filter.mp hi).2
          dsimp [K]; rw [dite_eq_right (fun hlt => False.elim (hnot hlt)), zero_mul]
        rw [hzero, add_zero]
        have hbij : ∑ i ∈ univ.filter (fun i : Fin n => i.val < k), K i * 2 ^ i.val =
            ∑ j : Fin k, c j * 2 ^ j.val :=
          Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => mem_univ _)
            (fun i₁ _ i₂ _ h' => Fin.ext (congrArg (Fin.val (n := k)) h'))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
            (fun i hi => by
              have hlt : i.val < k := (Finset.mem_filter.mp hi).2
              dsimp [K]; rw [dite_eq_left hlt])
        rw [hbij, hc_sum]
      calc ∑ i : Fin n, K i • (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val
          = ((∑ i : Fin n, K i * 2 ^ i.val : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by
            simp only [nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        _ = ((2 ^ k - 1 : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by rw [hnat]
    have hrhs : ∑ i : Fin n, (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val =
        ((2 ^ k - 1 : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by
      have hgeom : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
        simpa [binWeight, mersenneMod] using binWeight_sum n
      have hpow_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hsplit : 2 ^ n - 1 = (2 ^ n - 2 ^ k) + (2 ^ k - 1) := by omega
      calc ∑ i : Fin n, (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val
          = ((∑ i : Fin n, 2 ^ i.val : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by
            simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]
        _ = ((2 ^ n - 1 : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by rw [hgeom]
        _ = (((2 ^ n - 2 ^ k) + (2 ^ k - 1) : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by rw [hsplit]
        _ = ((2 ^ k - 1 : ℕ) : ZMod (2 ^ n - 2 ^ k)) := by
            rw [Nat.cast_add, ZMod.natCast_self, zero_add]
    rw [hlhs, hrhs]
  have hlast := hval K hK_cnt hK_val ⟨n - 1, by omega⟩
  have hnotlt : ¬ (n - 1 < k) := by omega
  dsimp [K] at hlast
  rw [dite_eq_right (fun hlt => False.elim (hnotlt hlt))] at hlast
  omega

/-- Shifted version: `{2^i - 1 : 0 ≤ i < n}` is not valid in `ZMod (2^n - 2^k)` whenever
`1 ≤ k < n < 2^k`. -/
theorem canonical_binary_shifted_not_valid_of_lt_two_pow {n k : ℕ}
    (hk : 1 ≤ k) (hkn : k < n) (hn : n < 2 ^ k) :
    ¬ ValidTuple (fun i : Fin n => (2 : ZMod (2 ^ n - 2 ^ k)) ^ i.val - 1) := by
  intro hval
  apply canonical_binary_not_valid_of_lt_two_pow hk hkn hn
  simpa [sub_add_cancel] using N6Core.validTuple_add_const hval 1

/-- **Step-1 Rigidity of the Mersenne Construction**:
For every `m ≥ 3`, in any valid one-step lift `L ⊆ ZMod (2 * (2^m - 1))` of the Mersenne
construction `A = {2^i : 0 ≤ i < m} ⊆ ZMod (2^m - 1)` duplicating `2^r`, all non-duplicated
elements of `L` must have the exact same parity modulo `2` (forcing `L` to be a translation and
power-of-2 scaling of the canonical binary lift `{2^i : 0 ≤ i < m + 1}`). -/
theorem mersenne_one_step_lift_rigid {m : ℕ} (hm : 3 ≤ m)
    {L : Finset (ZMod (2 * mersenneMod m))}
    (hL_card : #L = m + 1) (hL_val : IsValidMod L)
    (hL_img : L.image (proj2 (mersenneMod m)) =
      Finset.univ.image (fun i : Fin m => (2 : ZMod (mersenneMod m)) ^ i.val)) :
    let e2 := ZMod.chineseRemainder (coprime_two_mersenne (by omega : 2 ≤ m))
    ∃ r : Fin m, ∃ b : ZMod 2,
      ∀ x ∈ L, proj2 (mersenneMod m) x ≠ (2 : ZMod (mersenneMod m)) ^ r.val →
        (e2 x).1 = b := by
  classical
  let hm2 : 2 ≤ m := by omega
  let : NeZero m := ⟨by omega⟩
  let h := mersenneMod m
  have hh : 0 < h := mersenneMod_pos hm2
  let e2 := ZMod.chineseRemainder (coprime_two_mersenne hm2)
  have hp_inj : Function.Injective (fun i : Fin m => (2 : ZMod h) ^ i.val) := by
    intro a b hab
    have he := (ZMod.natCast_eq_natCast_iff (2 ^ a.val) (2 ^ b.val) h).mp (by simpa using hab)
    have hnat : 2 ^ a.val = 2 ^ b.val := by
      simpa only [Nat.ModEq, h, Nat.mod_eq_of_lt (two_pow_lt_mersenne hm2 a),
        Nat.mod_eq_of_lt (two_pow_lt_mersenne hm2 b)] using he
    exact Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) hnat)
  have hA_card : #(Finset.univ.image (fun i : Fin m => (2 : ZMod h) ^ i.val)) = m := by
    rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  -- Extract the duplicated point `2^r` and its two lifts `d₀, d₁ ∈ L`.
  have hnotinj : ¬ Set.InjOn (proj2 h) (L : Set (ZMod (2 * h))) := by
    intro hinj
    have := Finset.card_image_of_injOn hinj
    rw [hL_img, hA_card] at this
    omega
  simp only [Set.InjOn, not_forall, exists_prop] at hnotinj
  obtain ⟨d₀, hd₀L, d₁, hd₁L, hproj_eq, hdne⟩ := hnotinj
  have hd_mem : proj2 h d₀ ∈ Finset.univ.image (fun i : Fin m => (2 : ZMod h) ^ i.val) := by
    rw [← hL_img]; exact Finset.mem_image_of_mem _ hd₀L
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hd_mem
  have hp0 : proj2 h d₀ = (2 : ZMod h) ^ r.val := hr.symm
  have hp1 : proj2 h d₁ = (2 : ZMod h) ^ r.val := hproj_eq.symm.trans hp0
  have hdup : d₁ - d₀ = (h : ZMod (2 * h)) := by
    have hsub0 : proj2 h (d₁ - d₀) = 0 := by rw [map_sub, hproj_eq, sub_self]
    rcases (proj2_eq_zero_iff hh _).mp hsub0 with h0 | hM'
    · exact False.elim (hdne (sub_eq_zero.mp h0).symm)
    · exact hM'
  -- Pick a preimage `y t ∈ L` for every `t : Fin m`, with `y r = d₀`.
  have hex_y : ∀ t : Fin m, ∃ y ∈ L, proj2 h y = (2 : ZMod h) ^ t.val := by
    intro t
    have hmem : (2 : ZMod h) ^ t.val ∈ L.image (proj2 h) := by
      rw [hL_img]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact Finset.mem_image.mp hmem
  choose y_raw hy_rawL hy_rawp using hex_y
  let y : Fin m → ZMod (2 * h) := fun t => if t = r then d₀ else y_raw t
  have hyL : ∀ t : Fin m, y t ∈ L := fun t => by dsimp [y]; split_ifs; exact hd₀L; exact hy_rawL t
  have hyp : ∀ t : Fin m, proj2 h (y t) = (2 : ZMod h) ^ t.val := fun t => by
    dsimp [y]
    split_ifs with ht
    · rw [ht, hp0]
    · exact hy_rawp t
  have hy_inj : Function.Injective y := by
    intro a b hab
    exact hp_inj (by dsimp only; rw [← hyp a, ← hyp b, hab])
  have hy_ne_d1 : ∀ t : Fin m, y t ≠ d₁ := by
    intro t hEq
    by_cases ht : t = r
    · subst ht; simp [y, hdne] at hEq
    · exact ht (hp_inj (by dsimp only; rw [← hyp t, hEq, hp1]))
  have hsubL : insert d₁ (Finset.univ.image y) ⊆ L := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | ⟨t, rfl⟩
    · exact hd₁L
    · exact hyL t
  have hd1_not_img : d₁ ∉ Finset.univ.image y := by
    intro hm'; obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hm'; exact hy_ne_d1 t ht
  have hcard_ins : (insert d₁ (Finset.univ.image y)).card = m + 1 := by
    rw [Finset.card_insert_of_notMem hd1_not_img, Finset.card_image_of_injective _ hy_inj,
      Finset.card_univ, Fintype.card_fin]
  have hL_decomp : insert d₁ (Finset.univ.image y) = L :=
    Finset.eq_of_subset_of_card_le hsubL (by rw [hcard_ins, hL_card])
  -- Compatibility `(e2 x).2 = proj2 h x`.
  have he2_snd : ∀ x : ZMod (2 * h), (e2 x).2 = proj2 h x := by
    intro x
    have : NeZero (2 * h) := ⟨by omega⟩
    rw [← ZMod.natCast_zmod_val x]
    simp only [map_natCast, Prod.snd_natCast]
  have he2_h : e2 (h : ZMod (2 * h)) = (1, 0) := by
    apply Prod.ext
    · have hodd_h : Odd h := (Nat.coprime_two_left).mp (coprime_two_mersenne hm2)
      obtain ⟨q, hq⟩ := hodd_h
      have hcast : (e2 (h : ZMod (2 * h))).1 = (h : ZMod 2) := by rw [map_natCast]; rfl
      rw [hcast, hq]; push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul, zero_add]
    · rw [he2_snd, proj2_natCast, ZMod.natCast_self]
  have hd01_fst : (e2 (d₀ + d₁)).1 = 1 := by
    have hd1_eq : d₁ = d₀ + (h : ZMod (2 * h)) := eq_add_of_sub_eq' hdup
    rw [hd1_eq, map_add, map_add, Prod.fst_add, Prod.fst_add, he2_h]
    have h2z : ∀ z : ZMod 2, z + (z + 1) = 1 := by decide
    exact h2z (e2 d₀).1
  have hd01_snd : (e2 (d₀ + d₁)).2 = (2 : ZMod h) ^ (r + 1 : Fin m).val := by
    rw [he2_snd, map_add, hp0, hp1, ← two_mul, two_mul_pow_succ r]
  -- Show all `t ≠ r` have `(e2 (y t)).1 = (e2 (y (r + 1))).1`.
  let b : ZMod 2 := (e2 (y (r + 1))).1
  have hall_eq : ∀ j : Fin m, j ≠ r → (e2 (y j)).1 = b := by
    intro j hjr
    by_cases hjr1 : j = r + 1
    · rw [hjr1]
    · by_contra hne_b
      have hsum_b : (e2 (y (r + 1))).1 + (e2 (y j)).1 = 1 := by
        have h2ne : ∀ u v : ZMod 2, v ≠ u → u + v = 1 := by decide
        exact h2ne b (e2 (y j)).1 hne_b
      have hjm1_ne_r : j - 1 ≠ r := fun h' => hjr1 (by rw [← h']; abel)
      -- Rival: omit `d₀ (= y r)`, `d₁`, and `y j`; add `+1` to `y (r + 1)` and `+2` to `y (j - 1)`.
      let kt : Fin m → ℕ := fun t =>
        (if t = r ∨ t = j then 0 else 1) + (if t = r + 1 then 1 else 0) +
        (if t = j - 1 then 2 else 0)
      let mf : ZMod (2 * h) → ℕ := fun x =>
        if hx : ∃ t : Fin m, y t = x then kt (Classical.choose hx) else 0
      have hmf_d1 : mf d₁ = 0 := by
        dsimp [mf]; exact dite_eq_right (fun ⟨t, ht⟩ => False.elim (hy_ne_d1 t ht))
      have hmf_y : ∀ t : Fin m, mf (y t) = kt t := by
        intro t
        have hex : ∃ s : Fin m, y s = y t := ⟨t, rfl⟩
        dsimp [mf]; rw [dite_eq_left hex]; congr 1; exact hy_inj (Classical.choose_spec hex)
      have hkt_delta : ∀ t : Fin m, ((kt t : ℤ) - 1) =
          -(if t = r then (1 : ℤ) else 0) - (if t = j then (1 : ℤ) else 0) +
          (if t = r + 1 then (1 : ℤ) else 0) + (if t = j - 1 then (2 : ℤ) else 0) := by
        intro t
        dsimp [kt]
        push_cast
        by_cases tr : t = r
        · subst tr; simp only [true_or, ↓reduceIte, hjr.symm]; split_ifs <;> omega
        · by_cases tj : t = j
          · subst tj; simp only [tr, or_true, ↓reduceIte]; split_ifs <;> omega
          · simp only [tr, tj, or_self, ↓reduceIte]; split_ifs <;> omega
      have hmf_sum : ∑ x ∈ L, mf x = #L := by
        rw [hL_card, ← hL_decomp, Finset.sum_insert hd1_not_img, hmf_d1, zero_add,
          Finset.sum_image (fun _ _ _ _ h' => hy_inj h')]
        have h1 : ∑ t : Fin m, mf (y t) = ∑ t : Fin m, kt t :=
          Finset.sum_congr rfl fun t _ => hmf_y t
        rw [h1]
        have hZ : ((∑ t : Fin m, kt t : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) := by
          have hsub : ∑ t : Fin m, ((kt t : ℤ) - 1) = 1 := by
            simp_rw [hkt_delta]
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have hrew : ∑ t : Fin m, ((kt t : ℤ) - 1) = ((∑ t : Fin m, kt t : ℕ) : ℤ) - (m : ℤ) := by
            rw [Finset.sum_sub_distrib, Nat.cast_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, mul_one]
          omega
        exact_mod_cast hZ
      have hmf_val : ∑ x ∈ L, (mf x : ZMod (2 * h)) * x = ∑ x ∈ L, x := by
        rw [← hL_decomp]
        rw [Finset.sum_insert hd1_not_img, Finset.sum_insert hd1_not_img,
          hmf_d1, Nat.cast_zero, zero_mul, zero_add,
          Finset.sum_image (fun _ _ _ _ h' => hy_inj h'),
          Finset.sum_image (fun _ _ _ _ h' => hy_inj h')]
        have h1 : ∑ t : Fin m, (mf (y t) : ZMod (2 * h)) * y t =
            ∑ t : Fin m, (kt t : ZMod (2 * h)) * y t :=
          Finset.sum_congr rfl fun t _ => by rw [hmf_y t]
        rw [h1]
        suffices hdiff : ∑ t : Fin m, ((kt t : ℤ) - 1) • y t = d₁ by
          have hcast : ∀ t : Fin m, (kt t : ZMod (2 * h)) * y t = ((kt t : ℤ) - 1) • y t + y t := by
            intro t; rw [sub_smul, one_smul, zsmul_eq_mul, Int.cast_natCast, sub_add_cancel]
          calc ∑ t : Fin m, (kt t : ZMod (2 * h)) * y t
              = ∑ t : Fin m, (((kt t : ℤ) - 1) • y t + y t) :=
                Finset.sum_congr rfl fun t _ => hcast t
            _ = (∑ t : Fin m, ((kt t : ℤ) - 1) • y t) + ∑ t : Fin m, y t := Finset.sum_add_distrib
            _ = d₁ + ∑ t : Fin m, y t := by rw [hdiff]
        have hsum_y : ∑ t : Fin m, ((kt t : ℤ) - 1) • y t =
            -y r - y j + y (r + 1) + (2 : ZMod (2 * h)) * y (j - 1) := by
          simp only [hkt_delta, add_smul, sub_smul, neg_smul, Finset.sum_add_distrib,
            Finset.sum_sub_distrib, Finset.sum_neg_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, one_smul]
          have h2z : ∀ z : ZMod (2 * h), (2 : ℤ) • z = (2 : ZMod (2 * h)) * z := fun z => by
            rw [zsmul_eq_mul]; norm_cast
          rw [h2z]
        rw [hsum_y]
        have hyr : y r = d₀ := by simp [y]
        rw [hyr]
        -- Equivalent to `(y (r + 1) - y j + 2 * y (j - 1)) = d₀ + d₁`.
        suffices hgoal : y (r + 1) - y j + (2 : ZMod (2 * h)) * y (j - 1) = d₀ + d₁ by
          calc -d₀ - y j + y (r + 1) + 2 * y (j - 1)
              = (y (r + 1) - y j + 2 * y (j - 1)) - d₀ := by abel
            _ = d₀ + d₁ - d₀ := by rw [hgoal]
            _ = d₁ := by abel
        apply e2.injective
        apply Prod.ext
        · rw [hd01_fst]
          simp only [map_add, map_sub, map_mul, map_ofNat, Prod.fst_add, Prod.fst_sub,
            Prod.fst_mul, Prod.fst_ofNat]
          have h20 : (2 : ZMod 2) = 0 := by decide
          rw [h20, zero_mul, add_zero]
          have hneg : ∀ z : ZMod 2, -z = z := by decide
          rw [sub_eq_add_neg, hneg]
          exact hsum_b
        · rw [hd01_snd]
          simp only [map_add, map_sub, map_mul, map_ofNat, Prod.snd_add, Prod.snd_sub,
            Prod.snd_mul, Prod.snd_ofNat, he2_snd, hyp]
          rw [two_mul_pow_pred j]
          abel
      have hcontra := hL_val mf hmf_sum hmf_val d₁ hd₁L
      rw [hmf_d1] at hcontra
      exact absurd hcontra (by decide)
  refine ⟨r, b, ?_⟩
  intro x hxL hxne
  rw [← hL_decomp] at hxL
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hxL
  rcases hxL with rfl | ⟨t, rfl⟩
  · exact False.elim (hxne hp1)
  · have htr : t ≠ r := fun h' => hxne (by rw [hyp, h'])
    exact hall_eq t htr

end MinModulusGap.FoldObs
