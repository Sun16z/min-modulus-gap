import MinModulusGapFold
import MinModulusGapAH

/-!
# Reduction of Conjecture 1 to the A-type conjecture and sparse moduli

**Descent.** Fold a valid `n`-subset of `ZMod N` along half-turn pairs (`cyclic_fold`) until no
half-turn pair is left. This gives `N = 2^k · M` and `n = s + k`, together with a half-turn-free
valid `s`-subset of `ZMod M` (`descent`).

**Reduction.** Assume the weak A-type conjecture: every half-turn-free valid `s`-subset of
`ZMod M` has `2^s ≤ M + 2`. Then every valid `n`-subset of `ZMod N` satisfies
Conjecture 1, `2^n ≤ N + 2^⌊log₂ n⌋`, unless `N = 2^n − 2^j` for some `j` with `2^j > n`
(`reduction`).

**Critical modulus.** Combining this with one fold and induction on `n`, a counterexample can sit
only at the single modulus `N = 2^n − 2^(⌊log₂ n⌋ + 1)`, and only when `n` is not a power of two
(`conjecture_of_typeA_and_critical`).

So under the A-type conjecture, a counterexample to Conjecture 1 can only sit at a modulus of the
sparse form `2^n − 2^j`. Such a modulus arises from a half-turn-free endpoint at
`M = 2^s − 1` or `M = 2^s − 2` lifted `k` times.
-/

open Finset

namespace MinModulusGap.Reduction

open MinModulusGap.AH MinModulusGap.Fold

/-- **Descent.** Folding along half-turn pairs ends in a half-turn-free valid set. -/
theorem descent : ∀ (n N : ℕ) (A : Finset (ZMod N)), 0 < N → #A = n → IsValidMod A →
    ∃ k s M : ℕ, N = 2 ^ k * M ∧ n = s + k ∧ 0 < M ∧
      ∃ E : Finset (ZMod M), #E = s ∧ IsValidMod E ∧ HalfTurnFree E := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N A hN hA hval
    by_cases hH : HalfTurnFree A
    · exact ⟨0, n, N, by simp, by simp, hN, A, hA, hval, hH⟩
    · simp only [HalfTurnFree, not_forall, not_not] at hH
      obtain ⟨a, ha, b, hb, hab, h2⟩ := hH
      have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
      have hn2 : 2 ≤ n := by
        rw [← hA]
        exact Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hN2, hpos, B, hB, hBv⟩ := cyclic_fold hA hval ha hb hab h2
      obtain ⟨k, s, M, hNM, hms, hM, E, hE, hEv, hEH⟩ := ih m (by omega) (N / 2) B hpos hB hBv
      refine ⟨k + 1, s, M, ?_, by omega, hM, E, hE, hEv, hEH⟩
      rw [hN2, hNM, pow_succ]
      ring

/-- **Reduction of Conjecture 1.** Under the weak A-type conjecture, every valid `n`-subset of
`ZMod N` satisfies Conjecture 1 or has `N = 2^n − 2^j` with `2^j > n`. -/
theorem reduction
    (hA : ∀ (s M : ℕ) (E : Finset (ZMod M)), 0 < M → #E = s → IsValidMod E →
      HalfTurnFree E → 2 ^ s ≤ M + 2)
    (n N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hcard : #A = n)
    (hval : IsValidMod A) :
    2 ^ n ≤ N + 2 ^ Nat.log 2 n ∨ ∃ j, n < 2 ^ j ∧ N + 2 ^ j = 2 ^ n := by
  obtain ⟨k, s, M, hNM, hns, hM, E, hE, hEv, hEH⟩ := descent n N A hN hcard hval
  have hb := hA s M E hM hE hEv hEH
  have h2n : 2 ^ n = 2 ^ s * 2 ^ k := by rw [hns, pow_add]
  have hlog : ∀ j, 2 ^ j ≤ n → 2 ^ j ≤ 2 ^ Nat.log 2 n := fun j hj =>
    Nat.pow_le_pow_right (by norm_num) (Nat.le_log_of_pow_le (by norm_num) hj)
  rcases (show 2 ^ s ≤ M ∨ M + 1 = 2 ^ s ∨ M + 2 = 2 ^ s by omega) with hge | h1 | h2
  · -- the endpoint is above `2^s`: then `N ≥ 2^n`
    left
    rw [h2n, hNM]
    calc 2 ^ s * 2 ^ k ≤ M * 2 ^ k := Nat.mul_le_mul_right _ hge
      _ = 2 ^ k * M := Nat.mul_comm _ _
      _ ≤ 2 ^ k * M + 2 ^ Nat.log 2 n := Nat.le_add_right _ _
  · -- `M = 2^s − 1`: `N = 2^n − 2^k`
    have hN' : N + 2 ^ k = 2 ^ n := by
      rw [h2n, hNM, ← h1]; ring
    by_cases hk : 2 ^ k ≤ n
    · left; have := hlog k hk; omega
    · right; exact ⟨k, by omega, hN'⟩
  · -- `M = 2^s − 2`: `N = 2^n − 2^(k+1)`
    have hN' : N + 2 ^ (k + 1) = 2 ^ n := by
      rw [h2n, hNM, ← h2, pow_succ]; ring
    by_cases hk : 2 ^ (k + 1) ≤ n
    · left; have := hlog (k + 1) hk; omega
    · right; exact ⟨k + 1, by omega, hN'⟩

/-- In particular, the weak A-type conjecture together with Conjecture 1 at the sparse moduli
`2^n − 2^j` (`2^j > n`) implies Conjecture 1 for every `n ≥ 2`. -/
theorem conjecture_of_typeA_and_sparse
    (hA : ∀ (s M : ℕ) (E : Finset (ZMod M)), 0 < M → #E = s → IsValidMod E →
      HalfTurnFree E → 2 ^ s ≤ M + 2)
    (hS : ∀ (n N j : ℕ) (A : Finset (ZMod N)), 2 ≤ n → 0 < N → #A = n → IsValidMod A →
      n < 2 ^ j → N + 2 ^ j = 2 ^ n → False)
    (n N : ℕ) (hn : 2 ≤ n) (hN : 0 < N) (A : Finset (ZMod N)) (hcard : #A = n)
    (hval : IsValidMod A) :
    2 ^ n ≤ N + 2 ^ Nat.log 2 n := by
  rcases reduction hA n N hN A hcard hval with h | ⟨j, hj, hNj⟩
  · exact h
  · exact (hS n N j A hn hN hcard hval hj hNj).elim

/-- **Critical-modulus form.** Under the weak A-type conjecture, Conjecture 1 holds for every `n`
as soon as no valid `n`-subset exists at the single *critical* modulus
`N = 2^n − 2^(⌊log₂ n⌋ + 1)`; this is only needed when `⌊log₂(n − 1)⌋ = ⌊log₂ n⌋`, i.e. when `n`
is not a power of two.

Proof by strong induction on `n`. A half-turn-free set is handled by the A-type bound. Otherwise
one fold and the induction hypothesis give `N ≥ 2^n − 2^(⌊log₂(n−1)⌋ + 1)`, while `reduction`
forces `N = 2^n − 2^j` with `2^j > n`; together these pin `j = ⌊log₂ n⌋ + 1`. (When `n` is a power
of two the two constraints are incompatible, so no critical case arises.) -/
theorem conjecture_of_typeA_and_critical
    (hA : ∀ (s M : ℕ) (E : Finset (ZMod M)), 0 < M → #E = s → IsValidMod E →
      HalfTurnFree E → 2 ^ s ≤ M + 2)
    (hC : ∀ (n N : ℕ) (A : Finset (ZMod N)), 0 < N → #A = n → IsValidMod A →
      N + 2 ^ (Nat.log 2 n + 1) = 2 ^ n → Nat.log 2 (n - 1) = Nat.log 2 n → False) :
    ∀ (n N : ℕ) (A : Finset (ZMod N)), 0 < N → #A = n → IsValidMod A →
      2 ^ n ≤ N + 2 ^ Nat.log 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro N A hN hcard hval
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have h1 : 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 2 ^ Nat.log 2 n := Nat.one_le_two_pow
      omega
    have hL1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
    have hL2 : 2 ≤ 2 ^ Nat.log 2 n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) hL1
    by_cases hH : HalfTurnFree A
    · have := hA n N A hN hcard hval hH
      omega
    · simp only [HalfTurnFree, not_forall, not_not] at hH
      obtain ⟨a, ha, b, hb, hab, h2⟩ := hH
      have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hN2, hpos, B, hB, hBv⟩ := cyclic_fold hcard hval ha hb hab h2
      have hm := ih m (by omega) (N / 2) B hpos hB hBv
      -- one fold: `2^(m+1) ≤ N + 2^(log m + 1)`
      have hfold : 2 ^ (m + 1) ≤ N + 2 ^ (Nat.log 2 m + 1) := by
        rw [pow_succ, pow_succ]; omega
      rcases reduction hA (m + 1) N hN A hcard hval with h | ⟨j, hj, hNj⟩
      · exact h
      · exfalso
        have hjL : Nat.log 2 (m + 1) < j := Nat.log_lt_of_lt_pow (by omega) hj
        have hmono : Nat.log 2 m ≤ Nat.log 2 (m + 1) := Nat.log_mono_right (by omega)
        have hjle : j ≤ Nat.log 2 m + 1 := by
          have : 2 ^ j ≤ 2 ^ (Nat.log 2 m + 1) := by omega
          exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
        have hjeq : j = Nat.log 2 (m + 1) + 1 := by omega
        exact hC (m + 1) N A hN hcard hval (hjeq ▸ hNj) (by rw [Nat.add_sub_cancel]; omega)

end MinModulusGap.Reduction
