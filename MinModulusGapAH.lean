import MinModulusGapAHCore
import MinModulusGapC7
import MinModulusGapN5
import MinModulusGapN6
import MinModulusGapAHCert.T5N028
import MinModulusGapAHCert.T5N029
import MinModulusGapAHCert.T5N030
import MinModulusGapAHCert.T6N060
import MinModulusGapAHCert.T6N061
import MinModulusGapAHCert.H7N124
import MinModulusGapAHCert.H7N125
import MinModulusGapAHCert.H7N126

/-!
# The A-type conjecture for `n ≤ 7`

**A-type conjecture.** Let `n ≥ 3`. If `A ⊆ ZMod N` is a valid `n`-subset in which no two elements
differ by a half turn (`2 • (a - b) ≠ 0` for `a ≠ b`, i.e. `a - b ≠ N / 2`), then
`N ≥ 2^n - 2` for even `n` and `N ≥ 2^n - 1` for odd `n`. Constructions attaining these values
(`{2^k - 1}` mod `2^n - 1` for odd `n`, `{0, 1} ∪ {2^(n-1) - 2^j : 1 ≤ j ≤ n - 2}` mod `2^n - 2`
for even `n`) are valid and half-turn free; this was checked by computer for `3 ≤ n ≤ 11`.

Here the lower bounds are proved for `n = 3, …, 7` (values `7, 14, 31, 62, 127`):
* `n = 3, 4` follow from the existing no-order-2-difference theorems;
* `n = 5, 6, 7` combine `N_min(n) = 28, 60, 124` with kernel-checked half-turn-free searches at the
  remaining moduli (`MinModulusGapAHCert`, `decide +kernel`, no `native_decide`).

Together with cyclic folding (`MinModulusGapFold`), every valid set is either half-turn free (A-type)
or folds onto a valid set of half the modulus (B-type).
-/

open Finset

namespace MinModulusGap.AH

open MinModulusGap.AHCore

/-- No two elements of `A` differ by an element of order dividing `2`. -/
def HalfTurnFree {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0

theorem typeA_three (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : #A = 3)
    (hval : IsValidMod A) (hH : HalfTurnFree A) : 7 ≤ N := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨g, hinj, hg, hmem⟩ := isValidMod_to_validTuple_mem hA hval
  have := no_two_torsion_diff_three_ge_seven g hg
    (fun i j hij => hH (g i) (hmem i) (g j) (hmem j) (fun h => hij (hinj h)))
  simpa [ZMod.card] using this

theorem typeA_four (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : #A = 4)
    (hval : IsValidMod A) (hH : HalfTurnFree A) : 14 ≤ N := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨g, hinj, hg, hmem⟩ := isValidMod_to_validTuple_mem hA hval
  have := no_two_torsion_diff_linear_gap 4 (by norm_num) g hg
    (fun i j hij => hH (g i) (hmem i) (g j) (hmem j) (fun h => hij (hinj h)))
  rw [ZMod.card] at this
  norm_num at this
  omega

theorem typeA_five (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : #A = 5)
    (hval : IsValidMod A) (hH : HalfTurnFree A) : 31 ≤ N := by
  have h28 := cyclic_min_modulus_five N hN A hA hval
  refine le_of_not_gt fun hlt => ?_
  interval_cases N
  · exact AHCert.T5N028.not_valid hA hH hval
  · exact AHCert.T5N029.not_valid hA hH hval
  · exact AHCert.T5N030.not_valid hA hH hval

theorem typeA_six (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : #A = 6)
    (hval : IsValidMod A) (hH : HalfTurnFree A) : 62 ≤ N := by
  have h60 := cyclic_min_modulus_six N hN A hA hval
  refine le_of_not_gt fun hlt => ?_
  interval_cases N
  · exact AHCert.T6N060.not_valid hA hH hval
  · exact AHCert.T6N061.not_valid hA hH hval

theorem typeA_seven (N : ℕ) (hN : 0 < N) (A : Finset (ZMod N)) (hA : #A = 7)
    (hval : IsValidMod A) (hH : HalfTurnFree A) : 127 ≤ N := by
  have h124 := cyclic_min_modulus_seven N hN A hA hval
  refine le_of_not_gt fun hlt => ?_
  interval_cases N
  · exact AHCert.H7N124.not_valid hA hH hval
  · exact AHCert.H7N125.not_valid hA hH hval
  · exact AHCert.H7N126.not_valid hA hH hval

end MinModulusGap.AH
