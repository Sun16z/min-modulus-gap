import MinModulusGapC7Core
import MinModulusGapT7
import MinModulusGapUpper
import MinModulusGapC7Cert.N096
import MinModulusGapC7Cert.N097
import MinModulusGapC7Cert.N098
import MinModulusGapC7Cert.N099
import MinModulusGapC7Cert.N100
import MinModulusGapC7Cert.N101
import MinModulusGapC7Cert.N102
import MinModulusGapC7Cert.N103
import MinModulusGapC7Cert.N104
import MinModulusGapC7Cert.N105
import MinModulusGapC7Cert.N106
import MinModulusGapC7Cert.N107
import MinModulusGapC7Cert.N108
import MinModulusGapC7Cert.N109
import MinModulusGapC7Cert.N110
import MinModulusGapC7Cert.N111
import MinModulusGapC7Cert.N112
import MinModulusGapC7Cert.N113
import MinModulusGapC7Cert.N114
import MinModulusGapC7Cert.N115
import MinModulusGapC7Cert.N116
import MinModulusGapC7Cert.N117
import MinModulusGapC7Cert.N118
import MinModulusGapC7Cert.N119
import MinModulusGapC7Cert.N120
import MinModulusGapC7Cert.N121
import MinModulusGapC7Cert.N122
import MinModulusGapC7Cert.N123

/-!
# Conjecture 1 at `n = 7`: the least valid cyclic modulus is `124`

`exact_non_elem2_min_order_seven` gives `96 ≤ N` (every `ZMod N` with `N ≥ 3` has an element
`x` with `2 • x ≠ 0`). The 28 moduli `N = 96, …, 123` are ruled out by
`MinModulusGapC7Core.not_isValidMod_of_checks`, whose hypotheses are discharged in
`MinModulusGapC7Cert/N0NN.lean` by kernel-evaluated search chunks (`decide +kernel`, no
`native_decide`). The bound is attained by `fonollosa_upper_bound_sub_four 7` (`2^7 - 4 = 124`).
-/

open Finset

namespace MinModulusGap

/-- **Conjecture 1 at `n = 7`**: a valid 7-subset of `ZMod N` (`N > 0`) forces `N ≥ 124`. -/
theorem cyclic_min_modulus_seven (N : ℕ) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = 7) (hval : IsValidMod A) : 124 ≤ N := by
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  have h7 : 7 ≤ N := by
    have := Finset.card_le_univ A
    rw [ZMod.card] at this; omega
  have h96 : 96 ≤ N := by
    obtain ⟨g, -, hg⟩ := isValidMod_to_validTuple hcard hval
    apply exact_non_elem2_min_order_seven.2
    refine ⟨ZMod N, inferInstance, inferInstance, ⟨1, ?_⟩, ⟨g, hg⟩, ZMod.card N⟩
    intro h
    have h2 : ((2 : ℕ) : ZMod N) = 0 := by simpa [nsmul_eq_mul] using h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  refine le_of_not_gt fun hlt => ?_
  interval_cases N
  · exact MinModulusGap.C7Cert.N096.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N097.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N098.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N099.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N100.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N101.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N102.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N103.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N104.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N105.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N106.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N107.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N108.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N109.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N110.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N111.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N112.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N113.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N114.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N115.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N116.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N117.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N118.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N119.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N120.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N121.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N122.not_valid hcard hval
  · exact MinModulusGap.C7Cert.N123.not_valid hcard hval

/-- **Exact minimum modulus at `n = 7`**: `N_min(7) = 124`. -/
theorem exact_min_modulus_seven : IsLeast (ValidModuli 7) 124 := by
  refine ⟨⟨by decide, by simpa using fonollosa_upper_bound_sub_four 7 (by decide)⟩, ?_⟩
  rintro N ⟨hN, A, hcard, hval⟩
  exact cyclic_min_modulus_seven N hN A hcard hval

end MinModulusGap
