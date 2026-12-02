import MinModulusGapT7Core
import MinModulusGapT7Wits
import MinModulusGapT7CertG92_0_0
import MinModulusGapT7CertG92_0_1
import MinModulusGapT7CertG92_1_0
import MinModulusGapT7CertG92_1_1
import MinModulusGapT7CertG92_1_2

namespace MinModulusGap.T7CertG92

open MinModulusGap.T7Defs
open MinModulusGap.T7Core
open MinModulusGap.T7Wits

theorem not_valid_G92 (g : Fin 7 → G92) (hg : ValidTuple g)
    (hno2 : ∀ r s : Fin 7, r ≠ s → 2 • (g r - g s) ≠ 0) : False := by
  refine not_validTuple_G92_of_cover g hg hno2 wtree wtree_valid ?_ ?_
  · intro c2 hc2_lo hc2_hi
    by_cases h0 : c2 ≤ 4
    · exact T7CertG92_0_0.cover _ (by omega) h0
    · exact T7CertG92_0_1.cover _ (by omega) (by omega)
  · intro c2 hc2_lo hc2_hi
    by_cases h0 : c2 ≤ 3
    · exact T7CertG92_1_0.cover _ (by omega) h0
    · by_cases h1 : c2 ≤ 5
      · exact T7CertG92_1_1.cover _ (by omega) h1
      · exact T7CertG92_1_2.cover _ (by omega) (by omega)

end MinModulusGap.T7CertG92
