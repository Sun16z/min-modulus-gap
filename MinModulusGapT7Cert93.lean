import MinModulusGapT7Core
import MinModulusGapT7Wits
import MinModulusGapT7Cert93_0
import MinModulusGapT7Cert93_1
import MinModulusGapT7Cert93_2
import MinModulusGapT7Cert93_3

namespace MinModulusGap.T7Cert93

open MinModulusGap.T7Defs
open MinModulusGap.T7Core
open MinModulusGap.T7Wits

theorem not_valid_ZMod93 (g : Fin 7 → ZMod 93) (hg : ValidTuple g)
    (hord : ∀ r s : Fin 7, r ≠ s → 2 • (g r - g s) ≠ 0 ∧ 3 • (g r - g s) ≠ 0 ∧ 4 • (g r - g s) ≠ 0 ∧ 5 • (g r - g s) ≠ 0) : False := by
  refine not_validTuple_zmod7_of_cover 93 3 31 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg hord wtree wtree_valid ?_
  intro b2 hb2_lo hb2_hi
  by_cases h0 : b2 ≤ 4
  · exact T7Cert93_0.cover _ (by omega) h0
  by_cases h1 : b2 ≤ 8
  · exact T7Cert93_1.cover _ (by omega) h1
  by_cases h2 : b2 ≤ 15
  · exact T7Cert93_2.cover _ (by omega) h2
  exact T7Cert93_3.cover _ (by omega) (by omega)

end MinModulusGap.T7Cert93
