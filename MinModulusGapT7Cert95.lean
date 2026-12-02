import MinModulusGapT7Core
import MinModulusGapT7Wits
import MinModulusGapT7Cert95_0
import MinModulusGapT7Cert95_1
import MinModulusGapT7Cert95_2

namespace MinModulusGap.T7Cert95

open MinModulusGap.T7Defs
open MinModulusGap.T7Core
open MinModulusGap.T7Wits

theorem not_valid_ZMod95 (g : Fin 7 → ZMod 95) (hg : ValidTuple g)
    (hord : ∀ r s : Fin 7, r ≠ s → 2 • (g r - g s) ≠ 0 ∧ 3 • (g r - g s) ≠ 0 ∧ 4 • (g r - g s) ≠ 0 ∧ 5 • (g r - g s) ≠ 0) : False := by
  refine not_validTuple_zmod7_of_cover 95 5 19 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg hord wtree wtree_valid ?_
  intro b2 hb2_lo hb2_hi
  by_cases h0 : b2 ≤ 5
  · exact T7Cert95_0.cover _ (by omega) h0
  by_cases h1 : b2 ≤ 12
  · exact T7Cert95_1.cover _ (by omega) h1
  exact T7Cert95_2.cover _ (by omega) (by omega)

end MinModulusGap.T7Cert95
