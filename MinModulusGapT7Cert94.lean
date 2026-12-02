import MinModulusGapT7Core
import MinModulusGapT7Wits
import MinModulusGapT7Cert94_0
import MinModulusGapT7Cert94_1
import MinModulusGapT7Cert94_2
import MinModulusGapT7Cert94_3
import MinModulusGapT7Cert94_4

namespace MinModulusGap.T7Cert94

open MinModulusGap.T7Defs
open MinModulusGap.T7Core
open MinModulusGap.T7Wits

theorem not_valid_ZMod94 (g : Fin 7 → ZMod 94) (hg : ValidTuple g)
    (hord : ∀ r s : Fin 7, r ≠ s → 2 • (g r - g s) ≠ 0 ∧ 3 • (g r - g s) ≠ 0 ∧ 4 • (g r - g s) ≠ 0 ∧ 5 • (g r - g s) ≠ 0) : False := by
  refine not_validTuple_zmod7_of_cover 94 2 47 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) g hg hord wtree wtree_valid ?_
  intro b2 hb2_lo hb2_hi
  by_cases h0 : b2 ≤ 4
  · exact T7Cert94_0.cover _ (by omega) h0
  by_cases h1 : b2 ≤ 7
  · exact T7Cert94_1.cover _ (by omega) h1
  by_cases h2 : b2 ≤ 11
  · exact T7Cert94_2.cover _ (by omega) h2
  by_cases h3 : b2 ≤ 17
  · exact T7Cert94_3.cover _ (by omega) h3
  exact T7Cert94_4.cover _ (by omega) (by omega)

end MinModulusGap.T7Cert94
