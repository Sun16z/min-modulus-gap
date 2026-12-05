import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_94_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_94_part1

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert94

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 94 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 94 45 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 94 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_94_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 17
    · exact ⟨4, 17, by omega, hd0, (MinModulusSeven.search_seven_mod_94_part0.2.1)⟩
    by_cases hd1 : d ≤ 37
    · exact ⟨18, 37, by omega, hd1, (MinModulusSeven.search_seven_mod_94_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 93
    · exact ⟨38, 93, by omega, hd2, (MinModulusSeven.search_seven_mod_94_part0.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 28
    · exact ⟨5, 28, by omega, hd0, (MinModulusSeven.search_seven_mod_94_part0.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 93
    · exact ⟨29, 93, by omega, hd1, (MinModulusSeven.search_seven_mod_94_part0.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 58
    · exact ⟨6, 58, by omega, hd0, (MinModulusSeven.search_seven_mod_94_part0.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 93
    · exact ⟨59, 93, by omega, hd1, (MinModulusSeven.search_seven_mod_94_part0.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 94 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_94_part0.2.2.2.2.2.2.2.2) c (by omega) h4⟩
  by_cases h5 : c ≤ 8
  · exact ⟨c + 1, 94 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_94_part1.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 22
  · exact ⟨c + 1, 94 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_94_part1.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 92
  · exact ⟨c + 1, 94 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_94_part1.2.2.1) c (by omega) h7⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 94 → r ∣ 94 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 94 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 94 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 29
    · exact ⟨3, 29, by omega, hx0, (MinModulusSeven.search_seven_mod_94_part1.2.2.2.1)⟩
    by_cases hx1 : x ≤ 93
    · exact ⟨30, 93, by omega, hx1, (MinModulusSeven.search_seven_mod_94_part1.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 93
    · exact ⟨48, 93, by omega, hx0, (MinModulusSeven.search_seven_mod_94_part1.2.2.2.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert94

theorem solution (g : Fin 7 → ZMod 94) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 45
    MinModulusSeven.Cert94.hU MinModulusSeven.Cert94.hR g
