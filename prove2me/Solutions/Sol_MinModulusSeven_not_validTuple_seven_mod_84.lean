import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_84_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_84_part1

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert84

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 84 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 84 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨4, 26, by omega, hd0, (MinModulusSeven.search_seven_mod_84_part0.2.1)⟩
    by_cases hd1 : d ≤ 83
    · exact ⟨27, 83, by omega, hd1, (MinModulusSeven.search_seven_mod_84_part0.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨5, 45, by omega, hd0, (MinModulusSeven.search_seven_mod_84_part0.2.2.2.1)⟩
    by_cases hd1 : d ≤ 83
    · exact ⟨46, 83, by omega, hd1, (MinModulusSeven.search_seven_mod_84_part0.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part0.2.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part0.2.2.2.2.2.2.1) c (by omega) h4⟩
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part0.2.2.2.2.2.2.2.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 9
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part0.2.2.2.2.2.2.2.2) c (by omega) h6⟩
  by_cases h7 : c ≤ 14
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part1.1) c (by omega) h7⟩
  by_cases h8 : c ≤ 33
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part1.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 82
  · exact ⟨c + 1, 84 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_84_part1.2.2.1) c (by omega) h9⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 84 → r ∣ 84 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 84 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 84 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 31
    · exact ⟨3, 31, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.1)⟩
    by_cases hx1 : x ≤ 83
    · exact ⟨32, 83, by omega, hx1, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨4, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨5, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨7, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨8, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨13, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨15, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨22, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 83
    · exact ⟨29, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 83
    · exact ⟨43, 83, by omega, hx0, (MinModulusSeven.search_seven_mod_84_part1.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert84

theorem solution (g : Fin 7 → ZMod 84) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert84.hU MinModulusSeven.Cert84.hR g
