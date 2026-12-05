import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_98_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_98_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_98_part2

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert98

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 98 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 98 41 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_98_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨4, 15, by omega, hd0, (MinModulusSeven.search_seven_mod_98_part0.2.1)⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨16, 29, by omega, hd1, (MinModulusSeven.search_seven_mod_98_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 69
    · exact ⟨30, 69, by omega, hd2, (MinModulusSeven.search_seven_mod_98_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 97
    · exact ⟨70, 97, by omega, hd3, (MinModulusSeven.search_seven_mod_98_part0.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨5, 22, by omega, hd0, (MinModulusSeven.search_seven_mod_98_part0.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 76
    · exact ⟨23, 76, by omega, hd1, (MinModulusSeven.search_seven_mod_98_part0.2.2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 97
    · exact ⟨77, 97, by omega, hd2, (MinModulusSeven.search_seven_mod_98_part0.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 34
    · exact ⟨6, 34, by omega, hd0, (MinModulusSeven.search_seven_mod_98_part1.1)⟩
    by_cases hd1 : d ≤ 97
    · exact ⟨35, 97, by omega, hd1, (MinModulusSeven.search_seven_mod_98_part1.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_98_part1.2.2.1) c (by omega) h4⟩
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 66
    · exact ⟨8, 66, by omega, hd0, (MinModulusSeven.search_seven_mod_98_part1.2.2.2.1)⟩
    by_cases hd1 : d ≤ 97
    · exact ⟨67, 97, by omega, hd1, (MinModulusSeven.search_seven_mod_98_part1.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_98_part1.2.2.2.2.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 12
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_98_part1.2.2.2.2.2.2.1) c (by omega) h7⟩
  by_cases h8 : c ≤ 24
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_98_part1.2.2.2.2.2.2.2) c (by omega) h8⟩
  by_cases h9 : c ≤ 96
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_98_part2.1) c (by omega) h9⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 98 → r ∣ 98 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 98 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 98 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 21
    · exact ⟨3, 21, by omega, hx0, (MinModulusSeven.search_seven_mod_98_part2.2.1)⟩
    by_cases hx1 : x ≤ 97
    · exact ⟨22, 97, by omega, hx1, (MinModulusSeven.search_seven_mod_98_part2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 97
    · exact ⟨8, 97, by omega, hx0, (MinModulusSeven.search_seven_mod_98_part2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 97
    · exact ⟨15, 97, by omega, hx0, (MinModulusSeven.search_seven_mod_98_part2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 97
    · exact ⟨50, 97, by omega, hx0, (MinModulusSeven.search_seven_mod_98_part2.2.2.2.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert98

theorem solution (g : Fin 7 → ZMod 98) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 41
    MinModulusSeven.Cert98.hU MinModulusSeven.Cert98.hR g
