import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_100_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_100_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_100_part2

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert100

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 100 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 100 39 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 13
    · exact ⟨4, 13, by omega, hd0, (MinModulusSeven.search_seven_mod_100_part0.2.1)⟩
    by_cases hd1 : d ≤ 23
    · exact ⟨14, 23, by omega, hd1, (MinModulusSeven.search_seven_mod_100_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 38
    · exact ⟨24, 38, by omega, hd2, (MinModulusSeven.search_seven_mod_100_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 99
    · exact ⟨39, 99, by omega, hd3, (MinModulusSeven.search_seven_mod_100_part0.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, (MinModulusSeven.search_seven_mod_100_part0.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 43
    · exact ⟨19, 43, by omega, hd1, (MinModulusSeven.search_seven_mod_100_part0.2.2.2.2.2.2)⟩
    by_cases hd2 : d ≤ 99
    · exact ⟨44, 99, by omega, hd2, (MinModulusSeven.search_seven_mod_100_part1.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨6, 22, by omega, hd0, (MinModulusSeven.search_seven_mod_100_part1.2.1)⟩
    by_cases hd1 : d ≤ 64
    · exact ⟨23, 64, by omega, hd1, (MinModulusSeven.search_seven_mod_100_part1.2.2.1)⟩
    by_cases hd2 : d ≤ 99
    · exact ⟨65, 99, by omega, hd2, (MinModulusSeven.search_seven_mod_100_part1.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 36
    · exact ⟨7, 36, by omega, hd0, (MinModulusSeven.search_seven_mod_100_part1.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 99
    · exact ⟨37, 99, by omega, hd1, (MinModulusSeven.search_seven_mod_100_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part1.2.2.2.2.2.2.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part1.2.2.2.2.2.2.2) c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part2.1) c (by omega) h7⟩
  by_cases h8 : c ≤ 13
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part2.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 18
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part2.2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 98
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_100_part2.2.2.2.1) c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 100 → r ∣ 100 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 100 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 100 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 15
    · exact ⟨3, 15, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.1)⟩
    by_cases hx1 : x ≤ 33
    · exact ⟨16, 33, by omega, hx1, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.1)⟩
    by_cases hx2 : x ≤ 99
    · exact ⟨34, 99, by omega, hx2, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨5, 99, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨6, 99, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨11, 99, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 99
    · exact ⟨21, 99, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨26, 99, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 99
    · exact ⟨51, 99, by omega, hx0, (MinModulusSeven.search_seven_mod_100_part2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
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
  · exfalso; omega

end MinModulusSeven.Cert100

theorem solution (g : Fin 7 → ZMod 100) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 39
    MinModulusSeven.Cert100.hU MinModulusSeven.Cert100.hR g
