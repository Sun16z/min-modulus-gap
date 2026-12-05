import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_106_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_106_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_106_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_106_part3

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert106

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 106 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 106 51 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_106_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨4, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_106_part0.2.1)⟩
    by_cases hd1 : d ≤ 17
    · exact ⟨12, 17, by omega, hd1, (MinModulusSeven.search_seven_mod_106_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 26
    · exact ⟨18, 26, by omega, hd2, (MinModulusSeven.search_seven_mod_106_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 37
    · exact ⟨27, 37, by omega, hd3, (MinModulusSeven.search_seven_mod_106_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 66
    · exact ⟨38, 66, by omega, hd4, (MinModulusSeven.search_seven_mod_106_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 105
    · exact ⟨67, 105, by omega, hd5, (MinModulusSeven.search_seven_mod_106_part0.2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 16
    · exact ⟨5, 16, by omega, hd0, (MinModulusSeven.search_seven_mod_106_part0.2.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 31
    · exact ⟨17, 31, by omega, hd1, (MinModulusSeven.search_seven_mod_106_part1.1)⟩
    by_cases hd2 : d ≤ 76
    · exact ⟨32, 76, by omega, hd2, (MinModulusSeven.search_seven_mod_106_part1.2.1)⟩
    by_cases hd3 : d ≤ 105
    · exact ⟨77, 105, by omega, hd3, (MinModulusSeven.search_seven_mod_106_part1.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨6, 22, by omega, hd0, (MinModulusSeven.search_seven_mod_106_part1.2.2.2.1)⟩
    by_cases hd1 : d ≤ 63
    · exact ⟨23, 63, by omega, hd1, (MinModulusSeven.search_seven_mod_106_part1.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 105
    · exact ⟨64, 105, by omega, hd2, (MinModulusSeven.search_seven_mod_106_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 41
    · exact ⟨7, 41, by omega, hd0, (MinModulusSeven.search_seven_mod_106_part1.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 105
    · exact ⟨42, 105, by omega, hd1, (MinModulusSeven.search_seven_mod_106_part1.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 65
    · exact ⟨8, 65, by omega, hd0, (MinModulusSeven.search_seven_mod_106_part2.1)⟩
    by_cases hd1 : d ≤ 105
    · exact ⟨66, 105, by omega, hd1, (MinModulusSeven.search_seven_mod_106_part2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_106_part2.2.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 10
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_106_part2.2.2.2.1) c (by omega) h7⟩
  by_cases h8 : c ≤ 22
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_106_part2.2.2.2.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 104
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_106_part2.2.2.2.2.2.1) c (by omega) h9⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 106 → r ∣ 106 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 106 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 106 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 13
    · exact ⟨3, 13, by omega, hx0, (MinModulusSeven.search_seven_mod_106_part2.2.2.2.2.2.2.1)⟩
    by_cases hx1 : x ≤ 27
    · exact ⟨14, 27, by omega, hx1, (MinModulusSeven.search_seven_mod_106_part2.2.2.2.2.2.2.2)⟩
    by_cases hx2 : x ≤ 71
    · exact ⟨28, 71, by omega, hx2, (MinModulusSeven.search_seven_mod_106_part3.1)⟩
    by_cases hx3 : x ≤ 105
    · exact ⟨72, 105, by omega, hx3, (MinModulusSeven.search_seven_mod_106_part3.2.1)⟩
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
  · exfalso; omega
  · by_cases hx0 : x ≤ 105
    · exact ⟨54, 105, by omega, hx0, (MinModulusSeven.search_seven_mod_106_part3.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert106

theorem solution (g : Fin 7 → ZMod 106) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 51
    MinModulusSeven.Cert106.hU MinModulusSeven.Cert106.hR g
