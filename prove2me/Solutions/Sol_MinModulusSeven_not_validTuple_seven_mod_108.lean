import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_108_part6

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert108

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 108 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 108 35 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨4, 9, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part0.2.1)⟩
    by_cases hd1 : d ≤ 13
    · exact ⟨10, 13, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 18
    · exact ⟨14, 18, by omega, hd2, (MinModulusSeven.search_seven_mod_108_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 25
    · exact ⟨19, 25, by omega, hd3, (MinModulusSeven.search_seven_mod_108_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 33
    · exact ⟨26, 33, by omega, hd4, (MinModulusSeven.search_seven_mod_108_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 47
    · exact ⟨34, 47, by omega, hd5, (MinModulusSeven.search_seven_mod_108_part0.2.2.2.2.2.2)⟩
    by_cases hd6 : d ≤ 85
    · exact ⟨48, 85, by omega, hd6, (MinModulusSeven.search_seven_mod_108_part1.1)⟩
    by_cases hd7 : d ≤ 107
    · exact ⟨86, 107, by omega, hd7, (MinModulusSeven.search_seven_mod_108_part1.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨5, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part1.2.2.1)⟩
    by_cases hd1 : d ≤ 18
    · exact ⟨12, 18, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part1.2.2.2.1)⟩
    by_cases hd2 : d ≤ 30
    · exact ⟨19, 30, by omega, hd2, (MinModulusSeven.search_seven_mod_108_part1.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 54
    · exact ⟨31, 54, by omega, hd3, (MinModulusSeven.search_seven_mod_108_part1.2.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 107
    · exact ⟨55, 107, by omega, hd4, (MinModulusSeven.search_seven_mod_108_part1.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨6, 15, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part2.1)⟩
    by_cases hd1 : d ≤ 26
    · exact ⟨16, 26, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part2.2.1)⟩
    by_cases hd2 : d ≤ 44
    · exact ⟨27, 44, by omega, hd2, (MinModulusSeven.search_seven_mod_108_part2.2.2.1)⟩
    by_cases hd3 : d ≤ 107
    · exact ⟨45, 107, by omega, hd3, (MinModulusSeven.search_seven_mod_108_part2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨7, 18, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 33
    · exact ⟨19, 33, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part2.2.2.2.2.2)⟩
    by_cases hd2 : d ≤ 69
    · exact ⟨34, 69, by omega, hd2, (MinModulusSeven.search_seven_mod_108_part3.1)⟩
    by_cases hd3 : d ≤ 107
    · exact ⟨70, 107, by omega, hd3, (MinModulusSeven.search_seven_mod_108_part3.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨8, 26, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part3.2.2.1)⟩
    by_cases hd1 : d ≤ 107
    · exact ⟨27, 107, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part3.2.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 37
    · exact ⟨9, 37, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part3.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 107
    · exact ⟨38, 107, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part3.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 24
    · exact ⟨10, 24, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part3.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 71
    · exact ⟨25, 71, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part4.1)⟩
    by_cases hd2 : d ≤ 107
    · exact ⟨72, 107, by omega, hd2, (MinModulusSeven.search_seven_mod_108_part4.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · obtain rfl : c = 10 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨11, 45, by omega, hd0, (MinModulusSeven.search_seven_mod_108_part4.2.2.1)⟩
    by_cases hd1 : d ≤ 107
    · exact ⟨46, 107, by omega, hd1, (MinModulusSeven.search_seven_mod_108_part4.2.2.2.1)⟩
    exfalso; omega
  by_cases h9 : c ≤ 11
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part4.2.2.2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 12
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part4.2.2.2.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 14
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part4.2.2.2.2.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 15
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part4.2.2.2.2.2.2.2) c (by omega) h12⟩
  by_cases h13 : c ≤ 20
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part5.1) c (by omega) h13⟩
  by_cases h14 : c ≤ 29
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part5.2.1) c (by omega) h14⟩
  by_cases h15 : c ≤ 106
  · exact ⟨c + 1, 108 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_108_part5.2.2.1) c (by omega) h15⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 108 → r ∣ 108 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 108 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 108 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 11
    · exact ⟨3, 11, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part5.2.2.2.1)⟩
    by_cases hx1 : x ≤ 19
    · exact ⟨12, 19, by omega, hx1, (MinModulusSeven.search_seven_mod_108_part5.2.2.2.2.1)⟩
    by_cases hx2 : x ≤ 31
    · exact ⟨20, 31, by omega, hx2, (MinModulusSeven.search_seven_mod_108_part5.2.2.2.2.2)⟩
    by_cases hx3 : x ≤ 55
    · exact ⟨32, 55, by omega, hx3, (MinModulusSeven.search_seven_mod_108_part6.1)⟩
    by_cases hx4 : x ≤ 107
    · exact ⟨56, 107, by omega, hx4, (MinModulusSeven.search_seven_mod_108_part6.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨4, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨5, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨7, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨10, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨13, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨19, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨28, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 107
    · exact ⟨37, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 107
    · exact ⟨55, 107, by omega, hx0, (MinModulusSeven.search_seven_mod_108_part6.2.2.2.2.2.2.2.2.2.2)⟩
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
  · exfalso; omega

end MinModulusSeven.Cert108

theorem solution (g : Fin 7 → ZMod 108) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 35
    MinModulusSeven.Cert108.hU MinModulusSeven.Cert108.hR g
