import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part6
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part7
import Theorems.Thm_MinModulusSeven_search_seven_mod_114_part8

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert114

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 114 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 114 35 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨4, 8, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part0.2.1)⟩
    by_cases hd1 : d ≤ 11
    · exact ⟨9, 11, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 14
    · exact ⟨12, 14, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 18
    · exact ⟨15, 18, by omega, hd3, (MinModulusSeven.search_seven_mod_114_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 23
    · exact ⟨19, 23, by omega, hd4, (MinModulusSeven.search_seven_mod_114_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 29
    · exact ⟨24, 29, by omega, hd5, (MinModulusSeven.search_seven_mod_114_part0.2.2.2.2.2.2)⟩
    by_cases hd6 : d ≤ 36
    · exact ⟨30, 36, by omega, hd6, (MinModulusSeven.search_seven_mod_114_part1.1)⟩
    by_cases hd7 : d ≤ 46
    · exact ⟨37, 46, by omega, hd7, (MinModulusSeven.search_seven_mod_114_part1.2.1)⟩
    by_cases hd8 : d ≤ 63
    · exact ⟨47, 63, by omega, hd8, (MinModulusSeven.search_seven_mod_114_part1.2.2.1)⟩
    by_cases hd9 : d ≤ 113
    · exact ⟨64, 113, by omega, hd9, (MinModulusSeven.search_seven_mod_114_part1.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨5, 9, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part1.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 14
    · exact ⟨10, 14, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part1.2.2.2.2.2)⟩
    by_cases hd2 : d ≤ 20
    · exact ⟨15, 20, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part2.1)⟩
    by_cases hd3 : d ≤ 29
    · exact ⟨21, 29, by omega, hd3, (MinModulusSeven.search_seven_mod_114_part2.2.1)⟩
    by_cases hd4 : d ≤ 41
    · exact ⟨30, 41, by omega, hd4, (MinModulusSeven.search_seven_mod_114_part2.2.2.1)⟩
    by_cases hd5 : d ≤ 68
    · exact ⟨42, 68, by omega, hd5, (MinModulusSeven.search_seven_mod_114_part2.2.2.2.1)⟩
    by_cases hd6 : d ≤ 113
    · exact ⟨69, 113, by omega, hd6, (MinModulusSeven.search_seven_mod_114_part2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨6, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 20
    · exact ⟨12, 20, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part2.2.2.2.2.2.2)⟩
    by_cases hd2 : d ≤ 29
    · exact ⟨21, 29, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part3.1)⟩
    by_cases hd3 : d ≤ 43
    · exact ⟨30, 43, by omega, hd3, (MinModulusSeven.search_seven_mod_114_part3.2.1)⟩
    by_cases hd4 : d ≤ 89
    · exact ⟨44, 89, by omega, hd4, (MinModulusSeven.search_seven_mod_114_part3.2.2.1)⟩
    by_cases hd5 : d ≤ 113
    · exact ⟨90, 113, by omega, hd5, (MinModulusSeven.search_seven_mod_114_part3.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 17
    · exact ⟨7, 17, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part3.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 27
    · exact ⟨18, 27, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part3.2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 39
    · exact ⟨28, 39, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part3.2.2.2.2.2.2)⟩
    by_cases hd3 : d ≤ 68
    · exact ⟨40, 68, by omega, hd3, (MinModulusSeven.search_seven_mod_114_part4.1)⟩
    by_cases hd4 : d ≤ 113
    · exact ⟨69, 113, by omega, hd4, (MinModulusSeven.search_seven_mod_114_part4.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨8, 18, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part4.2.2.1)⟩
    by_cases hd1 : d ≤ 37
    · exact ⟨19, 37, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part4.2.2.2.1)⟩
    by_cases hd2 : d ≤ 113
    · exact ⟨38, 113, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part4.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨9, 27, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part4.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨28, 95, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part5.1)⟩
    by_cases hd2 : d ≤ 113
    · exact ⟨96, 113, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part5.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨10, 26, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part5.2.2.1)⟩
    by_cases hd1 : d ≤ 60
    · exact ⟨27, 60, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part5.2.2.2.1)⟩
    by_cases hd2 : d ≤ 113
    · exact ⟨61, 113, by omega, hd2, (MinModulusSeven.search_seven_mod_114_part5.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · obtain rfl : c = 10 := by omega
    by_cases hd0 : d ≤ 33
    · exact ⟨11, 33, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part5.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 113
    · exact ⟨34, 113, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part5.2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h9 : c ≤ 11
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part5.2.2.2.2.2.2.2) c (by omega) h9⟩
  by_cases h10 : c ≤ 12
  · obtain rfl : c = 12 := by omega
    by_cases hd0 : d ≤ 61
    · exact ⟨13, 61, by omega, hd0, (MinModulusSeven.search_seven_mod_114_part6.1)⟩
    by_cases hd1 : d ≤ 113
    · exact ⟨62, 113, by omega, hd1, (MinModulusSeven.search_seven_mod_114_part6.2.1)⟩
    exfalso; omega
  by_cases h11 : c ≤ 13
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part6.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 14
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part6.2.2.2.1) c (by omega) h12⟩
  by_cases h13 : c ≤ 15
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part6.2.2.2.2.1) c (by omega) h13⟩
  by_cases h14 : c ≤ 16
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part6.2.2.2.2.2.1) c (by omega) h14⟩
  by_cases h15 : c ≤ 18
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part6.2.2.2.2.2.2.1) c (by omega) h15⟩
  by_cases h16 : c ≤ 20
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part6.2.2.2.2.2.2.2) c (by omega) h16⟩
  by_cases h17 : c ≤ 26
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part7.1) c (by omega) h17⟩
  by_cases h18 : c ≤ 112
  · exact ⟨c + 1, 114 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_114_part7.2.1) c (by omega) h18⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 114 → r ∣ 114 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 114 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 114 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, (MinModulusSeven.search_seven_mod_114_part7.2.2.1)⟩
    by_cases hx1 : x ≤ 15
    · exact ⟨10, 15, by omega, hx1, (MinModulusSeven.search_seven_mod_114_part7.2.2.2.1)⟩
    by_cases hx2 : x ≤ 21
    · exact ⟨16, 21, by omega, hx2, (MinModulusSeven.search_seven_mod_114_part7.2.2.2.2.1)⟩
    by_cases hx3 : x ≤ 31
    · exact ⟨22, 31, by omega, hx3, (MinModulusSeven.search_seven_mod_114_part7.2.2.2.2.2)⟩
    by_cases hx4 : x ≤ 49
    · exact ⟨32, 49, by omega, hx4, (MinModulusSeven.search_seven_mod_114_part8.1)⟩
    by_cases hx5 : x ≤ 113
    · exact ⟨50, 113, by omega, hx5, (MinModulusSeven.search_seven_mod_114_part8.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 113
    · exact ⟨4, 113, by omega, hx0, (MinModulusSeven.search_seven_mod_114_part8.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 113
    · exact ⟨7, 113, by omega, hx0, (MinModulusSeven.search_seven_mod_114_part8.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 113
    · exact ⟨20, 113, by omega, hx0, (MinModulusSeven.search_seven_mod_114_part8.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 113
    · exact ⟨39, 113, by omega, hx0, (MinModulusSeven.search_seven_mod_114_part8.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 113
    · exact ⟨58, 113, by omega, hx0, (MinModulusSeven.search_seven_mod_114_part8.2.2.2.2.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert114

theorem solution (g : Fin 7 → ZMod 114) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 35
    MinModulusSeven.Cert114.hU MinModulusSeven.Cert114.hR g
