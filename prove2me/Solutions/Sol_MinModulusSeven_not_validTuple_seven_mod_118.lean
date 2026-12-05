import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_118_part6

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert118

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 118 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 118 57 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 118 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_118_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨4, 8, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part0.2.1)⟩
    by_cases hd1 : d ≤ 10
    · exact ⟨9, 10, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 13
    · exact ⟨11, 13, by omega, hd2, (MinModulusSeven.search_seven_mod_118_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 16
    · exact ⟨14, 16, by omega, hd3, (MinModulusSeven.search_seven_mod_118_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 20
    · exact ⟨17, 20, by omega, hd4, (MinModulusSeven.search_seven_mod_118_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 25
    · exact ⟨21, 25, by omega, hd5, (MinModulusSeven.search_seven_mod_118_part0.2.2.2.2.2.2)⟩
    by_cases hd6 : d ≤ 30
    · exact ⟨26, 30, by omega, hd6, (MinModulusSeven.search_seven_mod_118_part1.1)⟩
    by_cases hd7 : d ≤ 36
    · exact ⟨31, 36, by omega, hd7, (MinModulusSeven.search_seven_mod_118_part1.2.1)⟩
    by_cases hd8 : d ≤ 43
    · exact ⟨37, 43, by omega, hd8, (MinModulusSeven.search_seven_mod_118_part1.2.2.1)⟩
    by_cases hd9 : d ≤ 58
    · exact ⟨44, 58, by omega, hd9, (MinModulusSeven.search_seven_mod_118_part1.2.2.2.1)⟩
    by_cases hd10 : d ≤ 81
    · exact ⟨59, 81, by omega, hd10, (MinModulusSeven.search_seven_mod_118_part1.2.2.2.2.1)⟩
    by_cases hd11 : d ≤ 117
    · exact ⟨82, 117, by omega, hd11, (MinModulusSeven.search_seven_mod_118_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨5, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part1.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 15
    · exact ⟨12, 15, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part2.1)⟩
    by_cases hd2 : d ≤ 21
    · exact ⟨16, 21, by omega, hd2, (MinModulusSeven.search_seven_mod_118_part2.2.1)⟩
    by_cases hd3 : d ≤ 29
    · exact ⟨22, 29, by omega, hd3, (MinModulusSeven.search_seven_mod_118_part2.2.2.1)⟩
    by_cases hd4 : d ≤ 42
    · exact ⟨30, 42, by omega, hd4, (MinModulusSeven.search_seven_mod_118_part2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 66
    · exact ⟨43, 66, by omega, hd5, (MinModulusSeven.search_seven_mod_118_part2.2.2.2.2.1)⟩
    by_cases hd6 : d ≤ 117
    · exact ⟨67, 117, by omega, hd6, (MinModulusSeven.search_seven_mod_118_part2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨6, 12, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part2.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 23
    · exact ⟨13, 23, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part3.1)⟩
    by_cases hd2 : d ≤ 36
    · exact ⟨24, 36, by omega, hd2, (MinModulusSeven.search_seven_mod_118_part3.2.1)⟩
    by_cases hd3 : d ≤ 72
    · exact ⟨37, 72, by omega, hd3, (MinModulusSeven.search_seven_mod_118_part3.2.2.1)⟩
    by_cases hd4 : d ≤ 117
    · exact ⟨73, 117, by omega, hd4, (MinModulusSeven.search_seven_mod_118_part3.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨7, 21, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part3.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 40
    · exact ⟨22, 40, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part3.2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 117
    · exact ⟨41, 117, by omega, hd2, (MinModulusSeven.search_seven_mod_118_part3.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨8, 26, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part4.1)⟩
    by_cases hd1 : d ≤ 74
    · exact ⟨27, 74, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part4.2.1)⟩
    by_cases hd2 : d ≤ 117
    · exact ⟨75, 117, by omega, hd2, (MinModulusSeven.search_seven_mod_118_part4.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 33
    · exact ⟨9, 33, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part4.2.2.2.1)⟩
    by_cases hd1 : d ≤ 117
    · exact ⟨34, 117, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part4.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 67
    · exact ⟨10, 67, by omega, hd0, (MinModulusSeven.search_seven_mod_118_part4.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 117
    · exact ⟨68, 117, by omega, hd1, (MinModulusSeven.search_seven_mod_118_part4.2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 118 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_118_part4.2.2.2.2.2.2.2) c (by omega) h8⟩
  by_cases h9 : c ≤ 14
  · exact ⟨c + 1, 118 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_118_part5.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 18
  · exact ⟨c + 1, 118 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_118_part5.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 116
  · exact ⟨c + 1, 118 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_118_part5.2.2.1) c (by omega) h11⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 118 → r ∣ 118 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 118 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 118 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, (MinModulusSeven.search_seven_mod_118_part5.2.2.2.1)⟩
    by_cases hx1 : x ≤ 13
    · exact ⟨10, 13, by omega, hx1, (MinModulusSeven.search_seven_mod_118_part5.2.2.2.2.1)⟩
    by_cases hx2 : x ≤ 19
    · exact ⟨14, 19, by omega, hx2, (MinModulusSeven.search_seven_mod_118_part5.2.2.2.2.2.1)⟩
    by_cases hx3 : x ≤ 27
    · exact ⟨20, 27, by omega, hx3, (MinModulusSeven.search_seven_mod_118_part5.2.2.2.2.2.2)⟩
    by_cases hx4 : x ≤ 39
    · exact ⟨28, 39, by omega, hx4, (MinModulusSeven.search_seven_mod_118_part6.1)⟩
    by_cases hx5 : x ≤ 67
    · exact ⟨40, 67, by omega, hx5, (MinModulusSeven.search_seven_mod_118_part6.2.1)⟩
    by_cases hx6 : x ≤ 117
    · exact ⟨68, 117, by omega, hx6, (MinModulusSeven.search_seven_mod_118_part6.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 117
    · exact ⟨60, 117, by omega, hx0, (MinModulusSeven.search_seven_mod_118_part6.2.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert118

theorem solution (g : Fin 7 → ZMod 118) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 57
    MinModulusSeven.Cert118.hU MinModulusSeven.Cert118.hR g
