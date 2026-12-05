import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part6
import Theorems.Thm_MinModulusSeven_search_seven_mod_122_part7

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert122

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 122 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 122 59 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨4, 8, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part0.2.1)⟩
    by_cases hd1 : d ≤ 10
    · exact ⟨9, 10, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 12
    · exact ⟨11, 12, by omega, hd2, (MinModulusSeven.search_seven_mod_122_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 14
    · exact ⟨13, 14, by omega, hd3, (MinModulusSeven.search_seven_mod_122_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 16
    · exact ⟨15, 16, by omega, hd4, (MinModulusSeven.search_seven_mod_122_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 19
    · exact ⟨17, 19, by omega, hd5, (MinModulusSeven.search_seven_mod_122_part0.2.2.2.2.2.2.1)⟩
    by_cases hd6 : d ≤ 22
    · exact ⟨20, 22, by omega, hd6, (MinModulusSeven.search_seven_mod_122_part0.2.2.2.2.2.2.2)⟩
    by_cases hd7 : d ≤ 26
    · exact ⟨23, 26, by omega, hd7, (MinModulusSeven.search_seven_mod_122_part1.1)⟩
    by_cases hd8 : d ≤ 30
    · exact ⟨27, 30, by omega, hd8, (MinModulusSeven.search_seven_mod_122_part1.2.1)⟩
    by_cases hd9 : d ≤ 35
    · exact ⟨31, 35, by omega, hd9, (MinModulusSeven.search_seven_mod_122_part1.2.2.1)⟩
    by_cases hd10 : d ≤ 42
    · exact ⟨36, 42, by omega, hd10, (MinModulusSeven.search_seven_mod_122_part1.2.2.2.1)⟩
    by_cases hd11 : d ≤ 52
    · exact ⟨43, 52, by omega, hd11, (MinModulusSeven.search_seven_mod_122_part1.2.2.2.2.1)⟩
    by_cases hd12 : d ≤ 64
    · exact ⟨53, 64, by omega, hd12, (MinModulusSeven.search_seven_mod_122_part1.2.2.2.2.2)⟩
    by_cases hd13 : d ≤ 91
    · exact ⟨65, 91, by omega, hd13, (MinModulusSeven.search_seven_mod_122_part2.1)⟩
    by_cases hd14 : d ≤ 121
    · exact ⟨92, 121, by omega, hd14, (MinModulusSeven.search_seven_mod_122_part2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨5, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part2.2.2.1)⟩
    by_cases hd1 : d ≤ 15
    · exact ⟨12, 15, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 19
    · exact ⟨16, 19, by omega, hd2, (MinModulusSeven.search_seven_mod_122_part2.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 25
    · exact ⟨20, 25, by omega, hd3, (MinModulusSeven.search_seven_mod_122_part2.2.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 32
    · exact ⟨26, 32, by omega, hd4, (MinModulusSeven.search_seven_mod_122_part2.2.2.2.2.2.2)⟩
    by_cases hd5 : d ≤ 42
    · exact ⟨33, 42, by omega, hd5, (MinModulusSeven.search_seven_mod_122_part3.1)⟩
    by_cases hd6 : d ≤ 61
    · exact ⟨43, 61, by omega, hd6, (MinModulusSeven.search_seven_mod_122_part3.2.1)⟩
    by_cases hd7 : d ≤ 121
    · exact ⟨62, 121, by omega, hd7, (MinModulusSeven.search_seven_mod_122_part3.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨6, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part3.2.2.2.1)⟩
    by_cases hd1 : d ≤ 20
    · exact ⟨12, 20, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part3.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 28
    · exact ⟨21, 28, by omega, hd2, (MinModulusSeven.search_seven_mod_122_part3.2.2.2.2.2)⟩
    by_cases hd3 : d ≤ 42
    · exact ⟨29, 42, by omega, hd3, (MinModulusSeven.search_seven_mod_122_part4.1)⟩
    by_cases hd4 : d ≤ 70
    · exact ⟨43, 70, by omega, hd4, (MinModulusSeven.search_seven_mod_122_part4.2.1)⟩
    by_cases hd5 : d ≤ 121
    · exact ⟨71, 121, by omega, hd5, (MinModulusSeven.search_seven_mod_122_part4.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨7, 18, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part4.2.2.2.1)⟩
    by_cases hd1 : d ≤ 32
    · exact ⟨19, 32, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part4.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 61
    · exact ⟨33, 61, by omega, hd2, (MinModulusSeven.search_seven_mod_122_part4.2.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 121
    · exact ⟨62, 121, by omega, hd3, (MinModulusSeven.search_seven_mod_122_part4.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 24
    · exact ⟨8, 24, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part5.1)⟩
    by_cases hd1 : d ≤ 51
    · exact ⟨25, 51, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part5.2.1)⟩
    by_cases hd2 : d ≤ 121
    · exact ⟨52, 121, by omega, hd2, (MinModulusSeven.search_seven_mod_122_part5.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 29
    · exact ⟨9, 29, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part5.2.2.2.1)⟩
    by_cases hd1 : d ≤ 121
    · exact ⟨30, 121, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part5.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 47
    · exact ⟨10, 47, by omega, hd0, (MinModulusSeven.search_seven_mod_122_part5.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 121
    · exact ⟨48, 121, by omega, hd1, (MinModulusSeven.search_seven_mod_122_part5.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part6.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part6.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 13
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part6.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 15
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part6.2.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 33
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part6.2.2.2.2.1) c (by omega) h12⟩
  by_cases h13 : c ≤ 120
  · exact ⟨c + 1, 122 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_122_part6.2.2.2.2.2.1) c (by omega) h13⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 122 → r ∣ 122 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 122 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 122 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, (MinModulusSeven.search_seven_mod_122_part6.2.2.2.2.2.2.1)⟩
    by_cases hx1 : x ≤ 13
    · exact ⟨10, 13, by omega, hx1, (MinModulusSeven.search_seven_mod_122_part6.2.2.2.2.2.2.2)⟩
    by_cases hx2 : x ≤ 17
    · exact ⟨14, 17, by omega, hx2, (MinModulusSeven.search_seven_mod_122_part7.1)⟩
    by_cases hx3 : x ≤ 23
    · exact ⟨18, 23, by omega, hx3, (MinModulusSeven.search_seven_mod_122_part7.2.1)⟩
    by_cases hx4 : x ≤ 31
    · exact ⟨24, 31, by omega, hx4, (MinModulusSeven.search_seven_mod_122_part7.2.2.1)⟩
    by_cases hx5 : x ≤ 41
    · exact ⟨32, 41, by omega, hx5, (MinModulusSeven.search_seven_mod_122_part7.2.2.2.1)⟩
    by_cases hx6 : x ≤ 63
    · exact ⟨42, 63, by omega, hx6, (MinModulusSeven.search_seven_mod_122_part7.2.2.2.2.1)⟩
    by_cases hx7 : x ≤ 121
    · exact ⟨64, 121, by omega, hx7, (MinModulusSeven.search_seven_mod_122_part7.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 121
    · exact ⟨62, 121, by omega, hx0, (MinModulusSeven.search_seven_mod_122_part7.2.2.2.2.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert122

theorem solution (g : Fin 7 → ZMod 122) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 59
    MinModulusSeven.Cert122.hU MinModulusSeven.Cert122.hR g
