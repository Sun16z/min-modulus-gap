import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part6
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part7
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part8
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part9
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part10
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part11
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part12
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part13
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part14
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part15
import Theorems.Thm_MinModulusSeven_search_seven_mod_120_part16

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert120

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 120 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 120 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨4, 8, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part0.2.1)⟩
    by_cases hd1 : d ≤ 10
    · exact ⟨9, 10, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 12
    · exact ⟨11, 12, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 14
    · exact ⟨13, 14, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 16
    · exact ⟨15, 16, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 19
    · exact ⟨17, 19, by omega, hd5, (MinModulusSeven.search_seven_mod_120_part0.2.2.2.2.2.2.1)⟩
    by_cases hd6 : d ≤ 22
    · exact ⟨20, 22, by omega, hd6, (MinModulusSeven.search_seven_mod_120_part0.2.2.2.2.2.2.2)⟩
    by_cases hd7 : d ≤ 25
    · exact ⟨23, 25, by omega, hd7, (MinModulusSeven.search_seven_mod_120_part1.1)⟩
    by_cases hd8 : d ≤ 29
    · exact ⟨26, 29, by omega, hd8, (MinModulusSeven.search_seven_mod_120_part1.2.1)⟩
    by_cases hd9 : d ≤ 34
    · exact ⟨30, 34, by omega, hd9, (MinModulusSeven.search_seven_mod_120_part1.2.2.1)⟩
    by_cases hd10 : d ≤ 39
    · exact ⟨35, 39, by omega, hd10, (MinModulusSeven.search_seven_mod_120_part1.2.2.2.1)⟩
    by_cases hd11 : d ≤ 46
    · exact ⟨40, 46, by omega, hd11, (MinModulusSeven.search_seven_mod_120_part1.2.2.2.2.1)⟩
    by_cases hd12 : d ≤ 59
    · exact ⟨47, 59, by omega, hd12, (MinModulusSeven.search_seven_mod_120_part1.2.2.2.2.2)⟩
    by_cases hd13 : d ≤ 74
    · exact ⟨60, 74, by omega, hd13, (MinModulusSeven.search_seven_mod_120_part2.1)⟩
    by_cases hd14 : d ≤ 119
    · exact ⟨75, 119, by omega, hd14, (MinModulusSeven.search_seven_mod_120_part2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨5, 8, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part2.2.2.1)⟩
    by_cases hd1 : d ≤ 11
    · exact ⟨9, 11, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 14
    · exact ⟨12, 14, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part2.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 17
    · exact ⟨15, 17, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part2.2.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 21
    · exact ⟨18, 21, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part2.2.2.2.2.2.2)⟩
    by_cases hd5 : d ≤ 27
    · exact ⟨22, 27, by omega, hd5, (MinModulusSeven.search_seven_mod_120_part3.1)⟩
    by_cases hd6 : d ≤ 33
    · exact ⟨28, 33, by omega, hd6, (MinModulusSeven.search_seven_mod_120_part3.2.1)⟩
    by_cases hd7 : d ≤ 40
    · exact ⟨34, 40, by omega, hd7, (MinModulusSeven.search_seven_mod_120_part3.2.2.1)⟩
    by_cases hd8 : d ≤ 55
    · exact ⟨41, 55, by omega, hd8, (MinModulusSeven.search_seven_mod_120_part3.2.2.2.1)⟩
    by_cases hd9 : d ≤ 77
    · exact ⟨56, 77, by omega, hd9, (MinModulusSeven.search_seven_mod_120_part3.2.2.2.2.1)⟩
    by_cases hd10 : d ≤ 119
    · exact ⟨78, 119, by omega, hd10, (MinModulusSeven.search_seven_mod_120_part3.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 10
    · exact ⟨6, 10, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part3.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 14
    · exact ⟨11, 14, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part4.1)⟩
    by_cases hd2 : d ≤ 18
    · exact ⟨15, 18, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part4.2.1)⟩
    by_cases hd3 : d ≤ 24
    · exact ⟨19, 24, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part4.2.2.1)⟩
    by_cases hd4 : d ≤ 30
    · exact ⟨25, 30, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part4.2.2.2.1)⟩
    by_cases hd5 : d ≤ 40
    · exact ⟨31, 40, by omega, hd5, (MinModulusSeven.search_seven_mod_120_part4.2.2.2.2.1)⟩
    by_cases hd6 : d ≤ 57
    · exact ⟨41, 57, by omega, hd6, (MinModulusSeven.search_seven_mod_120_part4.2.2.2.2.2)⟩
    by_cases hd7 : d ≤ 94
    · exact ⟨58, 94, by omega, hd7, (MinModulusSeven.search_seven_mod_120_part5.1)⟩
    by_cases hd8 : d ≤ 119
    · exact ⟨95, 119, by omega, hd8, (MinModulusSeven.search_seven_mod_120_part5.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨7, 12, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part5.2.2.1)⟩
    by_cases hd1 : d ≤ 17
    · exact ⟨13, 17, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part5.2.2.2.1)⟩
    by_cases hd2 : d ≤ 22
    · exact ⟨18, 22, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part5.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 29
    · exact ⟨23, 29, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part5.2.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 37
    · exact ⟨30, 37, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part5.2.2.2.2.2.2)⟩
    by_cases hd5 : d ≤ 50
    · exact ⟨38, 50, by omega, hd5, (MinModulusSeven.search_seven_mod_120_part6.1)⟩
    by_cases hd6 : d ≤ 78
    · exact ⟨51, 78, by omega, hd6, (MinModulusSeven.search_seven_mod_120_part6.2.1)⟩
    by_cases hd7 : d ≤ 119
    · exact ⟨79, 119, by omega, hd7, (MinModulusSeven.search_seven_mod_120_part6.2.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 14
    · exact ⟨8, 14, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part6.2.2.2.1)⟩
    by_cases hd1 : d ≤ 21
    · exact ⟨15, 21, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part6.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 30
    · exact ⟨22, 30, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part6.2.2.2.2.2)⟩
    by_cases hd3 : d ≤ 42
    · exact ⟨31, 42, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part7.1)⟩
    by_cases hd4 : d ≤ 66
    · exact ⟨43, 66, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part7.2.1)⟩
    by_cases hd5 : d ≤ 119
    · exact ⟨67, 119, by omega, hd5, (MinModulusSeven.search_seven_mod_120_part7.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 16
    · exact ⟨9, 16, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part7.2.2.2.1)⟩
    by_cases hd1 : d ≤ 26
    · exact ⟨17, 26, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part7.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 38
    · exact ⟨27, 38, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part7.2.2.2.2.2)⟩
    by_cases hd3 : d ≤ 61
    · exact ⟨39, 61, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part8.1)⟩
    by_cases hd4 : d ≤ 119
    · exact ⟨62, 119, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part8.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨10, 15, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part8.2.2.1)⟩
    by_cases hd1 : d ≤ 24
    · exact ⟨16, 24, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part8.2.2.2.1)⟩
    by_cases hd2 : d ≤ 35
    · exact ⟨25, 35, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part8.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 63
    · exact ⟨36, 63, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part8.2.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 119
    · exact ⟨64, 119, by omega, hd4, (MinModulusSeven.search_seven_mod_120_part8.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · obtain rfl : c = 10 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨11, 22, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part9.1)⟩
    by_cases hd1 : d ≤ 33
    · exact ⟨23, 33, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part9.2.1)⟩
    by_cases hd2 : d ≤ 57
    · exact ⟨34, 57, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part9.2.2.1)⟩
    by_cases hd3 : d ≤ 119
    · exact ⟨58, 119, by omega, hd3, (MinModulusSeven.search_seven_mod_120_part9.2.2.2.1)⟩
    exfalso; omega
  by_cases h9 : c ≤ 11
  · obtain rfl : c = 11 := by omega
    by_cases hd0 : d ≤ 30
    · exact ⟨12, 30, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part9.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 119
    · exact ⟨31, 119, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part9.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h10 : c ≤ 12
  · obtain rfl : c = 12 := by omega
    by_cases hd0 : d ≤ 29
    · exact ⟨13, 29, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part10.1)⟩
    by_cases hd1 : d ≤ 69
    · exact ⟨30, 69, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part10.2.1)⟩
    by_cases hd2 : d ≤ 119
    · exact ⟨70, 119, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part10.2.2.1)⟩
    exfalso; omega
  by_cases h11 : c ≤ 13
  · obtain rfl : c = 13 := by omega
    by_cases hd0 : d ≤ 33
    · exact ⟨14, 33, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part10.2.2.2.1)⟩
    by_cases hd1 : d ≤ 74
    · exact ⟨34, 74, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part10.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 119
    · exact ⟨75, 119, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part10.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h12 : c ≤ 14
  · obtain rfl : c = 14 := by omega
    by_cases hd0 : d ≤ 43
    · exact ⟨15, 43, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part10.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 119
    · exact ⟨44, 119, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part10.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h13 : c ≤ 15
  · obtain rfl : c = 15 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨16, 32, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part11.1)⟩
    by_cases hd1 : d ≤ 52
    · exact ⟨33, 52, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part11.2.1)⟩
    by_cases hd2 : d ≤ 119
    · exact ⟨53, 119, by omega, hd2, (MinModulusSeven.search_seven_mod_120_part11.2.2.1)⟩
    exfalso; omega
  by_cases h14 : c ≤ 16
  · obtain rfl : c = 16 := by omega
    by_cases hd0 : d ≤ 35
    · exact ⟨17, 35, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part11.2.2.2.1)⟩
    by_cases hd1 : d ≤ 119
    · exact ⟨36, 119, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part11.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h15 : c ≤ 18
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part11.2.2.2.2.2.1) c (by omega) h15⟩
  by_cases h16 : c ≤ 19
  · obtain rfl : c = 19 := by omega
    by_cases hd0 : d ≤ 80
    · exact ⟨20, 80, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part11.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 119
    · exact ⟨81, 119, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part11.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h17 : c ≤ 20
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part12.1) c (by omega) h17⟩
  by_cases h18 : c ≤ 21
  · obtain rfl : c = 21 := by omega
    by_cases hd0 : d ≤ 51
    · exact ⟨22, 51, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part12.2.1)⟩
    by_cases hd1 : d ≤ 119
    · exact ⟨52, 119, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part12.2.2.1)⟩
    exfalso; omega
  by_cases h19 : c ≤ 22
  · obtain rfl : c = 22 := by omega
    by_cases hd0 : d ≤ 60
    · exact ⟨23, 60, by omega, hd0, (MinModulusSeven.search_seven_mod_120_part12.2.2.2.1)⟩
    by_cases hd1 : d ≤ 119
    · exact ⟨61, 119, by omega, hd1, (MinModulusSeven.search_seven_mod_120_part12.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h20 : c ≤ 23
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part12.2.2.2.2.2.1) c (by omega) h20⟩
  by_cases h21 : c ≤ 24
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part12.2.2.2.2.2.2.1) c (by omega) h21⟩
  by_cases h22 : c ≤ 25
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part12.2.2.2.2.2.2.2) c (by omega) h22⟩
  by_cases h23 : c ≤ 26
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part13.1) c (by omega) h23⟩
  by_cases h24 : c ≤ 28
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part13.2.1) c (by omega) h24⟩
  by_cases h25 : c ≤ 33
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part13.2.2.1) c (by omega) h25⟩
  by_cases h26 : c ≤ 38
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part13.2.2.2.1) c (by omega) h26⟩
  by_cases h27 : c ≤ 118
  · exact ⟨c + 1, 120 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_120_part13.2.2.2.2.1) c (by omega) h27⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 120 → r ∣ 120 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 120 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 120 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 5
    · exact ⟨3, 5, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part13.2.2.2.2.2.1)⟩
    by_cases hx1 : x ≤ 7
    · exact ⟨6, 7, by omega, hx1, (MinModulusSeven.search_seven_mod_120_part13.2.2.2.2.2.2)⟩
    by_cases hx2 : x ≤ 9
    · exact ⟨8, 9, by omega, hx2, (MinModulusSeven.search_seven_mod_120_part14.1)⟩
    by_cases hx3 : x ≤ 11
    · exact ⟨10, 11, by omega, hx3, (MinModulusSeven.search_seven_mod_120_part14.2.1)⟩
    by_cases hx4 : x ≤ 13
    · exact ⟨12, 13, by omega, hx4, (MinModulusSeven.search_seven_mod_120_part14.2.2.1)⟩
    by_cases hx5 : x ≤ 17
    · exact ⟨14, 17, by omega, hx5, (MinModulusSeven.search_seven_mod_120_part14.2.2.2.1)⟩
    by_cases hx6 : x ≤ 19
    · exact ⟨18, 19, by omega, hx6, (MinModulusSeven.search_seven_mod_120_part14.2.2.2.2.1)⟩
    by_cases hx7 : x ≤ 23
    · exact ⟨20, 23, by omega, hx7, (MinModulusSeven.search_seven_mod_120_part14.2.2.2.2.2.1)⟩
    by_cases hx8 : x ≤ 26
    · exact ⟨24, 26, by omega, hx8, (MinModulusSeven.search_seven_mod_120_part14.2.2.2.2.2.2.1)⟩
    by_cases hx9 : x ≤ 31
    · exact ⟨27, 31, by omega, hx9, (MinModulusSeven.search_seven_mod_120_part14.2.2.2.2.2.2.2)⟩
    by_cases hx10 : x ≤ 35
    · exact ⟨32, 35, by omega, hx10, (MinModulusSeven.search_seven_mod_120_part15.1)⟩
    by_cases hx11 : x ≤ 41
    · exact ⟨36, 41, by omega, hx11, (MinModulusSeven.search_seven_mod_120_part15.2.1)⟩
    by_cases hx12 : x ≤ 53
    · exact ⟨42, 53, by omega, hx12, (MinModulusSeven.search_seven_mod_120_part15.2.2.1)⟩
    by_cases hx13 : x ≤ 67
    · exact ⟨54, 67, by omega, hx13, (MinModulusSeven.search_seven_mod_120_part15.2.2.2.1)⟩
    by_cases hx14 : x ≤ 119
    · exact ⟨68, 119, by omega, hx14, (MinModulusSeven.search_seven_mod_120_part15.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 26
    · exact ⟨4, 26, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part15.2.2.2.2.2)⟩
    by_cases hx1 : x ≤ 65
    · exact ⟨27, 65, by omega, hx1, (MinModulusSeven.search_seven_mod_120_part16.1)⟩
    by_cases hx2 : x ≤ 119
    · exact ⟨66, 119, by omega, hx2, (MinModulusSeven.search_seven_mod_120_part16.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨5, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨6, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨7, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨9, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨11, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨13, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨16, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨21, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨25, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 119
    · exact ⟨31, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 119
    · exact ⟨41, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 119
    · exact ⟨61, 119, by omega, hx0, (MinModulusSeven.search_seven_mod_120_part16.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert120

theorem solution (g : Fin 7 → ZMod 120) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 31
    MinModulusSeven.Cert120.hU MinModulusSeven.Cert120.hR g
