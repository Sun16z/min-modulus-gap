import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_102_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_102_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_102_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_102_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_102_part4

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert102

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 102 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 102 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨4, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_102_part0.2.1)⟩
    by_cases hd1 : d ≤ 18
    · exact ⟨12, 18, by omega, hd1, (MinModulusSeven.search_seven_mod_102_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 29
    · exact ⟨19, 29, by omega, hd2, (MinModulusSeven.search_seven_mod_102_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 50
    · exact ⟨30, 50, by omega, hd3, (MinModulusSeven.search_seven_mod_102_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 101
    · exact ⟨51, 101, by omega, hd4, (MinModulusSeven.search_seven_mod_102_part0.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨5, 15, by omega, hd0, (MinModulusSeven.search_seven_mod_102_part0.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨16, 29, by omega, hd1, (MinModulusSeven.search_seven_mod_102_part1.1)⟩
    by_cases hd2 : d ≤ 73
    · exact ⟨30, 73, by omega, hd2, (MinModulusSeven.search_seven_mod_102_part1.2.1)⟩
    by_cases hd3 : d ≤ 101
    · exact ⟨74, 101, by omega, hd3, (MinModulusSeven.search_seven_mod_102_part1.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 20
    · exact ⟨6, 20, by omega, hd0, (MinModulusSeven.search_seven_mod_102_part1.2.2.2.1)⟩
    by_cases hd1 : d ≤ 43
    · exact ⟨21, 43, by omega, hd1, (MinModulusSeven.search_seven_mod_102_part1.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 101
    · exact ⟨44, 101, by omega, hd2, (MinModulusSeven.search_seven_mod_102_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨7, 26, by omega, hd0, (MinModulusSeven.search_seven_mod_102_part1.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 69
    · exact ⟨27, 69, by omega, hd1, (MinModulusSeven.search_seven_mod_102_part2.1)⟩
    by_cases hd2 : d ≤ 101
    · exact ⟨70, 101, by omega, hd2, (MinModulusSeven.search_seven_mod_102_part2.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 38
    · exact ⟨8, 38, by omega, hd0, (MinModulusSeven.search_seven_mod_102_part2.2.2.1)⟩
    by_cases hd1 : d ≤ 101
    · exact ⟨39, 101, by omega, hd1, (MinModulusSeven.search_seven_mod_102_part2.2.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part2.2.2.2.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 68
    · exact ⟨10, 68, by omega, hd0, (MinModulusSeven.search_seven_mod_102_part2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 101
    · exact ⟨69, 101, by omega, hd1, (MinModulusSeven.search_seven_mod_102_part2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part2.2.2.2.2.2.2.2) c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part3.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 14
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part3.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 16
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part3.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 21
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part3.2.2.2.1) c (by omega) h12⟩
  by_cases h13 : c ≤ 100
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_102_part3.2.2.2.2.1) c (by omega) h13⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 102 → r ∣ 102 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 102 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 102 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 15
    · exact ⟨3, 15, by omega, hx0, (MinModulusSeven.search_seven_mod_102_part3.2.2.2.2.2.1)⟩
    by_cases hx1 : x ≤ 31
    · exact ⟨16, 31, by omega, hx1, (MinModulusSeven.search_seven_mod_102_part3.2.2.2.2.2.2)⟩
    by_cases hx2 : x ≤ 101
    · exact ⟨32, 101, by omega, hx2, (MinModulusSeven.search_seven_mod_102_part4.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 101
    · exact ⟨4, 101, by omega, hx0, (MinModulusSeven.search_seven_mod_102_part4.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 101
    · exact ⟨7, 101, by omega, hx0, (MinModulusSeven.search_seven_mod_102_part4.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 101
    · exact ⟨18, 101, by omega, hx0, (MinModulusSeven.search_seven_mod_102_part4.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 101
    · exact ⟨35, 101, by omega, hx0, (MinModulusSeven.search_seven_mod_102_part4.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 101
    · exact ⟨52, 101, by omega, hx0, (MinModulusSeven.search_seven_mod_102_part4.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert102

theorem solution (g : Fin 7 → ZMod 102) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 31
    MinModulusSeven.Cert102.hU MinModulusSeven.Cert102.hR g
