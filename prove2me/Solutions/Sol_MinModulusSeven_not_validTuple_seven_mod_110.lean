import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_110_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_110_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_110_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_110_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_110_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_110_part5

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert110

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 110 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 110 39 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_110_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 10
    · exact ⟨4, 10, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part0.2.1)⟩
    by_cases hd1 : d ≤ 15
    · exact ⟨11, 15, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 21
    · exact ⟨16, 21, by omega, hd2, (MinModulusSeven.search_seven_mod_110_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 29
    · exact ⟨22, 29, by omega, hd3, (MinModulusSeven.search_seven_mod_110_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 40
    · exact ⟨30, 40, by omega, hd4, (MinModulusSeven.search_seven_mod_110_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 61
    · exact ⟨41, 61, by omega, hd5, (MinModulusSeven.search_seven_mod_110_part0.2.2.2.2.2.2)⟩
    by_cases hd6 : d ≤ 109
    · exact ⟨62, 109, by omega, hd6, (MinModulusSeven.search_seven_mod_110_part1.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 13
    · exact ⟨5, 13, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part1.2.1)⟩
    by_cases hd1 : d ≤ 22
    · exact ⟨14, 22, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part1.2.2.1)⟩
    by_cases hd2 : d ≤ 35
    · exact ⟨23, 35, by omega, hd2, (MinModulusSeven.search_seven_mod_110_part1.2.2.2.1)⟩
    by_cases hd3 : d ≤ 70
    · exact ⟨36, 70, by omega, hd3, (MinModulusSeven.search_seven_mod_110_part1.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 109
    · exact ⟨71, 109, by omega, hd4, (MinModulusSeven.search_seven_mod_110_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 14
    · exact ⟨6, 14, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part1.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 24
    · exact ⟨15, 24, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part2.1)⟩
    by_cases hd2 : d ≤ 44
    · exact ⟨25, 44, by omega, hd2, (MinModulusSeven.search_seven_mod_110_part2.2.1)⟩
    by_cases hd3 : d ≤ 109
    · exact ⟨45, 109, by omega, hd3, (MinModulusSeven.search_seven_mod_110_part2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨7, 21, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 52
    · exact ⟨22, 52, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 109
    · exact ⟨53, 109, by omega, hd2, (MinModulusSeven.search_seven_mod_110_part2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 30
    · exact ⟨8, 30, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part3.1)⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨31, 109, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part3.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 40
    · exact ⟨9, 40, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part3.2.2.1)⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨41, 109, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part3.2.2.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 49
    · exact ⟨10, 49, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part3.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨50, 109, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part3.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · obtain rfl : c = 10 := by omega
    by_cases hd0 : d ≤ 71
    · exact ⟨11, 71, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part3.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨72, 109, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part3.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h9 : c ≤ 11
  · obtain rfl : c = 11 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨12, 45, by omega, hd0, (MinModulusSeven.search_seven_mod_110_part4.1)⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨46, 109, by omega, hd1, (MinModulusSeven.search_seven_mod_110_part4.2.1)⟩
    exfalso; omega
  by_cases h10 : c ≤ 12
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_110_part4.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 14
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_110_part4.2.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 18
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_110_part4.2.2.2.2.1) c (by omega) h12⟩
  by_cases h13 : c ≤ 25
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_110_part4.2.2.2.2.2.1) c (by omega) h13⟩
  by_cases h14 : c ≤ 108
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_110_part4.2.2.2.2.2.2.1) c (by omega) h14⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 110 → r ∣ 110 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 110 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 110 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 11
    · exact ⟨3, 11, by omega, hx0, (MinModulusSeven.search_seven_mod_110_part4.2.2.2.2.2.2.2)⟩
    by_cases hx1 : x ≤ 21
    · exact ⟨12, 21, by omega, hx1, (MinModulusSeven.search_seven_mod_110_part5.1)⟩
    by_cases hx2 : x ≤ 35
    · exact ⟨22, 35, by omega, hx2, (MinModulusSeven.search_seven_mod_110_part5.2.1)⟩
    by_cases hx3 : x ≤ 109
    · exact ⟨36, 109, by omega, hx3, (MinModulusSeven.search_seven_mod_110_part5.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 109
    · exact ⟨6, 109, by omega, hx0, (MinModulusSeven.search_seven_mod_110_part5.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 109
    · exact ⟨11, 109, by omega, hx0, (MinModulusSeven.search_seven_mod_110_part5.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 109
    · exact ⟨12, 109, by omega, hx0, (MinModulusSeven.search_seven_mod_110_part5.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 109
    · exact ⟨23, 109, by omega, hx0, (MinModulusSeven.search_seven_mod_110_part5.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 109
    · exact ⟨56, 109, by omega, hx0, (MinModulusSeven.search_seven_mod_110_part5.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert110

theorem solution (g : Fin 7 → ZMod 110) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 39
    MinModulusSeven.Cert110.hU MinModulusSeven.Cert110.hR g
