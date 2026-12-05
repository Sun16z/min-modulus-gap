import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_96_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_96_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_96_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_96_part3

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert96

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 96 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 96 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 14
    · exact ⟨4, 14, by omega, hd0, (MinModulusSeven.search_seven_mod_96_part0.2.1)⟩
    by_cases hd1 : d ≤ 26
    · exact ⟨15, 26, by omega, hd1, (MinModulusSeven.search_seven_mod_96_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 53
    · exact ⟨27, 53, by omega, hd2, (MinModulusSeven.search_seven_mod_96_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 95
    · exact ⟨54, 95, by omega, hd3, (MinModulusSeven.search_seven_mod_96_part0.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, (MinModulusSeven.search_seven_mod_96_part0.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 46
    · exact ⟨19, 46, by omega, hd1, (MinModulusSeven.search_seven_mod_96_part0.2.2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 95
    · exact ⟨47, 95, by omega, hd2, (MinModulusSeven.search_seven_mod_96_part0.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 24
    · exact ⟨6, 24, by omega, hd0, (MinModulusSeven.search_seven_mod_96_part1.1)⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨25, 95, by omega, hd1, (MinModulusSeven.search_seven_mod_96_part1.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨7, 32, by omega, hd0, (MinModulusSeven.search_seven_mod_96_part1.2.2.1)⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨33, 95, by omega, hd1, (MinModulusSeven.search_seven_mod_96_part1.2.2.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 73
    · exact ⟨8, 73, by omega, hd0, (MinModulusSeven.search_seven_mod_96_part1.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨74, 95, by omega, hd1, (MinModulusSeven.search_seven_mod_96_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part1.2.2.2.2.2.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part1.2.2.2.2.2.2.2) c (by omega) h7⟩
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 16
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part2.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 94
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_96_part2.2.2.2.1) c (by omega) h11⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 96 → r ∣ 96 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 96 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 96 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 17
    · exact ⟨3, 17, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part2.2.2.2.2.1)⟩
    by_cases hx1 : x ≤ 47
    · exact ⟨18, 47, by omega, hx1, (MinModulusSeven.search_seven_mod_96_part2.2.2.2.2.2.1)⟩
    by_cases hx2 : x ≤ 95
    · exact ⟨48, 95, by omega, hx2, (MinModulusSeven.search_seven_mod_96_part2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨4, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part2.2.2.2.2.2.2.2)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨5, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨7, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨9, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨13, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨17, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨25, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨33, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 95
    · exact ⟨49, 95, by omega, hx0, (MinModulusSeven.search_seven_mod_96_part3.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert96

theorem solution (g : Fin 7 → ZMod 96) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 31
    MinModulusSeven.Cert96.hU MinModulusSeven.Cert96.hR g
