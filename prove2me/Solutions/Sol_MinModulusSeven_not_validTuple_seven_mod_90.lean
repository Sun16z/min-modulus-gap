import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_90_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_90_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_90_part2

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert90

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 90 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 90 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 19
    · exact ⟨4, 19, by omega, hd0, (MinModulusSeven.search_seven_mod_90_part0.2.1)⟩
    by_cases hd1 : d ≤ 51
    · exact ⟨20, 51, by omega, hd1, (MinModulusSeven.search_seven_mod_90_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 89
    · exact ⟨52, 89, by omega, hd2, (MinModulusSeven.search_seven_mod_90_part0.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨5, 27, by omega, hd0, (MinModulusSeven.search_seven_mod_90_part0.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 89
    · exact ⟨28, 89, by omega, hd1, (MinModulusSeven.search_seven_mod_90_part0.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨6, 32, by omega, hd0, (MinModulusSeven.search_seven_mod_90_part0.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 89
    · exact ⟨33, 89, by omega, hd1, (MinModulusSeven.search_seven_mod_90_part0.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨7, 45, by omega, hd0, (MinModulusSeven.search_seven_mod_90_part0.2.2.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 89
    · exact ⟨46, 89, by omega, hd1, (MinModulusSeven.search_seven_mod_90_part1.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.2.1) c (by omega) h7⟩
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.2.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 14
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.2.2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 17
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.2.2.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 26
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.2.2.2.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 88
  · exact ⟨c + 1, 90 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_90_part1.2.2.2.2.2.2.2.2) c (by omega) h12⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 90 → r ∣ 90 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 90 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 90 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 21
    · exact ⟨3, 21, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.1)⟩
    by_cases hx1 : x ≤ 89
    · exact ⟨22, 89, by omega, hx1, (MinModulusSeven.search_seven_mod_90_part2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨4, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨6, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨7, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨10, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨11, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨16, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 89
    · exact ⟨19, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 89
    · exact ⟨31, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 89
    · exact ⟨46, 89, by omega, hx0, (MinModulusSeven.search_seven_mod_90_part2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert90

theorem solution (g : Fin 7 → ZMod 90) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert90.hU MinModulusSeven.Cert90.hR g
