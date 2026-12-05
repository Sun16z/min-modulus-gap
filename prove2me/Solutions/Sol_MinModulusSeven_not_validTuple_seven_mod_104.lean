import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_104_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_104_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_104_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_104_part3

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert104

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 104 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 104 47 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_104_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨4, 12, by omega, hd0, (MinModulusSeven.search_seven_mod_104_part0.2.1)⟩
    by_cases hd1 : d ≤ 19
    · exact ⟨13, 19, by omega, hd1, (MinModulusSeven.search_seven_mod_104_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 29
    · exact ⟨20, 29, by omega, hd2, (MinModulusSeven.search_seven_mod_104_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 50
    · exact ⟨30, 50, by omega, hd3, (MinModulusSeven.search_seven_mod_104_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 103
    · exact ⟨51, 103, by omega, hd4, (MinModulusSeven.search_seven_mod_104_part0.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 16
    · exact ⟨5, 16, by omega, hd0, (MinModulusSeven.search_seven_mod_104_part0.2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 30
    · exact ⟨17, 30, by omega, hd1, (MinModulusSeven.search_seven_mod_104_part1.1)⟩
    by_cases hd2 : d ≤ 72
    · exact ⟨31, 72, by omega, hd2, (MinModulusSeven.search_seven_mod_104_part1.2.1)⟩
    by_cases hd3 : d ≤ 103
    · exact ⟨73, 103, by omega, hd3, (MinModulusSeven.search_seven_mod_104_part1.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨6, 22, by omega, hd0, (MinModulusSeven.search_seven_mod_104_part1.2.2.2.1)⟩
    by_cases hd1 : d ≤ 86
    · exact ⟨23, 86, by omega, hd1, (MinModulusSeven.search_seven_mod_104_part1.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 103
    · exact ⟨87, 103, by omega, hd2, (MinModulusSeven.search_seven_mod_104_part1.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨7, 32, by omega, hd0, (MinModulusSeven.search_seven_mod_104_part1.2.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 103
    · exact ⟨33, 103, by omega, hd1, (MinModulusSeven.search_seven_mod_104_part1.2.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 64
    · exact ⟨8, 64, by omega, hd0, (MinModulusSeven.search_seven_mod_104_part2.1)⟩
    by_cases hd1 : d ≤ 103
    · exact ⟨65, 103, by omega, hd1, (MinModulusSeven.search_seven_mod_104_part2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_104_part2.2.2.1) c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_104_part2.2.2.2.1) c (by omega) h7⟩
  by_cases h8 : c ≤ 12
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_104_part2.2.2.2.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 25
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_104_part2.2.2.2.2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 102
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_104_part2.2.2.2.2.2.2.1) c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 104 → r ∣ 104 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 104 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 104 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 13
    · exact ⟨3, 13, by omega, hx0, (MinModulusSeven.search_seven_mod_104_part2.2.2.2.2.2.2.2)⟩
    by_cases hx1 : x ≤ 25
    · exact ⟨14, 25, by omega, hx1, (MinModulusSeven.search_seven_mod_104_part3.1)⟩
    by_cases hx2 : x ≤ 51
    · exact ⟨26, 51, by omega, hx2, (MinModulusSeven.search_seven_mod_104_part3.2.1)⟩
    by_cases hx3 : x ≤ 103
    · exact ⟨52, 103, by omega, hx3, (MinModulusSeven.search_seven_mod_104_part3.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 103
    · exact ⟨5, 103, by omega, hx0, (MinModulusSeven.search_seven_mod_104_part3.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 103
    · exact ⟨9, 103, by omega, hx0, (MinModulusSeven.search_seven_mod_104_part3.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 103
    · exact ⟨14, 103, by omega, hx0, (MinModulusSeven.search_seven_mod_104_part3.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 103
    · exact ⟨27, 103, by omega, hx0, (MinModulusSeven.search_seven_mod_104_part3.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 103
    · exact ⟨53, 103, by omega, hx0, (MinModulusSeven.search_seven_mod_104_part3.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert104

theorem solution (g : Fin 7 → ZMod 104) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 47
    MinModulusSeven.Cert104.hU MinModulusSeven.Cert104.hR g
