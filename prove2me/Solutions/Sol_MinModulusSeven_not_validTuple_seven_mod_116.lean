import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_116_part6

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert116

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 116 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 116 55 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 116 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_116_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨4, 8, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part0.2.1)⟩
    by_cases hd1 : d ≤ 10
    · exact ⟨9, 10, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 13
    · exact ⟨11, 13, by omega, hd2, (MinModulusSeven.search_seven_mod_116_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 17
    · exact ⟨14, 17, by omega, hd3, (MinModulusSeven.search_seven_mod_116_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 21
    · exact ⟨18, 21, by omega, hd4, (MinModulusSeven.search_seven_mod_116_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 26
    · exact ⟨22, 26, by omega, hd5, (MinModulusSeven.search_seven_mod_116_part0.2.2.2.2.2.2.1)⟩
    by_cases hd6 : d ≤ 32
    · exact ⟨27, 32, by omega, hd6, (MinModulusSeven.search_seven_mod_116_part0.2.2.2.2.2.2.2)⟩
    by_cases hd7 : d ≤ 40
    · exact ⟨33, 40, by omega, hd7, (MinModulusSeven.search_seven_mod_116_part1.1)⟩
    by_cases hd8 : d ≤ 55
    · exact ⟨41, 55, by omega, hd8, (MinModulusSeven.search_seven_mod_116_part1.2.1)⟩
    by_cases hd9 : d ≤ 75
    · exact ⟨56, 75, by omega, hd9, (MinModulusSeven.search_seven_mod_116_part1.2.2.1)⟩
    by_cases hd10 : d ≤ 115
    · exact ⟨76, 115, by omega, hd10, (MinModulusSeven.search_seven_mod_116_part1.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨5, 11, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part1.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 16
    · exact ⟨12, 16, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part1.2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 23
    · exact ⟨17, 23, by omega, hd2, (MinModulusSeven.search_seven_mod_116_part1.2.2.2.2.2.2)⟩
    by_cases hd3 : d ≤ 32
    · exact ⟨24, 32, by omega, hd3, (MinModulusSeven.search_seven_mod_116_part2.1)⟩
    by_cases hd4 : d ≤ 46
    · exact ⟨33, 46, by omega, hd4, (MinModulusSeven.search_seven_mod_116_part2.2.1)⟩
    by_cases hd5 : d ≤ 81
    · exact ⟨47, 81, by omega, hd5, (MinModulusSeven.search_seven_mod_116_part2.2.2.1)⟩
    by_cases hd6 : d ≤ 115
    · exact ⟨82, 115, by omega, hd6, (MinModulusSeven.search_seven_mod_116_part2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨6, 12, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 23
    · exact ⟨13, 23, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part2.2.2.2.2.2.1)⟩
    by_cases hd2 : d ≤ 37
    · exact ⟨24, 37, by omega, hd2, (MinModulusSeven.search_seven_mod_116_part2.2.2.2.2.2.2)⟩
    by_cases hd3 : d ≤ 80
    · exact ⟨38, 80, by omega, hd3, (MinModulusSeven.search_seven_mod_116_part3.1)⟩
    by_cases hd4 : d ≤ 115
    · exact ⟨81, 115, by omega, hd4, (MinModulusSeven.search_seven_mod_116_part3.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨7, 21, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part3.2.2.1)⟩
    by_cases hd1 : d ≤ 44
    · exact ⟨22, 44, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part3.2.2.2.1)⟩
    by_cases hd2 : d ≤ 115
    · exact ⟨45, 115, by omega, hd2, (MinModulusSeven.search_seven_mod_116_part3.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 28
    · exact ⟨8, 28, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part3.2.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 115
    · exact ⟨29, 115, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part3.2.2.2.2.2.2)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 37
    · exact ⟨9, 37, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part4.1)⟩
    by_cases hd1 : d ≤ 115
    · exact ⟨38, 115, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part4.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 75
    · exact ⟨10, 75, by omega, hd0, (MinModulusSeven.search_seven_mod_116_part4.2.2.1)⟩
    by_cases hd1 : d ≤ 115
    · exact ⟨76, 115, by omega, hd1, (MinModulusSeven.search_seven_mod_116_part4.2.2.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 116 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_116_part4.2.2.2.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 11
  · exact ⟨c + 1, 116 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_116_part4.2.2.2.2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 15
  · exact ⟨c + 1, 116 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_116_part4.2.2.2.2.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 26
  · exact ⟨c + 1, 116 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_116_part4.2.2.2.2.2.2.2.1) c (by omega) h11⟩
  by_cases h12 : c ≤ 114
  · exact ⟨c + 1, 116 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_116_part4.2.2.2.2.2.2.2.2) c (by omega) h12⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 116 → r ∣ 116 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 116 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 116 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, (MinModulusSeven.search_seven_mod_116_part5.1)⟩
    by_cases hx1 : x ≤ 13
    · exact ⟨10, 13, by omega, hx1, (MinModulusSeven.search_seven_mod_116_part5.2.1)⟩
    by_cases hx2 : x ≤ 19
    · exact ⟨14, 19, by omega, hx2, (MinModulusSeven.search_seven_mod_116_part5.2.2.1)⟩
    by_cases hx3 : x ≤ 27
    · exact ⟨20, 27, by omega, hx3, (MinModulusSeven.search_seven_mod_116_part5.2.2.2.1)⟩
    by_cases hx4 : x ≤ 37
    · exact ⟨28, 37, by omega, hx4, (MinModulusSeven.search_seven_mod_116_part5.2.2.2.2.1)⟩
    by_cases hx5 : x ≤ 57
    · exact ⟨38, 57, by omega, hx5, (MinModulusSeven.search_seven_mod_116_part5.2.2.2.2.2.1)⟩
    by_cases hx6 : x ≤ 115
    · exact ⟨58, 115, by omega, hx6, (MinModulusSeven.search_seven_mod_116_part5.2.2.2.2.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 115
    · exact ⟨5, 115, by omega, hx0, (MinModulusSeven.search_seven_mod_116_part6.1)⟩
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
  · by_cases hx0 : x ≤ 115
    · exact ⟨30, 115, by omega, hx0, (MinModulusSeven.search_seven_mod_116_part6.2.1)⟩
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
  · by_cases hx0 : x ≤ 115
    · exact ⟨59, 115, by omega, hx0, (MinModulusSeven.search_seven_mod_116_part6.2.2)⟩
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

end MinModulusSeven.Cert116

theorem solution (g : Fin 7 → ZMod 116) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 55
    MinModulusSeven.Cert116.hU MinModulusSeven.Cert116.hR g
