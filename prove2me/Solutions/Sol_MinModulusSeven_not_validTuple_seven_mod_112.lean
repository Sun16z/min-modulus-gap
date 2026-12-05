import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part1
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part2
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part3
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part4
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part5
import Theorems.Thm_MinModulusSeven_search_seven_mod_112_part6

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert112

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 112 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 112 47 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_112_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨4, 9, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part0.2.1)⟩
    by_cases hd1 : d ≤ 13
    · exact ⟨10, 13, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 18
    · exact ⟨14, 18, by omega, hd2, (MinModulusSeven.search_seven_mod_112_part0.2.2.2.1)⟩
    by_cases hd3 : d ≤ 24
    · exact ⟨19, 24, by omega, hd3, (MinModulusSeven.search_seven_mod_112_part0.2.2.2.2.1)⟩
    by_cases hd4 : d ≤ 31
    · exact ⟨25, 31, by omega, hd4, (MinModulusSeven.search_seven_mod_112_part0.2.2.2.2.2.1)⟩
    by_cases hd5 : d ≤ 40
    · exact ⟨32, 40, by omega, hd5, (MinModulusSeven.search_seven_mod_112_part0.2.2.2.2.2.2)⟩
    by_cases hd6 : d ≤ 58
    · exact ⟨41, 58, by omega, hd6, (MinModulusSeven.search_seven_mod_112_part1.1)⟩
    by_cases hd7 : d ≤ 111
    · exact ⟨59, 111, by omega, hd7, (MinModulusSeven.search_seven_mod_112_part1.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨5, 12, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part1.2.2.1)⟩
    by_cases hd1 : d ≤ 19
    · exact ⟨13, 19, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part1.2.2.2.1)⟩
    by_cases hd2 : d ≤ 28
    · exact ⟨20, 28, by omega, hd2, (MinModulusSeven.search_seven_mod_112_part1.2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 45
    · exact ⟨29, 45, by omega, hd3, (MinModulusSeven.search_seven_mod_112_part1.2.2.2.2.2)⟩
    by_cases hd4 : d ≤ 111
    · exact ⟨46, 111, by omega, hd4, (MinModulusSeven.search_seven_mod_112_part2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨6, 15, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part2.2.1)⟩
    by_cases hd1 : d ≤ 28
    · exact ⟨16, 28, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part2.2.2.1)⟩
    by_cases hd2 : d ≤ 63
    · exact ⟨29, 63, by omega, hd2, (MinModulusSeven.search_seven_mod_112_part2.2.2.2.1)⟩
    by_cases hd3 : d ≤ 111
    · exact ⟨64, 111, by omega, hd3, (MinModulusSeven.search_seven_mod_112_part2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨7, 21, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part2.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 41
    · exact ⟨22, 41, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part3.1)⟩
    by_cases hd2 : d ≤ 111
    · exact ⟨42, 111, by omega, hd2, (MinModulusSeven.search_seven_mod_112_part3.2.1)⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨8, 21, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part3.2.2.1)⟩
    by_cases hd1 : d ≤ 49
    · exact ⟨22, 49, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part3.2.2.2.1)⟩
    by_cases hd2 : d ≤ 111
    · exact ⟨50, 111, by omega, hd2, (MinModulusSeven.search_seven_mod_112_part3.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨9, 27, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part3.2.2.2.2.2)⟩
    by_cases hd1 : d ≤ 77
    · exact ⟨28, 77, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part4.1)⟩
    by_cases hd2 : d ≤ 111
    · exact ⟨78, 111, by omega, hd2, (MinModulusSeven.search_seven_mod_112_part4.2.1)⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 56
    · exact ⟨10, 56, by omega, hd0, (MinModulusSeven.search_seven_mod_112_part4.2.2.1)⟩
    by_cases hd1 : d ≤ 111
    · exact ⟨57, 111, by omega, hd1, (MinModulusSeven.search_seven_mod_112_part4.2.2.2.1)⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_112_part4.2.2.2.2.1) c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_112_part4.2.2.2.2.2.1) c (by omega) h9⟩
  by_cases h10 : c ≤ 14
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_112_part4.2.2.2.2.2.2.1) c (by omega) h10⟩
  by_cases h11 : c ≤ 20
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_112_part4.2.2.2.2.2.2.2) c (by omega) h11⟩
  by_cases h12 : c ≤ 110
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_112_part5.1) c (by omega) h12⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 112 → r ∣ 112 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 112 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 112 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part5.2.1)⟩
    by_cases hx1 : x ≤ 15
    · exact ⟨10, 15, by omega, hx1, (MinModulusSeven.search_seven_mod_112_part5.2.2.1)⟩
    by_cases hx2 : x ≤ 23
    · exact ⟨16, 23, by omega, hx2, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.1)⟩
    by_cases hx3 : x ≤ 33
    · exact ⟨24, 33, by omega, hx3, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.1)⟩
    by_cases hx4 : x ≤ 53
    · exact ⟨34, 53, by omega, hx4, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.2.1)⟩
    by_cases hx5 : x ≤ 111
    · exact ⟨54, 111, by omega, hx5, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨5, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨8, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨9, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨15, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part5.2.2.2.2.2.2.2.2.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨17, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part6.1)⟩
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
  · by_cases hx0 : x ≤ 111
    · exact ⟨29, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part6.2.1)⟩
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
  · by_cases hx0 : x ≤ 111
    · exact ⟨57, 111, by omega, hx0, (MinModulusSeven.search_seven_mod_112_part6.2.2)⟩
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

end MinModulusSeven.Cert112

theorem solution (g : Fin 7 → ZMod 112) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 47
    MinModulusSeven.Cert112.hU MinModulusSeven.Cert112.hR g
