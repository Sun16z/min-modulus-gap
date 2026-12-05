import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_88_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_88_part1

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert88

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 88 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 88 39 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 88 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_88_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨4, 22, by omega, hd0, (MinModulusSeven.search_seven_mod_88_part0.2.1)⟩
    by_cases hd1 : d ≤ 87
    · exact ⟨23, 87, by omega, hd1, (MinModulusSeven.search_seven_mod_88_part0.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 43
    · exact ⟨5, 43, by omega, hd0, (MinModulusSeven.search_seven_mod_88_part0.2.2.2.1)⟩
    by_cases hd1 : d ≤ 87
    · exact ⟨44, 87, by omega, hd1, (MinModulusSeven.search_seven_mod_88_part0.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 88 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_88_part0.2.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 7
  · exact ⟨c + 1, 88 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_88_part0.2.2.2.2.2.2.1) c (by omega) h4⟩
  by_cases h5 : c ≤ 11
  · exact ⟨c + 1, 88 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_88_part0.2.2.2.2.2.2.2.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 86
  · exact ⟨c + 1, 88 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_88_part0.2.2.2.2.2.2.2.2) c (by omega) h6⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 88 → r ∣ 88 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 88 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 88 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 37
    · exact ⟨3, 37, by omega, hx0, (MinModulusSeven.search_seven_mod_88_part1.1)⟩
    by_cases hx1 : x ≤ 87
    · exact ⟨38, 87, by omega, hx1, (MinModulusSeven.search_seven_mod_88_part1.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 87
    · exact ⟨5, 87, by omega, hx0, (MinModulusSeven.search_seven_mod_88_part1.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 87
    · exact ⟨9, 87, by omega, hx0, (MinModulusSeven.search_seven_mod_88_part1.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 87
    · exact ⟨12, 87, by omega, hx0, (MinModulusSeven.search_seven_mod_88_part1.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 87
    · exact ⟨23, 87, by omega, hx0, (MinModulusSeven.search_seven_mod_88_part1.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 87
    · exact ⟨45, 87, by omega, hx0, (MinModulusSeven.search_seven_mod_88_part1.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert88

theorem solution (g : Fin 7 → ZMod 88) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 39
    MinModulusSeven.Cert88.hU MinModulusSeven.Cert88.hR g
