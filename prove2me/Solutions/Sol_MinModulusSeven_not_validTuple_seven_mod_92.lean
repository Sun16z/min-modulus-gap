import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks
import Theorems.Thm_MinModulusSeven_search_seven_mod_92_part0
import Theorems.Thm_MinModulusSeven_search_seven_mod_92_part1

open MinModulusSeven.C7Defs

namespace MinModulusSeven.Cert92

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 92 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 92 43 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 92 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_92_part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨4, 18, by omega, hd0, (MinModulusSeven.search_seven_mod_92_part0.2.1)⟩
    by_cases hd1 : d ≤ 48
    · exact ⟨19, 48, by omega, hd1, (MinModulusSeven.search_seven_mod_92_part0.2.2.1)⟩
    by_cases hd2 : d ≤ 91
    · exact ⟨49, 91, by omega, hd2, (MinModulusSeven.search_seven_mod_92_part0.2.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 28
    · exact ⟨5, 28, by omega, hd0, (MinModulusSeven.search_seven_mod_92_part0.2.2.2.2.1)⟩
    by_cases hd1 : d ≤ 91
    · exact ⟨29, 91, by omega, hd1, (MinModulusSeven.search_seven_mod_92_part0.2.2.2.2.2.1)⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 92 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_92_part0.2.2.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 92 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_92_part0.2.2.2.2.2.2.2) c (by omega) h4⟩
  by_cases h5 : c ≤ 8
  · exact ⟨c + 1, 92 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_92_part1.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 90
  · exact ⟨c + 1, 92 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.search_seven_mod_92_part1.2.1) c (by omega) h6⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 92 → r ∣ 92 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 92 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 92 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 27
    · exact ⟨3, 27, by omega, hx0, (MinModulusSeven.search_seven_mod_92_part1.2.2.1)⟩
    by_cases hx1 : x ≤ 91
    · exact ⟨28, 91, by omega, hx1, (MinModulusSeven.search_seven_mod_92_part1.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 91
    · exact ⟨5, 91, by omega, hx0, (MinModulusSeven.search_seven_mod_92_part1.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 91
    · exact ⟨24, 91, by omega, hx0, (MinModulusSeven.search_seven_mod_92_part1.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 91
    · exact ⟨47, 91, by omega, hx0, (MinModulusSeven.search_seven_mod_92_part1.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert92

theorem solution (g : Fin 7 → ZMod 92) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 43
    MinModulusSeven.Cert92.hU MinModulusSeven.Cert92.hR g
