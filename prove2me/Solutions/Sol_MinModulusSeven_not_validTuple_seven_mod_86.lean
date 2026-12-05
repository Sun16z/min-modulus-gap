import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c0 : checkUnitRange 86 41 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c1 : checkUnit 86 41 3 4 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c2 : checkUnit 86 41 3 27 85 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c3 : checkUnitRange 86 41 4 4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c4 : checkUnitRange 86 41 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c5 : checkUnitRange 86 41 6 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c6 : checkUnitRange 86 41 9 84 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c7 : checkRoot 86 2 3 85 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert86.P0_c8 : checkRoot 86 43 44 85 = true := by decide +kernel

theorem MinModulusSeven.Cert86.part0 :
    checkUnitRange 86 41 2 2 = true ∧
    checkUnit 86 41 3 4 26 = true ∧
    checkUnit 86 41 3 27 85 = true ∧
    checkUnitRange 86 41 4 4 = true ∧
    checkUnitRange 86 41 5 5 = true ∧
    checkUnitRange 86 41 6 8 = true ∧
    checkUnitRange 86 41 9 84 = true ∧
    checkRoot 86 2 3 85 = true ∧
    checkRoot 86 43 44 85 = true :=
  ⟨MinModulusSeven.Cert86.P0_c0, MinModulusSeven.Cert86.P0_c1, MinModulusSeven.Cert86.P0_c2, MinModulusSeven.Cert86.P0_c3, MinModulusSeven.Cert86.P0_c4, MinModulusSeven.Cert86.P0_c5, MinModulusSeven.Cert86.P0_c6, MinModulusSeven.Cert86.P0_c7, MinModulusSeven.Cert86.P0_c8⟩

namespace MinModulusSeven.Cert86

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 86 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 86 41 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 86 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert86.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨4, 26, by omega, hd0, (MinModulusSeven.Cert86.part0.2.1)⟩
    by_cases hd1 : d ≤ 85
    · exact ⟨27, 85, by omega, hd1, (MinModulusSeven.Cert86.part0.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · exact ⟨c + 1, 86 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert86.part0.2.2.2.1) c (by omega) h2⟩
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 86 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert86.part0.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 8
  · exact ⟨c + 1, 86 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert86.part0.2.2.2.2.2.1) c (by omega) h4⟩
  by_cases h5 : c ≤ 84
  · exact ⟨c + 1, 86 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert86.part0.2.2.2.2.2.2.1) c (by omega) h5⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 86 → r ∣ 86 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 86 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 86 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 85
    · exact ⟨3, 85, by omega, hx0, (MinModulusSeven.Cert86.part0.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 85
    · exact ⟨44, 85, by omega, hx0, (MinModulusSeven.Cert86.part0.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert86

theorem solution (g : Fin 7 → ZMod 86) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 41
    MinModulusSeven.Cert86.hU MinModulusSeven.Cert86.hR g
