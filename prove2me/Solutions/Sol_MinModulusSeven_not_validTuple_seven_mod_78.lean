import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c0 : checkUnitRange 78 23 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c1 : checkUnit 78 23 3 4 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c2 : checkUnit 78 23 3 56 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c3 : checkUnitRange 78 23 4 4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c4 : checkUnitRange 78 23 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c5 : checkUnitRange 78 23 6 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c6 : checkUnitRange 78 23 9 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c7 : checkUnitRange 78 23 17 76 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c8 : checkRoot 78 2 3 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c9 : checkRoot 78 3 4 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c10 : checkRoot 78 6 7 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c11 : checkRoot 78 13 14 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c12 : checkRoot 78 26 27 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert78.P0_c13 : checkRoot 78 39 40 77 = true := by decide +kernel

theorem MinModulusSeven.Cert78.part0 :
    checkUnitRange 78 23 2 2 = true ∧
    checkUnit 78 23 3 4 55 = true ∧
    checkUnit 78 23 3 56 77 = true ∧
    checkUnitRange 78 23 4 4 = true ∧
    checkUnitRange 78 23 5 5 = true ∧
    checkUnitRange 78 23 6 8 = true ∧
    checkUnitRange 78 23 9 16 = true ∧
    checkUnitRange 78 23 17 76 = true ∧
    checkRoot 78 2 3 77 = true ∧
    checkRoot 78 3 4 77 = true ∧
    checkRoot 78 6 7 77 = true ∧
    checkRoot 78 13 14 77 = true ∧
    checkRoot 78 26 27 77 = true ∧
    checkRoot 78 39 40 77 = true :=
  ⟨MinModulusSeven.Cert78.P0_c0, MinModulusSeven.Cert78.P0_c1, MinModulusSeven.Cert78.P0_c2, MinModulusSeven.Cert78.P0_c3, MinModulusSeven.Cert78.P0_c4, MinModulusSeven.Cert78.P0_c5, MinModulusSeven.Cert78.P0_c6, MinModulusSeven.Cert78.P0_c7, MinModulusSeven.Cert78.P0_c8, MinModulusSeven.Cert78.P0_c9, MinModulusSeven.Cert78.P0_c10, MinModulusSeven.Cert78.P0_c11, MinModulusSeven.Cert78.P0_c12, MinModulusSeven.Cert78.P0_c13⟩

namespace MinModulusSeven.Cert78

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 78 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 78 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 78 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert78.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 55
    · exact ⟨4, 55, by omega, hd0, (MinModulusSeven.Cert78.part0.2.1)⟩
    by_cases hd1 : d ≤ 77
    · exact ⟨56, 77, by omega, hd1, (MinModulusSeven.Cert78.part0.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · exact ⟨c + 1, 78 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert78.part0.2.2.2.1) c (by omega) h2⟩
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 78 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert78.part0.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 8
  · exact ⟨c + 1, 78 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert78.part0.2.2.2.2.2.1) c (by omega) h4⟩
  by_cases h5 : c ≤ 16
  · exact ⟨c + 1, 78 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.1) c (by omega) h5⟩
  by_cases h6 : c ≤ 76
  · exact ⟨c + 1, 78 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.1) c (by omega) h6⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 78 → r ∣ 78 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 78 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 78 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 77
    · exact ⟨3, 77, by omega, hx0, (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 77
    · exact ⟨4, 77, by omega, hx0, (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 77
    · exact ⟨7, 77, by omega, hx0, (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 77
    · exact ⟨14, 77, by omega, hx0, (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 77
    · exact ⟨27, 77, by omega, hx0, (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 77
    · exact ⟨40, 77, by omega, hx0, (MinModulusSeven.Cert78.part0.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert78

theorem solution (g : Fin 7 → ZMod 78) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert78.hU MinModulusSeven.Cert78.hR g
