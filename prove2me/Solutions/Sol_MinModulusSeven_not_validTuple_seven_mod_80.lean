import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c0 : checkUnitRange 80 31 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c1 : checkUnit 80 31 3 4 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c2 : checkUnit 80 31 3 46 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c3 : checkUnitRange 80 31 4 4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c4 : checkUnitRange 80 31 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c5 : checkUnitRange 80 31 6 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c6 : checkUnitRange 80 31 9 78 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c7 : checkRoot 80 2 3 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c8 : checkRoot 80 4 5 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c9 : checkRoot 80 5 6 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c10 : checkRoot 80 8 9 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c11 : checkRoot 80 10 11 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c12 : checkRoot 80 16 17 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c13 : checkRoot 80 20 21 79 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert80.P0_c14 : checkRoot 80 40 41 79 = true := by decide +kernel

theorem MinModulusSeven.Cert80.part0 :
    checkUnitRange 80 31 2 2 = true ∧
    checkUnit 80 31 3 4 45 = true ∧
    checkUnit 80 31 3 46 79 = true ∧
    checkUnitRange 80 31 4 4 = true ∧
    checkUnitRange 80 31 5 5 = true ∧
    checkUnitRange 80 31 6 8 = true ∧
    checkUnitRange 80 31 9 78 = true ∧
    checkRoot 80 2 3 79 = true ∧
    checkRoot 80 4 5 79 = true ∧
    checkRoot 80 5 6 79 = true ∧
    checkRoot 80 8 9 79 = true ∧
    checkRoot 80 10 11 79 = true ∧
    checkRoot 80 16 17 79 = true ∧
    checkRoot 80 20 21 79 = true ∧
    checkRoot 80 40 41 79 = true :=
  ⟨MinModulusSeven.Cert80.P0_c0, MinModulusSeven.Cert80.P0_c1, MinModulusSeven.Cert80.P0_c2, MinModulusSeven.Cert80.P0_c3, MinModulusSeven.Cert80.P0_c4, MinModulusSeven.Cert80.P0_c5, MinModulusSeven.Cert80.P0_c6, MinModulusSeven.Cert80.P0_c7, MinModulusSeven.Cert80.P0_c8, MinModulusSeven.Cert80.P0_c9, MinModulusSeven.Cert80.P0_c10, MinModulusSeven.Cert80.P0_c11, MinModulusSeven.Cert80.P0_c12, MinModulusSeven.Cert80.P0_c13, MinModulusSeven.Cert80.P0_c14⟩

namespace MinModulusSeven.Cert80

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 80 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 80 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 80 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert80.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨4, 45, by omega, hd0, (MinModulusSeven.Cert80.part0.2.1)⟩
    by_cases hd1 : d ≤ 79
    · exact ⟨46, 79, by omega, hd1, (MinModulusSeven.Cert80.part0.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · exact ⟨c + 1, 80 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert80.part0.2.2.2.1) c (by omega) h2⟩
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 80 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert80.part0.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 8
  · exact ⟨c + 1, 80 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert80.part0.2.2.2.2.2.1) c (by omega) h4⟩
  by_cases h5 : c ≤ 78
  · exact ⟨c + 1, 80 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.1) c (by omega) h5⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 80 → r ∣ 80 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 80 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 80 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 79
    · exact ⟨3, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 79
    · exact ⟨5, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 79
    · exact ⟨6, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 79
    · exact ⟨9, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 79
    · exact ⟨11, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 79
    · exact ⟨17, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 79
    · exact ⟨21, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 79
    · exact ⟨41, 79, by omega, hx0, (MinModulusSeven.Cert80.part0.2.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert80

theorem solution (g : Fin 7 → ZMod 80) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 31
    MinModulusSeven.Cert80.hU MinModulusSeven.Cert80.hR g
