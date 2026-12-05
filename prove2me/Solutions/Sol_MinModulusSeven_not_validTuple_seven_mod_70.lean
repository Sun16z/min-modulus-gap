import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c0 : checkUnitRange 70 23 2 4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c1 : checkUnitRange 70 23 5 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c2 : checkUnitRange 70 23 10 68 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c3 : checkRoot 70 2 3 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c4 : checkRoot 70 5 6 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c5 : checkRoot 70 7 8 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c6 : checkRoot 70 10 11 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c7 : checkRoot 70 14 15 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert70.P0_c8 : checkRoot 70 35 36 69 = true := by decide +kernel

theorem MinModulusSeven.Cert70.part0 :
    checkUnitRange 70 23 2 4 = true ∧
    checkUnitRange 70 23 5 9 = true ∧
    checkUnitRange 70 23 10 68 = true ∧
    checkRoot 70 2 3 69 = true ∧
    checkRoot 70 5 6 69 = true ∧
    checkRoot 70 7 8 69 = true ∧
    checkRoot 70 10 11 69 = true ∧
    checkRoot 70 14 15 69 = true ∧
    checkRoot 70 35 36 69 = true :=
  ⟨MinModulusSeven.Cert70.P0_c0, MinModulusSeven.Cert70.P0_c1, MinModulusSeven.Cert70.P0_c2, MinModulusSeven.Cert70.P0_c3, MinModulusSeven.Cert70.P0_c4, MinModulusSeven.Cert70.P0_c5, MinModulusSeven.Cert70.P0_c6, MinModulusSeven.Cert70.P0_c7, MinModulusSeven.Cert70.P0_c8⟩

namespace MinModulusSeven.Cert70

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 70 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 70 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 4
  · exact ⟨c + 1, 70 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert70.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 9
  · exact ⟨c + 1, 70 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert70.part0.2.1) c (by omega) h1⟩
  by_cases h2 : c ≤ 68
  · exact ⟨c + 1, 70 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert70.part0.2.2.1) c (by omega) h2⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 70 → r ∣ 70 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 70 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 70 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 69
    · exact ⟨3, 69, by omega, hx0, (MinModulusSeven.Cert70.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 69
    · exact ⟨6, 69, by omega, hx0, (MinModulusSeven.Cert70.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 69
    · exact ⟨8, 69, by omega, hx0, (MinModulusSeven.Cert70.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 69
    · exact ⟨11, 69, by omega, hx0, (MinModulusSeven.Cert70.part0.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 69
    · exact ⟨15, 69, by omega, hx0, (MinModulusSeven.Cert70.part0.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 69
    · exact ⟨36, 69, by omega, hx0, (MinModulusSeven.Cert70.part0.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert70

theorem solution (g : Fin 7 → ZMod 70) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert70.hU MinModulusSeven.Cert70.hR g
