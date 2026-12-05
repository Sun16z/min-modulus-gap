import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c0 : checkUnitRange 60 15 2 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c1 : checkUnitRange 60 15 8 58 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c2 : checkRoot 60 2 3 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c3 : checkRoot 60 3 4 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c4 : checkRoot 60 4 5 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c5 : checkRoot 60 5 6 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c6 : checkRoot 60 6 7 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c7 : checkRoot 60 10 11 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c8 : checkRoot 60 12 13 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c9 : checkRoot 60 15 16 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c10 : checkRoot 60 20 21 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert60.P0_c11 : checkRoot 60 30 31 59 = true := by decide +kernel

theorem MinModulusSeven.Cert60.part0 :
    checkUnitRange 60 15 2 7 = true ∧
    checkUnitRange 60 15 8 58 = true ∧
    checkRoot 60 2 3 59 = true ∧
    checkRoot 60 3 4 59 = true ∧
    checkRoot 60 4 5 59 = true ∧
    checkRoot 60 5 6 59 = true ∧
    checkRoot 60 6 7 59 = true ∧
    checkRoot 60 10 11 59 = true ∧
    checkRoot 60 12 13 59 = true ∧
    checkRoot 60 15 16 59 = true ∧
    checkRoot 60 20 21 59 = true ∧
    checkRoot 60 30 31 59 = true :=
  ⟨MinModulusSeven.Cert60.P0_c0, MinModulusSeven.Cert60.P0_c1, MinModulusSeven.Cert60.P0_c2, MinModulusSeven.Cert60.P0_c3, MinModulusSeven.Cert60.P0_c4, MinModulusSeven.Cert60.P0_c5, MinModulusSeven.Cert60.P0_c6, MinModulusSeven.Cert60.P0_c7, MinModulusSeven.Cert60.P0_c8, MinModulusSeven.Cert60.P0_c9, MinModulusSeven.Cert60.P0_c10, MinModulusSeven.Cert60.P0_c11⟩

namespace MinModulusSeven.Cert60

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 60 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 60 15 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 7
  · exact ⟨c + 1, 60 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert60.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 58
  · exact ⟨c + 1, 60 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert60.part0.2.1) c (by omega) h1⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 60 → r ∣ 60 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 60 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 60 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 59
    · exact ⟨3, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨4, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨5, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨6, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨7, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨11, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨13, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨16, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 59
    · exact ⟨21, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 59
    · exact ⟨31, 59, by omega, hx0, (MinModulusSeven.Cert60.part0.2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert60

theorem solution (g : Fin 7 → ZMod 60) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 15
    MinModulusSeven.Cert60.hU MinModulusSeven.Cert60.hR g
