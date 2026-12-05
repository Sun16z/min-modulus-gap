import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c0 : checkUnitRange 30 7 2 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c1 : checkRoot 30 2 3 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c2 : checkRoot 30 3 4 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c3 : checkRoot 30 5 6 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c4 : checkRoot 30 6 7 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c5 : checkRoot 30 10 11 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert30.P0_c6 : checkRoot 30 15 16 29 = true := by decide +kernel

theorem MinModulusSeven.Cert30.part0 :
    checkUnitRange 30 7 2 28 = true ∧
    checkRoot 30 2 3 29 = true ∧
    checkRoot 30 3 4 29 = true ∧
    checkRoot 30 5 6 29 = true ∧
    checkRoot 30 6 7 29 = true ∧
    checkRoot 30 10 11 29 = true ∧
    checkRoot 30 15 16 29 = true :=
  ⟨MinModulusSeven.Cert30.P0_c0, MinModulusSeven.Cert30.P0_c1, MinModulusSeven.Cert30.P0_c2, MinModulusSeven.Cert30.P0_c3, MinModulusSeven.Cert30.P0_c4, MinModulusSeven.Cert30.P0_c5, MinModulusSeven.Cert30.P0_c6⟩

namespace MinModulusSeven.Cert30

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 30 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 30 7 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 28
  · exact ⟨c + 1, 30 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert30.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 30 → r ∣ 30 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 30 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 30 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 29
    · exact ⟨3, 29, by omega, hx0, (MinModulusSeven.Cert30.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 29
    · exact ⟨4, 29, by omega, hx0, (MinModulusSeven.Cert30.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 29
    · exact ⟨6, 29, by omega, hx0, (MinModulusSeven.Cert30.part0.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 29
    · exact ⟨7, 29, by omega, hx0, (MinModulusSeven.Cert30.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 29
    · exact ⟨11, 29, by omega, hx0, (MinModulusSeven.Cert30.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 29
    · exact ⟨16, 29, by omega, hx0, (MinModulusSeven.Cert30.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert30

theorem solution (g : Fin 7 → ZMod 30) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 7
    MinModulusSeven.Cert30.hU MinModulusSeven.Cert30.hR g
