import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c0 : checkUnitRange 24 7 2 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c1 : checkRoot 24 2 3 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c2 : checkRoot 24 3 4 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c3 : checkRoot 24 4 5 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c4 : checkRoot 24 6 7 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c5 : checkRoot 24 8 9 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert24.P0_c6 : checkRoot 24 12 13 23 = true := by decide +kernel

theorem MinModulusSeven.Cert24.part0 :
    checkUnitRange 24 7 2 22 = true ∧
    checkRoot 24 2 3 23 = true ∧
    checkRoot 24 3 4 23 = true ∧
    checkRoot 24 4 5 23 = true ∧
    checkRoot 24 6 7 23 = true ∧
    checkRoot 24 8 9 23 = true ∧
    checkRoot 24 12 13 23 = true :=
  ⟨MinModulusSeven.Cert24.P0_c0, MinModulusSeven.Cert24.P0_c1, MinModulusSeven.Cert24.P0_c2, MinModulusSeven.Cert24.P0_c3, MinModulusSeven.Cert24.P0_c4, MinModulusSeven.Cert24.P0_c5, MinModulusSeven.Cert24.P0_c6⟩

namespace MinModulusSeven.Cert24

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 24 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 24 7 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 22
  · exact ⟨c + 1, 24 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert24.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 24 → r ∣ 24 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 24 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 24 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 23
    · exact ⟨3, 23, by omega, hx0, (MinModulusSeven.Cert24.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 23
    · exact ⟨4, 23, by omega, hx0, (MinModulusSeven.Cert24.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 23
    · exact ⟨5, 23, by omega, hx0, (MinModulusSeven.Cert24.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 23
    · exact ⟨7, 23, by omega, hx0, (MinModulusSeven.Cert24.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 23
    · exact ⟨9, 23, by omega, hx0, (MinModulusSeven.Cert24.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 23
    · exact ⟨13, 23, by omega, hx0, (MinModulusSeven.Cert24.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert24

theorem solution (g : Fin 7 → ZMod 24) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 7
    MinModulusSeven.Cert24.hU MinModulusSeven.Cert24.hR g
