import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c0 : checkUnitRange 36 11 2 34 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c1 : checkRoot 36 2 3 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c2 : checkRoot 36 3 4 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c3 : checkRoot 36 4 5 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c4 : checkRoot 36 6 7 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c5 : checkRoot 36 9 10 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c6 : checkRoot 36 12 13 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert36.P0_c7 : checkRoot 36 18 19 35 = true := by decide +kernel

theorem MinModulusSeven.Cert36.part0 :
    checkUnitRange 36 11 2 34 = true ∧
    checkRoot 36 2 3 35 = true ∧
    checkRoot 36 3 4 35 = true ∧
    checkRoot 36 4 5 35 = true ∧
    checkRoot 36 6 7 35 = true ∧
    checkRoot 36 9 10 35 = true ∧
    checkRoot 36 12 13 35 = true ∧
    checkRoot 36 18 19 35 = true :=
  ⟨MinModulusSeven.Cert36.P0_c0, MinModulusSeven.Cert36.P0_c1, MinModulusSeven.Cert36.P0_c2, MinModulusSeven.Cert36.P0_c3, MinModulusSeven.Cert36.P0_c4, MinModulusSeven.Cert36.P0_c5, MinModulusSeven.Cert36.P0_c6, MinModulusSeven.Cert36.P0_c7⟩

namespace MinModulusSeven.Cert36

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 36 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 36 11 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 34
  · exact ⟨c + 1, 36 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert36.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 36 → r ∣ 36 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 36 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 36 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 35
    · exact ⟨3, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 35
    · exact ⟨4, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 35
    · exact ⟨5, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 35
    · exact ⟨7, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 35
    · exact ⟨10, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 35
    · exact ⟨13, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 35
    · exact ⟨19, 35, by omega, hx0, (MinModulusSeven.Cert36.part0.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert36

theorem solution (g : Fin 7 → ZMod 36) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 11
    MinModulusSeven.Cert36.hU MinModulusSeven.Cert36.hR g
