import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c0 : checkUnitRange 54 17 2 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c1 : checkRoot 54 2 3 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c2 : checkRoot 54 3 4 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c3 : checkRoot 54 6 7 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c4 : checkRoot 54 9 10 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c5 : checkRoot 54 18 19 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert54.P0_c6 : checkRoot 54 27 28 53 = true := by decide +kernel

theorem MinModulusSeven.Cert54.part0 :
    checkUnitRange 54 17 2 52 = true ∧
    checkRoot 54 2 3 53 = true ∧
    checkRoot 54 3 4 53 = true ∧
    checkRoot 54 6 7 53 = true ∧
    checkRoot 54 9 10 53 = true ∧
    checkRoot 54 18 19 53 = true ∧
    checkRoot 54 27 28 53 = true :=
  ⟨MinModulusSeven.Cert54.P0_c0, MinModulusSeven.Cert54.P0_c1, MinModulusSeven.Cert54.P0_c2, MinModulusSeven.Cert54.P0_c3, MinModulusSeven.Cert54.P0_c4, MinModulusSeven.Cert54.P0_c5, MinModulusSeven.Cert54.P0_c6⟩

namespace MinModulusSeven.Cert54

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 54 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 54 17 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 52
  · exact ⟨c + 1, 54 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert54.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 54 → r ∣ 54 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 54 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 54 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 53
    · exact ⟨3, 53, by omega, hx0, (MinModulusSeven.Cert54.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 53
    · exact ⟨4, 53, by omega, hx0, (MinModulusSeven.Cert54.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 53
    · exact ⟨7, 53, by omega, hx0, (MinModulusSeven.Cert54.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 53
    · exact ⟨10, 53, by omega, hx0, (MinModulusSeven.Cert54.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 53
    · exact ⟨19, 53, by omega, hx0, (MinModulusSeven.Cert54.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 53
    · exact ⟨28, 53, by omega, hx0, (MinModulusSeven.Cert54.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert54

theorem solution (g : Fin 7 → ZMod 54) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 17
    MinModulusSeven.Cert54.hU MinModulusSeven.Cert54.hR g
