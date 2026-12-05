import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c0 : checkUnitRange 66 19 2 4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c1 : checkUnitRange 66 19 5 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c2 : checkUnitRange 66 19 16 64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c3 : checkRoot 66 2 3 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c4 : checkRoot 66 3 4 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c5 : checkRoot 66 6 7 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c6 : checkRoot 66 11 12 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c7 : checkRoot 66 22 23 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert66.P0_c8 : checkRoot 66 33 34 65 = true := by decide +kernel

theorem MinModulusSeven.Cert66.part0 :
    checkUnitRange 66 19 2 4 = true ∧
    checkUnitRange 66 19 5 15 = true ∧
    checkUnitRange 66 19 16 64 = true ∧
    checkRoot 66 2 3 65 = true ∧
    checkRoot 66 3 4 65 = true ∧
    checkRoot 66 6 7 65 = true ∧
    checkRoot 66 11 12 65 = true ∧
    checkRoot 66 22 23 65 = true ∧
    checkRoot 66 33 34 65 = true :=
  ⟨MinModulusSeven.Cert66.P0_c0, MinModulusSeven.Cert66.P0_c1, MinModulusSeven.Cert66.P0_c2, MinModulusSeven.Cert66.P0_c3, MinModulusSeven.Cert66.P0_c4, MinModulusSeven.Cert66.P0_c5, MinModulusSeven.Cert66.P0_c6, MinModulusSeven.Cert66.P0_c7, MinModulusSeven.Cert66.P0_c8⟩

namespace MinModulusSeven.Cert66

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 66 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 66 19 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 4
  · exact ⟨c + 1, 66 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert66.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 15
  · exact ⟨c + 1, 66 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert66.part0.2.1) c (by omega) h1⟩
  by_cases h2 : c ≤ 64
  · exact ⟨c + 1, 66 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert66.part0.2.2.1) c (by omega) h2⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 66 → r ∣ 66 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 66 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 66 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 65
    · exact ⟨3, 65, by omega, hx0, (MinModulusSeven.Cert66.part0.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 65
    · exact ⟨4, 65, by omega, hx0, (MinModulusSeven.Cert66.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 65
    · exact ⟨7, 65, by omega, hx0, (MinModulusSeven.Cert66.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 65
    · exact ⟨12, 65, by omega, hx0, (MinModulusSeven.Cert66.part0.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 65
    · exact ⟨23, 65, by omega, hx0, (MinModulusSeven.Cert66.part0.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 65
    · exact ⟨34, 65, by omega, hx0, (MinModulusSeven.Cert66.part0.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert66

theorem solution (g : Fin 7 → ZMod 66) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 19
    MinModulusSeven.Cert66.hU MinModulusSeven.Cert66.hR g
