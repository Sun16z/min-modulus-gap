import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c0 : checkUnitRange 76 35 2 3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c1 : checkUnitRange 76 35 4 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c2 : checkUnitRange 76 35 6 74 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c3 : checkRoot 76 2 3 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c4 : checkRoot 76 4 5 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c5 : checkRoot 76 19 20 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert76.P0_c6 : checkRoot 76 38 39 75 = true := by decide +kernel

theorem MinModulusSeven.Cert76.part0 :
    checkUnitRange 76 35 2 3 = true ∧
    checkUnitRange 76 35 4 5 = true ∧
    checkUnitRange 76 35 6 74 = true ∧
    checkRoot 76 2 3 75 = true ∧
    checkRoot 76 4 5 75 = true ∧
    checkRoot 76 19 20 75 = true ∧
    checkRoot 76 38 39 75 = true :=
  ⟨MinModulusSeven.Cert76.P0_c0, MinModulusSeven.Cert76.P0_c1, MinModulusSeven.Cert76.P0_c2, MinModulusSeven.Cert76.P0_c3, MinModulusSeven.Cert76.P0_c4, MinModulusSeven.Cert76.P0_c5, MinModulusSeven.Cert76.P0_c6⟩

namespace MinModulusSeven.Cert76

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 76 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 76 35 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 3
  · exact ⟨c + 1, 76 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert76.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 5
  · exact ⟨c + 1, 76 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert76.part0.2.1) c (by omega) h1⟩
  by_cases h2 : c ≤ 74
  · exact ⟨c + 1, 76 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert76.part0.2.2.1) c (by omega) h2⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 76 → r ∣ 76 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 76 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 76 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 75
    · exact ⟨3, 75, by omega, hx0, (MinModulusSeven.Cert76.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 75
    · exact ⟨5, 75, by omega, hx0, (MinModulusSeven.Cert76.part0.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 75
    · exact ⟨20, 75, by omega, hx0, (MinModulusSeven.Cert76.part0.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 75
    · exact ⟨39, 75, by omega, hx0, (MinModulusSeven.Cert76.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert76

theorem solution (g : Fin 7 → ZMod 76) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 35
    MinModulusSeven.Cert76.hU MinModulusSeven.Cert76.hR g
