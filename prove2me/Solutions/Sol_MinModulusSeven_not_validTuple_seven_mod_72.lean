import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c0 : checkUnitRange 72 23 2 3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c1 : checkUnitRange 72 23 4 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c2 : checkUnitRange 72 23 6 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c3 : checkUnitRange 72 23 10 70 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c4 : checkRoot 72 2 3 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c5 : checkRoot 72 3 4 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c6 : checkRoot 72 4 5 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c7 : checkRoot 72 6 7 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c8 : checkRoot 72 8 9 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c9 : checkRoot 72 9 10 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c10 : checkRoot 72 12 13 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c11 : checkRoot 72 18 19 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c12 : checkRoot 72 24 25 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert72.P0_c13 : checkRoot 72 36 37 71 = true := by decide +kernel

theorem MinModulusSeven.Cert72.part0 :
    checkUnitRange 72 23 2 3 = true ∧
    checkUnitRange 72 23 4 5 = true ∧
    checkUnitRange 72 23 6 9 = true ∧
    checkUnitRange 72 23 10 70 = true ∧
    checkRoot 72 2 3 71 = true ∧
    checkRoot 72 3 4 71 = true ∧
    checkRoot 72 4 5 71 = true ∧
    checkRoot 72 6 7 71 = true ∧
    checkRoot 72 8 9 71 = true ∧
    checkRoot 72 9 10 71 = true ∧
    checkRoot 72 12 13 71 = true ∧
    checkRoot 72 18 19 71 = true ∧
    checkRoot 72 24 25 71 = true ∧
    checkRoot 72 36 37 71 = true :=
  ⟨MinModulusSeven.Cert72.P0_c0, MinModulusSeven.Cert72.P0_c1, MinModulusSeven.Cert72.P0_c2, MinModulusSeven.Cert72.P0_c3, MinModulusSeven.Cert72.P0_c4, MinModulusSeven.Cert72.P0_c5, MinModulusSeven.Cert72.P0_c6, MinModulusSeven.Cert72.P0_c7, MinModulusSeven.Cert72.P0_c8, MinModulusSeven.Cert72.P0_c9, MinModulusSeven.Cert72.P0_c10, MinModulusSeven.Cert72.P0_c11, MinModulusSeven.Cert72.P0_c12, MinModulusSeven.Cert72.P0_c13⟩

namespace MinModulusSeven.Cert72

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 72 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 72 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 3
  · exact ⟨c + 1, 72 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert72.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 5
  · exact ⟨c + 1, 72 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert72.part0.2.1) c (by omega) h1⟩
  by_cases h2 : c ≤ 9
  · exact ⟨c + 1, 72 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert72.part0.2.2.1) c (by omega) h2⟩
  by_cases h3 : c ≤ 70
  · exact ⟨c + 1, 72 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert72.part0.2.2.2.1) c (by omega) h3⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 72 → r ∣ 72 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 72 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 72 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 71
    · exact ⟨3, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨4, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨5, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨7, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨9, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨10, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨13, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨19, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 71
    · exact ⟨25, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 71
    · exact ⟨37, 71, by omega, hx0, (MinModulusSeven.Cert72.part0.2.2.2.2.2.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert72

theorem solution (g : Fin 7 → ZMod 72) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert72.hU MinModulusSeven.Cert72.hR g
