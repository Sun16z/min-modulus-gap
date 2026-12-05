import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert74.P0_c0 : checkUnitRange 74 35 2 3 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert74.P0_c1 : checkUnitRange 74 35 4 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert74.P0_c2 : checkUnitRange 74 35 7 72 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert74.P0_c3 : checkRoot 74 2 3 73 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert74.P0_c4 : checkRoot 74 37 38 73 = true := by decide +kernel

theorem MinModulusSeven.Cert74.part0 :
    checkUnitRange 74 35 2 3 = true ∧
    checkUnitRange 74 35 4 6 = true ∧
    checkUnitRange 74 35 7 72 = true ∧
    checkRoot 74 2 3 73 = true ∧
    checkRoot 74 37 38 73 = true :=
  ⟨MinModulusSeven.Cert74.P0_c0, MinModulusSeven.Cert74.P0_c1, MinModulusSeven.Cert74.P0_c2, MinModulusSeven.Cert74.P0_c3, MinModulusSeven.Cert74.P0_c4⟩

namespace MinModulusSeven.Cert74

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 74 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 74 35 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 3
  · exact ⟨c + 1, 74 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert74.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 6
  · exact ⟨c + 1, 74 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert74.part0.2.1) c (by omega) h1⟩
  by_cases h2 : c ≤ 72
  · exact ⟨c + 1, 74 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert74.part0.2.2.1) c (by omega) h2⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 74 → r ∣ 74 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 74 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 74 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 73
    · exact ⟨3, 73, by omega, hx0, (MinModulusSeven.Cert74.part0.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 73
    · exact ⟨38, 73, by omega, hx0, (MinModulusSeven.Cert74.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert74

theorem solution (g : Fin 7 → ZMod 74) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 35
    MinModulusSeven.Cert74.hU MinModulusSeven.Cert74.hR g
