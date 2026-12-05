import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert68.P0_c0 : checkUnitRange 68 31 2 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert68.P0_c1 : checkUnitRange 68 31 6 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert68.P0_c2 : checkRoot 68 2 3 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert68.P0_c3 : checkRoot 68 4 5 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert68.P0_c4 : checkRoot 68 17 18 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert68.P0_c5 : checkRoot 68 34 35 67 = true := by decide +kernel

theorem MinModulusSeven.Cert68.part0 :
    checkUnitRange 68 31 2 5 = true ∧
    checkUnitRange 68 31 6 66 = true ∧
    checkRoot 68 2 3 67 = true ∧
    checkRoot 68 4 5 67 = true ∧
    checkRoot 68 17 18 67 = true ∧
    checkRoot 68 34 35 67 = true :=
  ⟨MinModulusSeven.Cert68.P0_c0, MinModulusSeven.Cert68.P0_c1, MinModulusSeven.Cert68.P0_c2, MinModulusSeven.Cert68.P0_c3, MinModulusSeven.Cert68.P0_c4, MinModulusSeven.Cert68.P0_c5⟩

namespace MinModulusSeven.Cert68

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 68 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 68 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 5
  · exact ⟨c + 1, 68 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert68.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 66
  · exact ⟨c + 1, 68 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert68.part0.2.1) c (by omega) h1⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 68 → r ∣ 68 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 68 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 68 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 67
    · exact ⟨3, 67, by omega, hx0, (MinModulusSeven.Cert68.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 67
    · exact ⟨5, 67, by omega, hx0, (MinModulusSeven.Cert68.part0.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 67
    · exact ⟨18, 67, by omega, hx0, (MinModulusSeven.Cert68.part0.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 67
    · exact ⟨35, 67, by omega, hx0, (MinModulusSeven.Cert68.part0.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert68

theorem solution (g : Fin 7 → ZMod 68) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 31
    MinModulusSeven.Cert68.hU MinModulusSeven.Cert68.hR g
