import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c0 : checkUnitRange 40 15 2 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c1 : checkRoot 40 2 3 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c2 : checkRoot 40 4 5 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c3 : checkRoot 40 5 6 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c4 : checkRoot 40 8 9 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c5 : checkRoot 40 10 11 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert40.P0_c6 : checkRoot 40 20 21 39 = true := by decide +kernel

theorem MinModulusSeven.Cert40.part0 :
    checkUnitRange 40 15 2 38 = true ∧
    checkRoot 40 2 3 39 = true ∧
    checkRoot 40 4 5 39 = true ∧
    checkRoot 40 5 6 39 = true ∧
    checkRoot 40 8 9 39 = true ∧
    checkRoot 40 10 11 39 = true ∧
    checkRoot 40 20 21 39 = true :=
  ⟨MinModulusSeven.Cert40.P0_c0, MinModulusSeven.Cert40.P0_c1, MinModulusSeven.Cert40.P0_c2, MinModulusSeven.Cert40.P0_c3, MinModulusSeven.Cert40.P0_c4, MinModulusSeven.Cert40.P0_c5, MinModulusSeven.Cert40.P0_c6⟩

namespace MinModulusSeven.Cert40

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 40 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 40 15 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 38
  · exact ⟨c + 1, 40 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert40.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 40 → r ∣ 40 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 40 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 40 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 39
    · exact ⟨3, 39, by omega, hx0, (MinModulusSeven.Cert40.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 39
    · exact ⟨5, 39, by omega, hx0, (MinModulusSeven.Cert40.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 39
    · exact ⟨6, 39, by omega, hx0, (MinModulusSeven.Cert40.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 39
    · exact ⟨9, 39, by omega, hx0, (MinModulusSeven.Cert40.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 39
    · exact ⟨11, 39, by omega, hx0, (MinModulusSeven.Cert40.part0.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 39
    · exact ⟨21, 39, by omega, hx0, (MinModulusSeven.Cert40.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert40

theorem solution (g : Fin 7 → ZMod 40) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 15
    MinModulusSeven.Cert40.hU MinModulusSeven.Cert40.hR g
