import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c0 : checkUnitRange 56 23 2 54 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c1 : checkRoot 56 2 3 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c2 : checkRoot 56 4 5 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c3 : checkRoot 56 7 8 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c4 : checkRoot 56 8 9 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c5 : checkRoot 56 14 15 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert56.P0_c6 : checkRoot 56 28 29 55 = true := by decide +kernel

theorem MinModulusSeven.Cert56.part0 :
    checkUnitRange 56 23 2 54 = true ∧
    checkRoot 56 2 3 55 = true ∧
    checkRoot 56 4 5 55 = true ∧
    checkRoot 56 7 8 55 = true ∧
    checkRoot 56 8 9 55 = true ∧
    checkRoot 56 14 15 55 = true ∧
    checkRoot 56 28 29 55 = true :=
  ⟨MinModulusSeven.Cert56.P0_c0, MinModulusSeven.Cert56.P0_c1, MinModulusSeven.Cert56.P0_c2, MinModulusSeven.Cert56.P0_c3, MinModulusSeven.Cert56.P0_c4, MinModulusSeven.Cert56.P0_c5, MinModulusSeven.Cert56.P0_c6⟩

namespace MinModulusSeven.Cert56

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 56 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 56 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 54
  · exact ⟨c + 1, 56 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert56.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 56 → r ∣ 56 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 56 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 56 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 55
    · exact ⟨3, 55, by omega, hx0, (MinModulusSeven.Cert56.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 55
    · exact ⟨5, 55, by omega, hx0, (MinModulusSeven.Cert56.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 55
    · exact ⟨8, 55, by omega, hx0, (MinModulusSeven.Cert56.part0.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 55
    · exact ⟨9, 55, by omega, hx0, (MinModulusSeven.Cert56.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 55
    · exact ⟨15, 55, by omega, hx0, (MinModulusSeven.Cert56.part0.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 55
    · exact ⟨29, 55, by omega, hx0, (MinModulusSeven.Cert56.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert56

theorem solution (g : Fin 7 → ZMod 56) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert56.hU MinModulusSeven.Cert56.hR g
