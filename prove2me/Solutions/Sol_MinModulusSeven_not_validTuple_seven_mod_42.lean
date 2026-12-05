import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c0 : checkUnitRange 42 11 2 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c1 : checkRoot 42 2 3 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c2 : checkRoot 42 3 4 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c3 : checkRoot 42 6 7 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c4 : checkRoot 42 7 8 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c5 : checkRoot 42 14 15 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert42.P0_c6 : checkRoot 42 21 22 41 = true := by decide +kernel

theorem MinModulusSeven.Cert42.part0 :
    checkUnitRange 42 11 2 40 = true ∧
    checkRoot 42 2 3 41 = true ∧
    checkRoot 42 3 4 41 = true ∧
    checkRoot 42 6 7 41 = true ∧
    checkRoot 42 7 8 41 = true ∧
    checkRoot 42 14 15 41 = true ∧
    checkRoot 42 21 22 41 = true :=
  ⟨MinModulusSeven.Cert42.P0_c0, MinModulusSeven.Cert42.P0_c1, MinModulusSeven.Cert42.P0_c2, MinModulusSeven.Cert42.P0_c3, MinModulusSeven.Cert42.P0_c4, MinModulusSeven.Cert42.P0_c5, MinModulusSeven.Cert42.P0_c6⟩

namespace MinModulusSeven.Cert42

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 42 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 42 11 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 40
  · exact ⟨c + 1, 42 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert42.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 42 → r ∣ 42 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 42 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 42 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 41
    · exact ⟨3, 41, by omega, hx0, (MinModulusSeven.Cert42.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 41
    · exact ⟨4, 41, by omega, hx0, (MinModulusSeven.Cert42.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 41
    · exact ⟨7, 41, by omega, hx0, (MinModulusSeven.Cert42.part0.2.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 41
    · exact ⟨8, 41, by omega, hx0, (MinModulusSeven.Cert42.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 41
    · exact ⟨15, 41, by omega, hx0, (MinModulusSeven.Cert42.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 41
    · exact ⟨22, 41, by omega, hx0, (MinModulusSeven.Cert42.part0.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert42

theorem solution (g : Fin 7 → ZMod 42) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 11
    MinModulusSeven.Cert42.hU MinModulusSeven.Cert42.hR g
