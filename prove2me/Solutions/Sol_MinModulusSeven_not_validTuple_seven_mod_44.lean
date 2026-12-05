import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert44.P0_c0 : checkUnitRange 44 19 2 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert44.P0_c1 : checkRoot 44 2 3 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert44.P0_c2 : checkRoot 44 4 5 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert44.P0_c3 : checkRoot 44 11 12 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert44.P0_c4 : checkRoot 44 22 23 43 = true := by decide +kernel

theorem MinModulusSeven.Cert44.part0 :
    checkUnitRange 44 19 2 42 = true ∧
    checkRoot 44 2 3 43 = true ∧
    checkRoot 44 4 5 43 = true ∧
    checkRoot 44 11 12 43 = true ∧
    checkRoot 44 22 23 43 = true :=
  ⟨MinModulusSeven.Cert44.P0_c0, MinModulusSeven.Cert44.P0_c1, MinModulusSeven.Cert44.P0_c2, MinModulusSeven.Cert44.P0_c3, MinModulusSeven.Cert44.P0_c4⟩

namespace MinModulusSeven.Cert44

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 44 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 44 19 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 42
  · exact ⟨c + 1, 44 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert44.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 44 → r ∣ 44 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 44 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 44 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 43
    · exact ⟨3, 43, by omega, hx0, (MinModulusSeven.Cert44.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 43
    · exact ⟨5, 43, by omega, hx0, (MinModulusSeven.Cert44.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 43
    · exact ⟨12, 43, by omega, hx0, (MinModulusSeven.Cert44.part0.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 43
    · exact ⟨23, 43, by omega, hx0, (MinModulusSeven.Cert44.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert44

theorem solution (g : Fin 7 → ZMod 44) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 19
    MinModulusSeven.Cert44.hU MinModulusSeven.Cert44.hR g
