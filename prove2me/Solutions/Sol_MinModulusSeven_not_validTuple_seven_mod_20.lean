import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert20.P0_c0 : checkUnitRange 20 7 2 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert20.P0_c1 : checkRoot 20 2 3 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert20.P0_c2 : checkRoot 20 4 5 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert20.P0_c3 : checkRoot 20 5 6 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert20.P0_c4 : checkRoot 20 10 11 19 = true := by decide +kernel

theorem MinModulusSeven.Cert20.part0 :
    checkUnitRange 20 7 2 18 = true ∧
    checkRoot 20 2 3 19 = true ∧
    checkRoot 20 4 5 19 = true ∧
    checkRoot 20 5 6 19 = true ∧
    checkRoot 20 10 11 19 = true :=
  ⟨MinModulusSeven.Cert20.P0_c0, MinModulusSeven.Cert20.P0_c1, MinModulusSeven.Cert20.P0_c2, MinModulusSeven.Cert20.P0_c3, MinModulusSeven.Cert20.P0_c4⟩

namespace MinModulusSeven.Cert20

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 20 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 20 7 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 18
  · exact ⟨c + 1, 20 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert20.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 20 → r ∣ 20 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 20 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 20 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 19
    · exact ⟨3, 19, by omega, hx0, (MinModulusSeven.Cert20.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 19
    · exact ⟨5, 19, by omega, hx0, (MinModulusSeven.Cert20.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 19
    · exact ⟨6, 19, by omega, hx0, (MinModulusSeven.Cert20.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 19
    · exact ⟨11, 19, by omega, hx0, (MinModulusSeven.Cert20.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert20

theorem solution (g : Fin 7 → ZMod 20) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 7
    MinModulusSeven.Cert20.hU MinModulusSeven.Cert20.hR g
