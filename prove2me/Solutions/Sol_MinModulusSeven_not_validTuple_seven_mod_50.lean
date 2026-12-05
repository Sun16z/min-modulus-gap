import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert50.P0_c0 : checkUnitRange 50 19 2 48 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert50.P0_c1 : checkRoot 50 2 3 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert50.P0_c2 : checkRoot 50 5 6 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert50.P0_c3 : checkRoot 50 10 11 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert50.P0_c4 : checkRoot 50 25 26 49 = true := by decide +kernel

theorem MinModulusSeven.Cert50.part0 :
    checkUnitRange 50 19 2 48 = true ∧
    checkRoot 50 2 3 49 = true ∧
    checkRoot 50 5 6 49 = true ∧
    checkRoot 50 10 11 49 = true ∧
    checkRoot 50 25 26 49 = true :=
  ⟨MinModulusSeven.Cert50.P0_c0, MinModulusSeven.Cert50.P0_c1, MinModulusSeven.Cert50.P0_c2, MinModulusSeven.Cert50.P0_c3, MinModulusSeven.Cert50.P0_c4⟩

namespace MinModulusSeven.Cert50

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 50 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 50 19 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 48
  · exact ⟨c + 1, 50 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert50.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 50 → r ∣ 50 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 50 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 50 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 49
    · exact ⟨3, 49, by omega, hx0, (MinModulusSeven.Cert50.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 49
    · exact ⟨6, 49, by omega, hx0, (MinModulusSeven.Cert50.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 49
    · exact ⟨11, 49, by omega, hx0, (MinModulusSeven.Cert50.part0.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 49
    · exact ⟨26, 49, by omega, hx0, (MinModulusSeven.Cert50.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert50

theorem solution (g : Fin 7 → ZMod 50) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 19
    MinModulusSeven.Cert50.hU MinModulusSeven.Cert50.hR g
