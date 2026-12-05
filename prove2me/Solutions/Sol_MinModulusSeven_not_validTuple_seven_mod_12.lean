import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert12.P0_c0 : checkUnitRange 12 3 2 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert12.P0_c1 : checkRoot 12 2 3 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert12.P0_c2 : checkRoot 12 3 4 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert12.P0_c3 : checkRoot 12 4 5 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert12.P0_c4 : checkRoot 12 6 7 11 = true := by decide +kernel

theorem MinModulusSeven.Cert12.part0 :
    checkUnitRange 12 3 2 10 = true ∧
    checkRoot 12 2 3 11 = true ∧
    checkRoot 12 3 4 11 = true ∧
    checkRoot 12 4 5 11 = true ∧
    checkRoot 12 6 7 11 = true :=
  ⟨MinModulusSeven.Cert12.P0_c0, MinModulusSeven.Cert12.P0_c1, MinModulusSeven.Cert12.P0_c2, MinModulusSeven.Cert12.P0_c3, MinModulusSeven.Cert12.P0_c4⟩

namespace MinModulusSeven.Cert12

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 12 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 12 3 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 10
  · exact ⟨c + 1, 12 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert12.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 12 → r ∣ 12 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 12 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 12 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 11
    · exact ⟨3, 11, by omega, hx0, (MinModulusSeven.Cert12.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 11
    · exact ⟨4, 11, by omega, hx0, (MinModulusSeven.Cert12.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 11
    · exact ⟨5, 11, by omega, hx0, (MinModulusSeven.Cert12.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 11
    · exact ⟨7, 11, by omega, hx0, (MinModulusSeven.Cert12.part0.2.2.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert12

theorem solution (g : Fin 7 → ZMod 12) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 3
    MinModulusSeven.Cert12.hU MinModulusSeven.Cert12.hR g
