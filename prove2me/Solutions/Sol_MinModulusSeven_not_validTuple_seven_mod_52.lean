import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert52.P0_c0 : checkUnitRange 52 23 2 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert52.P0_c1 : checkRoot 52 2 3 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert52.P0_c2 : checkRoot 52 4 5 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert52.P0_c3 : checkRoot 52 13 14 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert52.P0_c4 : checkRoot 52 26 27 51 = true := by decide +kernel

theorem MinModulusSeven.Cert52.part0 :
    checkUnitRange 52 23 2 50 = true ∧
    checkRoot 52 2 3 51 = true ∧
    checkRoot 52 4 5 51 = true ∧
    checkRoot 52 13 14 51 = true ∧
    checkRoot 52 26 27 51 = true :=
  ⟨MinModulusSeven.Cert52.P0_c0, MinModulusSeven.Cert52.P0_c1, MinModulusSeven.Cert52.P0_c2, MinModulusSeven.Cert52.P0_c3, MinModulusSeven.Cert52.P0_c4⟩

namespace MinModulusSeven.Cert52

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 52 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 52 23 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 50
  · exact ⟨c + 1, 52 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert52.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 52 → r ∣ 52 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 52 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 52 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 51
    · exact ⟨3, 51, by omega, hx0, (MinModulusSeven.Cert52.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 51
    · exact ⟨5, 51, by omega, hx0, (MinModulusSeven.Cert52.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 51
    · exact ⟨14, 51, by omega, hx0, (MinModulusSeven.Cert52.part0.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 51
    · exact ⟨27, 51, by omega, hx0, (MinModulusSeven.Cert52.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert52

theorem solution (g : Fin 7 → ZMod 52) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 23
    MinModulusSeven.Cert52.hU MinModulusSeven.Cert52.hR g
