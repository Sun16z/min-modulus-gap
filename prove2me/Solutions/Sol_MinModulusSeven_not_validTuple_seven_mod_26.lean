import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert26.P0_c0 : checkUnitRange 26 11 2 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert26.P0_c1 : checkRoot 26 2 3 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert26.P0_c2 : checkRoot 26 13 14 25 = true := by decide +kernel

theorem MinModulusSeven.Cert26.part0 :
    checkUnitRange 26 11 2 24 = true ∧
    checkRoot 26 2 3 25 = true ∧
    checkRoot 26 13 14 25 = true :=
  ⟨MinModulusSeven.Cert26.P0_c0, MinModulusSeven.Cert26.P0_c1, MinModulusSeven.Cert26.P0_c2⟩

namespace MinModulusSeven.Cert26

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 26 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 26 11 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 24
  · exact ⟨c + 1, 26 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert26.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 26 → r ∣ 26 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 26 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 26 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 25
    · exact ⟨3, 25, by omega, hx0, (MinModulusSeven.Cert26.part0.2.1)⟩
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
  · by_cases hx0 : x ≤ 25
    · exact ⟨14, 25, by omega, hx0, (MinModulusSeven.Cert26.part0.2.2)⟩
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

end MinModulusSeven.Cert26

theorem solution (g : Fin 7 → ZMod 26) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 11
    MinModulusSeven.Cert26.hU MinModulusSeven.Cert26.hR g
