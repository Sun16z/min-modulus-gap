import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert22.P0_c0 : checkUnitRange 22 9 2 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert22.P0_c1 : checkRoot 22 2 3 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert22.P0_c2 : checkRoot 22 11 12 21 = true := by decide +kernel

theorem MinModulusSeven.Cert22.part0 :
    checkUnitRange 22 9 2 20 = true ∧
    checkRoot 22 2 3 21 = true ∧
    checkRoot 22 11 12 21 = true :=
  ⟨MinModulusSeven.Cert22.P0_c0, MinModulusSeven.Cert22.P0_c1, MinModulusSeven.Cert22.P0_c2⟩

namespace MinModulusSeven.Cert22

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 22 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 22 9 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 20
  · exact ⟨c + 1, 22 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert22.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 22 → r ∣ 22 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 22 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 22 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 21
    · exact ⟨3, 21, by omega, hx0, (MinModulusSeven.Cert22.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 21
    · exact ⟨12, 21, by omega, hx0, (MinModulusSeven.Cert22.part0.2.2)⟩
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

end MinModulusSeven.Cert22

theorem solution (g : Fin 7 → ZMod 22) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 9
    MinModulusSeven.Cert22.hU MinModulusSeven.Cert22.hR g
