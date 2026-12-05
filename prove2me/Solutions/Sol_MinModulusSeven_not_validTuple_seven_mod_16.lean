import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert16.P0_c0 : checkUnitRange 16 7 2 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert16.P0_c1 : checkRoot 16 2 3 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert16.P0_c2 : checkRoot 16 4 5 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert16.P0_c3 : checkRoot 16 8 9 15 = true := by decide +kernel

theorem MinModulusSeven.Cert16.part0 :
    checkUnitRange 16 7 2 14 = true ∧
    checkRoot 16 2 3 15 = true ∧
    checkRoot 16 4 5 15 = true ∧
    checkRoot 16 8 9 15 = true :=
  ⟨MinModulusSeven.Cert16.P0_c0, MinModulusSeven.Cert16.P0_c1, MinModulusSeven.Cert16.P0_c2, MinModulusSeven.Cert16.P0_c3⟩

namespace MinModulusSeven.Cert16

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 16 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 16 7 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 14
  · exact ⟨c + 1, 16 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert16.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 16 → r ∣ 16 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 16 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 16 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 15
    · exact ⟨3, 15, by omega, hx0, (MinModulusSeven.Cert16.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 15
    · exact ⟨5, 15, by omega, hx0, (MinModulusSeven.Cert16.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 15
    · exact ⟨9, 15, by omega, hx0, (MinModulusSeven.Cert16.part0.2.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert16

theorem solution (g : Fin 7 → ZMod 16) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 7
    MinModulusSeven.Cert16.hU MinModulusSeven.Cert16.hR g
