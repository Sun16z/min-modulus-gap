import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert18.P0_c0 : checkUnitRange 18 5 2 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert18.P0_c1 : checkRoot 18 2 3 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert18.P0_c2 : checkRoot 18 3 4 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert18.P0_c3 : checkRoot 18 6 7 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert18.P0_c4 : checkRoot 18 9 10 17 = true := by decide +kernel

theorem MinModulusSeven.Cert18.part0 :
    checkUnitRange 18 5 2 16 = true ∧
    checkRoot 18 2 3 17 = true ∧
    checkRoot 18 3 4 17 = true ∧
    checkRoot 18 6 7 17 = true ∧
    checkRoot 18 9 10 17 = true :=
  ⟨MinModulusSeven.Cert18.P0_c0, MinModulusSeven.Cert18.P0_c1, MinModulusSeven.Cert18.P0_c2, MinModulusSeven.Cert18.P0_c3, MinModulusSeven.Cert18.P0_c4⟩

namespace MinModulusSeven.Cert18

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 18 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 18 5 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 16
  · exact ⟨c + 1, 18 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert18.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 18 → r ∣ 18 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 18 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 18 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 17
    · exact ⟨3, 17, by omega, hx0, (MinModulusSeven.Cert18.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 17
    · exact ⟨4, 17, by omega, hx0, (MinModulusSeven.Cert18.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 17
    · exact ⟨7, 17, by omega, hx0, (MinModulusSeven.Cert18.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 17
    · exact ⟨10, 17, by omega, hx0, (MinModulusSeven.Cert18.part0.2.2.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert18

theorem solution (g : Fin 7 → ZMod 18) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 5
    MinModulusSeven.Cert18.hU MinModulusSeven.Cert18.hR g
