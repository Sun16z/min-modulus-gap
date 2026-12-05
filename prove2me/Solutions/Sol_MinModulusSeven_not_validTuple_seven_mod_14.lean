import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert14.P0_c0 : checkUnitRange 14 5 2 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert14.P0_c1 : checkRoot 14 2 3 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert14.P0_c2 : checkRoot 14 7 8 13 = true := by decide +kernel

theorem MinModulusSeven.Cert14.part0 :
    checkUnitRange 14 5 2 12 = true ∧
    checkRoot 14 2 3 13 = true ∧
    checkRoot 14 7 8 13 = true :=
  ⟨MinModulusSeven.Cert14.P0_c0, MinModulusSeven.Cert14.P0_c1, MinModulusSeven.Cert14.P0_c2⟩

namespace MinModulusSeven.Cert14

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 14 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 14 5 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 12
  · exact ⟨c + 1, 14 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert14.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 14 → r ∣ 14 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 14 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 14 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 13
    · exact ⟨3, 13, by omega, hx0, (MinModulusSeven.Cert14.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 13
    · exact ⟨8, 13, by omega, hx0, (MinModulusSeven.Cert14.part0.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert14

theorem solution (g : Fin 7 → ZMod 14) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 5
    MinModulusSeven.Cert14.hU MinModulusSeven.Cert14.hR g
