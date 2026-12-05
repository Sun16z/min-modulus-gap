import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert8.P0_c0 : checkUnitRange 8 3 2 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert8.P0_c1 : checkRoot 8 2 3 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert8.P0_c2 : checkRoot 8 4 5 7 = true := by decide +kernel

theorem MinModulusSeven.Cert8.part0 :
    checkUnitRange 8 3 2 6 = true ∧
    checkRoot 8 2 3 7 = true ∧
    checkRoot 8 4 5 7 = true :=
  ⟨MinModulusSeven.Cert8.P0_c0, MinModulusSeven.Cert8.P0_c1, MinModulusSeven.Cert8.P0_c2⟩

namespace MinModulusSeven.Cert8

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 8 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 8 3 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 6
  · exact ⟨c + 1, 8 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert8.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 8 → r ∣ 8 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 8 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 8 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 7
    · exact ⟨3, 7, by omega, hx0, (MinModulusSeven.Cert8.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 7
    · exact ⟨5, 7, by omega, hx0, (MinModulusSeven.Cert8.part0.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert8

theorem solution (g : Fin 7 → ZMod 8) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 3
    MinModulusSeven.Cert8.hU MinModulusSeven.Cert8.hR g
