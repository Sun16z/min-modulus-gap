import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert10.P0_c0 : checkUnitRange 10 3 2 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert10.P0_c1 : checkRoot 10 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert10.P0_c2 : checkRoot 10 5 6 9 = true := by decide +kernel

theorem MinModulusSeven.Cert10.part0 :
    checkUnitRange 10 3 2 8 = true ∧
    checkRoot 10 2 3 9 = true ∧
    checkRoot 10 5 6 9 = true :=
  ⟨MinModulusSeven.Cert10.P0_c0, MinModulusSeven.Cert10.P0_c1, MinModulusSeven.Cert10.P0_c2⟩

namespace MinModulusSeven.Cert10

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 10 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 10 3 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 8
  · exact ⟨c + 1, 10 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert10.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 10 → r ∣ 10 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 10 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 10 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, (MinModulusSeven.Cert10.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 9
    · exact ⟨6, 9, by omega, hx0, (MinModulusSeven.Cert10.part0.2.2)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert10

theorem solution (g : Fin 7 → ZMod 10) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 3
    MinModulusSeven.Cert10.hU MinModulusSeven.Cert10.hR g
