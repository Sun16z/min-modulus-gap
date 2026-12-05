import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert38.P0_c0 : checkUnitRange 38 17 2 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert38.P0_c1 : checkRoot 38 2 3 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert38.P0_c2 : checkRoot 38 19 20 37 = true := by decide +kernel

theorem MinModulusSeven.Cert38.part0 :
    checkUnitRange 38 17 2 36 = true ∧
    checkRoot 38 2 3 37 = true ∧
    checkRoot 38 19 20 37 = true :=
  ⟨MinModulusSeven.Cert38.P0_c0, MinModulusSeven.Cert38.P0_c1, MinModulusSeven.Cert38.P0_c2⟩

namespace MinModulusSeven.Cert38

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 38 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 38 17 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 36
  · exact ⟨c + 1, 38 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert38.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 38 → r ∣ 38 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 38 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 38 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 37
    · exact ⟨3, 37, by omega, hx0, (MinModulusSeven.Cert38.part0.2.1)⟩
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
  · by_cases hx0 : x ≤ 37
    · exact ⟨20, 37, by omega, hx0, (MinModulusSeven.Cert38.part0.2.2)⟩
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

end MinModulusSeven.Cert38

theorem solution (g : Fin 7 → ZMod 38) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 17
    MinModulusSeven.Cert38.hU MinModulusSeven.Cert38.hR g
