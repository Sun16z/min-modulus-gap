import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert46.P0_c0 : checkUnitRange 46 21 2 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert46.P0_c1 : checkRoot 46 2 3 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert46.P0_c2 : checkRoot 46 23 24 45 = true := by decide +kernel

theorem MinModulusSeven.Cert46.part0 :
    checkUnitRange 46 21 2 44 = true ∧
    checkRoot 46 2 3 45 = true ∧
    checkRoot 46 23 24 45 = true :=
  ⟨MinModulusSeven.Cert46.P0_c0, MinModulusSeven.Cert46.P0_c1, MinModulusSeven.Cert46.P0_c2⟩

namespace MinModulusSeven.Cert46

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 46 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 46 21 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 44
  · exact ⟨c + 1, 46 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert46.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 46 → r ∣ 46 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 46 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 46 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 45
    · exact ⟨3, 45, by omega, hx0, (MinModulusSeven.Cert46.part0.2.1)⟩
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
  · by_cases hx0 : x ≤ 45
    · exact ⟨24, 45, by omega, hx0, (MinModulusSeven.Cert46.part0.2.2)⟩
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

end MinModulusSeven.Cert46

theorem solution (g : Fin 7 → ZMod 46) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 21
    MinModulusSeven.Cert46.hU MinModulusSeven.Cert46.hR g
