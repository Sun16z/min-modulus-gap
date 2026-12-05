import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert62.P0_c0 : checkUnitRange 62 29 2 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert62.P0_c1 : checkRoot 62 2 3 61 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert62.P0_c2 : checkRoot 62 31 32 61 = true := by decide +kernel

theorem MinModulusSeven.Cert62.part0 :
    checkUnitRange 62 29 2 60 = true ∧
    checkRoot 62 2 3 61 = true ∧
    checkRoot 62 31 32 61 = true :=
  ⟨MinModulusSeven.Cert62.P0_c0, MinModulusSeven.Cert62.P0_c1, MinModulusSeven.Cert62.P0_c2⟩

namespace MinModulusSeven.Cert62

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 62 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 62 29 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 60
  · exact ⟨c + 1, 62 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert62.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 62 → r ∣ 62 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 62 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 62 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 61
    · exact ⟨3, 61, by omega, hx0, (MinModulusSeven.Cert62.part0.2.1)⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 61
    · exact ⟨32, 61, by omega, hx0, (MinModulusSeven.Cert62.part0.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert62

theorem solution (g : Fin 7 → ZMod 62) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 29
    MinModulusSeven.Cert62.hU MinModulusSeven.Cert62.hR g
