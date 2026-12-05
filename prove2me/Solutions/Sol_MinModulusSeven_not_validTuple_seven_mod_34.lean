import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert34.P0_c0 : checkUnitRange 34 15 2 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert34.P0_c1 : checkRoot 34 2 3 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert34.P0_c2 : checkRoot 34 17 18 33 = true := by decide +kernel

theorem MinModulusSeven.Cert34.part0 :
    checkUnitRange 34 15 2 32 = true ∧
    checkRoot 34 2 3 33 = true ∧
    checkRoot 34 17 18 33 = true :=
  ⟨MinModulusSeven.Cert34.P0_c0, MinModulusSeven.Cert34.P0_c1, MinModulusSeven.Cert34.P0_c2⟩

namespace MinModulusSeven.Cert34

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 34 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 34 15 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 32
  · exact ⟨c + 1, 34 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert34.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 34 → r ∣ 34 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 34 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 34 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 33
    · exact ⟨3, 33, by omega, hx0, (MinModulusSeven.Cert34.part0.2.1)⟩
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
  · by_cases hx0 : x ≤ 33
    · exact ⟨18, 33, by omega, hx0, (MinModulusSeven.Cert34.part0.2.2)⟩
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

end MinModulusSeven.Cert34

theorem solution (g : Fin 7 → ZMod 34) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 15
    MinModulusSeven.Cert34.hU MinModulusSeven.Cert34.hR g
