import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert58.P0_c0 : checkUnitRange 58 27 2 56 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert58.P0_c1 : checkRoot 58 2 3 57 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert58.P0_c2 : checkRoot 58 29 30 57 = true := by decide +kernel

theorem MinModulusSeven.Cert58.part0 :
    checkUnitRange 58 27 2 56 = true ∧
    checkRoot 58 2 3 57 = true ∧
    checkRoot 58 29 30 57 = true :=
  ⟨MinModulusSeven.Cert58.P0_c0, MinModulusSeven.Cert58.P0_c1, MinModulusSeven.Cert58.P0_c2⟩

namespace MinModulusSeven.Cert58

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 58 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 58 27 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 56
  · exact ⟨c + 1, 58 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert58.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 58 → r ∣ 58 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 58 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 58 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 57
    · exact ⟨3, 57, by omega, hx0, (MinModulusSeven.Cert58.part0.2.1)⟩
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
  · by_cases hx0 : x ≤ 57
    · exact ⟨30, 57, by omega, hx0, (MinModulusSeven.Cert58.part0.2.2)⟩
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

end MinModulusSeven.Cert58

theorem solution (g : Fin 7 → ZMod 58) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 27
    MinModulusSeven.Cert58.hU MinModulusSeven.Cert58.hR g
