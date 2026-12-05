import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert28.P0_c0 : checkUnitRange 28 11 2 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert28.P0_c1 : checkRoot 28 2 3 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert28.P0_c2 : checkRoot 28 4 5 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert28.P0_c3 : checkRoot 28 7 8 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert28.P0_c4 : checkRoot 28 14 15 27 = true := by decide +kernel

theorem MinModulusSeven.Cert28.part0 :
    checkUnitRange 28 11 2 26 = true ∧
    checkRoot 28 2 3 27 = true ∧
    checkRoot 28 4 5 27 = true ∧
    checkRoot 28 7 8 27 = true ∧
    checkRoot 28 14 15 27 = true :=
  ⟨MinModulusSeven.Cert28.P0_c0, MinModulusSeven.Cert28.P0_c1, MinModulusSeven.Cert28.P0_c2, MinModulusSeven.Cert28.P0_c3, MinModulusSeven.Cert28.P0_c4⟩

namespace MinModulusSeven.Cert28

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 28 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 28 11 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 26
  · exact ⟨c + 1, 28 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert28.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 28 → r ∣ 28 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 28 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 28 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 27
    · exact ⟨3, 27, by omega, hx0, (MinModulusSeven.Cert28.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 27
    · exact ⟨5, 27, by omega, hx0, (MinModulusSeven.Cert28.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 27
    · exact ⟨8, 27, by omega, hx0, (MinModulusSeven.Cert28.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 27
    · exact ⟨15, 27, by omega, hx0, (MinModulusSeven.Cert28.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert28

theorem solution (g : Fin 7 → ZMod 28) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 11
    MinModulusSeven.Cert28.hU MinModulusSeven.Cert28.hR g
