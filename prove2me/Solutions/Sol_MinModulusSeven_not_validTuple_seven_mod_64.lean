import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c0 : checkUnitRange 64 31 2 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c1 : checkUnitRange 64 31 16 62 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c2 : checkRoot 64 2 3 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c3 : checkRoot 64 4 5 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c4 : checkRoot 64 8 9 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c5 : checkRoot 64 16 17 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert64.P0_c6 : checkRoot 64 32 33 63 = true := by decide +kernel

theorem MinModulusSeven.Cert64.part0 :
    checkUnitRange 64 31 2 15 = true ∧
    checkUnitRange 64 31 16 62 = true ∧
    checkRoot 64 2 3 63 = true ∧
    checkRoot 64 4 5 63 = true ∧
    checkRoot 64 8 9 63 = true ∧
    checkRoot 64 16 17 63 = true ∧
    checkRoot 64 32 33 63 = true :=
  ⟨MinModulusSeven.Cert64.P0_c0, MinModulusSeven.Cert64.P0_c1, MinModulusSeven.Cert64.P0_c2, MinModulusSeven.Cert64.P0_c3, MinModulusSeven.Cert64.P0_c4, MinModulusSeven.Cert64.P0_c5, MinModulusSeven.Cert64.P0_c6⟩

namespace MinModulusSeven.Cert64

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 64 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 64 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 15
  · exact ⟨c + 1, 64 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert64.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 62
  · exact ⟨c + 1, 64 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert64.part0.2.1) c (by omega) h1⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 64 → r ∣ 64 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 64 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 64 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 63
    · exact ⟨3, 63, by omega, hx0, (MinModulusSeven.Cert64.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 63
    · exact ⟨5, 63, by omega, hx0, (MinModulusSeven.Cert64.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 63
    · exact ⟨9, 63, by omega, hx0, (MinModulusSeven.Cert64.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 63
    · exact ⟨17, 63, by omega, hx0, (MinModulusSeven.Cert64.part0.2.2.2.2.2.1)⟩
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
  · by_cases hx0 : x ≤ 63
    · exact ⟨33, 63, by omega, hx0, (MinModulusSeven.Cert64.part0.2.2.2.2.2.2)⟩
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
  · exfalso; omega

end MinModulusSeven.Cert64

theorem solution (g : Fin 7 → ZMod 64) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 31
    MinModulusSeven.Cert64.hU MinModulusSeven.Cert64.hR g
