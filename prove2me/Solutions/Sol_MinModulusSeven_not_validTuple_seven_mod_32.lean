import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert32.P0_c0 : checkUnitRange 32 15 2 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert32.P0_c1 : checkRoot 32 2 3 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert32.P0_c2 : checkRoot 32 4 5 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert32.P0_c3 : checkRoot 32 8 9 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert32.P0_c4 : checkRoot 32 16 17 31 = true := by decide +kernel

theorem MinModulusSeven.Cert32.part0 :
    checkUnitRange 32 15 2 30 = true ∧
    checkRoot 32 2 3 31 = true ∧
    checkRoot 32 4 5 31 = true ∧
    checkRoot 32 8 9 31 = true ∧
    checkRoot 32 16 17 31 = true :=
  ⟨MinModulusSeven.Cert32.P0_c0, MinModulusSeven.Cert32.P0_c1, MinModulusSeven.Cert32.P0_c2, MinModulusSeven.Cert32.P0_c3, MinModulusSeven.Cert32.P0_c4⟩

namespace MinModulusSeven.Cert32

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 32 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 32 15 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 30
  · exact ⟨c + 1, 32 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert32.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 32 → r ∣ 32 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 32 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 32 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 31
    · exact ⟨3, 31, by omega, hx0, (MinModulusSeven.Cert32.part0.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 31
    · exact ⟨5, 31, by omega, hx0, (MinModulusSeven.Cert32.part0.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 31
    · exact ⟨9, 31, by omega, hx0, (MinModulusSeven.Cert32.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 31
    · exact ⟨17, 31, by omega, hx0, (MinModulusSeven.Cert32.part0.2.2.2.2)⟩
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

end MinModulusSeven.Cert32

theorem solution (g : Fin 7 → ZMod 32) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 15
    MinModulusSeven.Cert32.hU MinModulusSeven.Cert32.hR g
