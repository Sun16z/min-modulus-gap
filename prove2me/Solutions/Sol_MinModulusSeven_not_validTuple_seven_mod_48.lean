import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c0 : checkUnitRange 48 15 2 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c1 : checkRoot 48 2 3 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c2 : checkRoot 48 3 4 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c3 : checkRoot 48 4 5 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c4 : checkRoot 48 6 7 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c5 : checkRoot 48 8 9 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c6 : checkRoot 48 12 13 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c7 : checkRoot 48 16 17 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert48.P0_c8 : checkRoot 48 24 25 47 = true := by decide +kernel

theorem MinModulusSeven.Cert48.part0 :
    checkUnitRange 48 15 2 46 = true ∧
    checkRoot 48 2 3 47 = true ∧
    checkRoot 48 3 4 47 = true ∧
    checkRoot 48 4 5 47 = true ∧
    checkRoot 48 6 7 47 = true ∧
    checkRoot 48 8 9 47 = true ∧
    checkRoot 48 12 13 47 = true ∧
    checkRoot 48 16 17 47 = true ∧
    checkRoot 48 24 25 47 = true :=
  ⟨MinModulusSeven.Cert48.P0_c0, MinModulusSeven.Cert48.P0_c1, MinModulusSeven.Cert48.P0_c2, MinModulusSeven.Cert48.P0_c3, MinModulusSeven.Cert48.P0_c4, MinModulusSeven.Cert48.P0_c5, MinModulusSeven.Cert48.P0_c6, MinModulusSeven.Cert48.P0_c7, MinModulusSeven.Cert48.P0_c8⟩

namespace MinModulusSeven.Cert48

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 48 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 48 15 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 46
  · exact ⟨c + 1, 48 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert48.part0.1) c (by omega) h0⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 48 → r ∣ 48 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 48 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 48 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 47
    · exact ⟨3, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨4, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.1)⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨5, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨7, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨9, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨13, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨17, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.2.2.2.2.2.1)⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 47
    · exact ⟨25, 47, by omega, hx0, (MinModulusSeven.Cert48.part0.2.2.2.2.2.2.2.2)⟩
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

end MinModulusSeven.Cert48

theorem solution (g : Fin 7 → ZMod 48) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 15
    MinModulusSeven.Cert48.hU MinModulusSeven.Cert48.hR g
