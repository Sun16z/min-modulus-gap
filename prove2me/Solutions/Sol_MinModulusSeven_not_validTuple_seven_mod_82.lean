import Theorems.Thm_MinModulusSeven_not_validTuple_of_search_checks

open MinModulusSeven.C7Defs

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c0 : checkUnitRange 82 39 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c1 : checkUnit 82 39 3 4 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c2 : checkUnit 82 39 3 39 81 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c3 : checkUnitRange 82 39 4 4 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c4 : checkUnitRange 82 39 5 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c5 : checkUnitRange 82 39 8 80 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c6 : checkRoot 82 2 3 81 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem MinModulusSeven.Cert82.P0_c7 : checkRoot 82 41 42 81 = true := by decide +kernel

theorem MinModulusSeven.Cert82.part0 :
    checkUnitRange 82 39 2 2 = true ∧
    checkUnit 82 39 3 4 38 = true ∧
    checkUnit 82 39 3 39 81 = true ∧
    checkUnitRange 82 39 4 4 = true ∧
    checkUnitRange 82 39 5 7 = true ∧
    checkUnitRange 82 39 8 80 = true ∧
    checkRoot 82 2 3 81 = true ∧
    checkRoot 82 41 42 81 = true :=
  ⟨MinModulusSeven.Cert82.P0_c0, MinModulusSeven.Cert82.P0_c1, MinModulusSeven.Cert82.P0_c2, MinModulusSeven.Cert82.P0_c3, MinModulusSeven.Cert82.P0_c4, MinModulusSeven.Cert82.P0_c5, MinModulusSeven.Cert82.P0_c6, MinModulusSeven.Cert82.P0_c7⟩

namespace MinModulusSeven.Cert82

theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < 82 →
    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 82 39 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 82 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert82.part0.1) c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 38
    · exact ⟨4, 38, by omega, hd0, (MinModulusSeven.Cert82.part0.2.1)⟩
    by_cases hd1 : d ≤ 81
    · exact ⟨39, 81, by omega, hd1, (MinModulusSeven.Cert82.part0.2.2.1)⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · exact ⟨c + 1, 82 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert82.part0.2.2.2.1) c (by omega) h2⟩
  by_cases h3 : c ≤ 7
  · exact ⟨c + 1, 82 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert82.part0.2.2.2.2.1) c (by omega) h3⟩
  by_cases h4 : c ≤ 80
  · exact ⟨c + 1, 82 - 1, by omega, by omega, unitRange_spec (MinModulusSeven.Cert82.part0.2.2.2.2.2.1) c (by omega) h4⟩
  exfalso; omega

theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < 82 → r ∣ 82 →
    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot 82 r lo hi = true := by
  intro r x hr hrx hx hdvd
  have hrN : r < 82 := by omega
  interval_cases r
  · by_cases hx0 : x ≤ 81
    · exact ⟨3, 81, by omega, hx0, (MinModulusSeven.Cert82.part0.2.2.2.2.2.2.1)⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 81
    · exact ⟨42, 81, by omega, hx0, (MinModulusSeven.Cert82.part0.2.2.2.2.2.2.2)⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

end MinModulusSeven.Cert82

theorem solution (g : Fin 7 → ZMod 82) : ¬ MinModulusMission.ValidTuple g :=
  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) 39
    MinModulusSeven.Cert82.hU MinModulusSeven.Cert82.hR g
