import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 97`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N097

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 97 95 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 97 95 3 4 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 97 95 3 19 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 97 95 3 39 96 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 97 95 4 5 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 97 95 4 72 96 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnitRange 97 95 5 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnitRange 97 95 11 95 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 97 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 97 95 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 97 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨4, 18, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 38
    · exact ⟨19, 38, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 96
    · exact ⟨39, 96, by omega, hd2, u3⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 71
    · exact ⟨5, 71, by omega, hd0, u4⟩
    by_cases hd1 : d ≤ 96
    · exact ⟨72, 96, by omega, hd1, u5⟩
    exfalso; omega
  by_cases h3 : c ≤ 10
  · exact ⟨c + 1, 97 - 1, by omega, by omega, unitRange_spec u6 c (by omega) h3⟩
  by_cases h4 : c ≤ 95
  · exact ⟨c + 1, 97 - 1, by omega, by omega, unitRange_spec u7 c (by omega) h4⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 97 → g ∣ 97 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 97 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 97 := by omega
  interval_cases g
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

/-- No valid 7-subset of `ZMod 97`. -/
theorem not_valid {A : Finset (ZMod 97)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 95 hU hR hA

end MinModulusGap.C7Cert.N097
