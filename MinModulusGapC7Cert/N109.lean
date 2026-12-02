import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 109`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N109

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 109 107 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 109 107 3 4 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 109 107 3 12 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 109 107 3 18 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 109 107 3 27 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 109 107 3 39 68 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 109 107 3 69 108 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 109 107 4 5 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 109 107 4 27 108 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnitRange 109 107 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnitRange 109 107 6 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnitRange 109 107 9 107 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 109 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 109 107 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 109 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨4, 11, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 17
    · exact ⟨12, 17, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 26
    · exact ⟨18, 26, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 38
    · exact ⟨27, 38, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 68
    · exact ⟨39, 68, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 108
    · exact ⟨69, 108, by omega, hd5, u6⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨5, 26, by omega, hd0, u7⟩
    by_cases hd1 : d ≤ 108
    · exact ⟨27, 108, by omega, hd1, u8⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 109 - 1, by omega, by omega, unitRange_spec u9 c (by omega) h3⟩
  by_cases h4 : c ≤ 8
  · exact ⟨c + 1, 109 - 1, by omega, by omega, unitRange_spec u10 c (by omega) h4⟩
  by_cases h5 : c ≤ 107
  · exact ⟨c + 1, 109 - 1, by omega, by omega, unitRange_spec u11 c (by omega) h5⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 109 → g ∣ 109 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 109 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 109 := by omega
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- No valid 7-subset of `ZMod 109`. -/
theorem not_valid {A : Finset (ZMod 109)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 107 hU hR hA

end MinModulusGap.C7Cert.N109
