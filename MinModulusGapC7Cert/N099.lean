import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 99`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N099

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 99 59 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 99 59 3 4 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 99 59 3 16 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 99 59 3 29 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 99 59 3 64 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 99 59 4 5 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 99 59 4 31 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 99 59 5 6 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 99 59 5 72 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnitRange 99 59 6 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnitRange 99 59 7 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnitRange 99 59 9 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnitRange 99 59 13 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r13 : checkRoot 99 3 4 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r14 : checkRoot 99 9 10 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r15 : checkRoot 99 11 12 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r16 : checkRoot 99 33 34 98 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 99 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 99 59 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 99 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨4, 15, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 28
    · exact ⟨16, 28, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 63
    · exact ⟨29, 63, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 98
    · exact ⟨64, 98, by omega, hd3, u4⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 30
    · exact ⟨5, 30, by omega, hd0, u5⟩
    by_cases hd1 : d ≤ 98
    · exact ⟨31, 98, by omega, hd1, u6⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 71
    · exact ⟨6, 71, by omega, hd0, u7⟩
    by_cases hd1 : d ≤ 98
    · exact ⟨72, 98, by omega, hd1, u8⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 99 - 1, by omega, by omega, unitRange_spec u9 c (by omega) h4⟩
  by_cases h5 : c ≤ 8
  · exact ⟨c + 1, 99 - 1, by omega, by omega, unitRange_spec u10 c (by omega) h5⟩
  by_cases h6 : c ≤ 12
  · exact ⟨c + 1, 99 - 1, by omega, by omega, unitRange_spec u11 c (by omega) h6⟩
  by_cases h7 : c ≤ 97
  · exact ⟨c + 1, 99 - 1, by omega, by omega, unitRange_spec u12 c (by omega) h7⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 99 → g ∣ 99 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 99 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 99 := by omega
  interval_cases g
  · exfalso; omega
  · by_cases hx0 : x ≤ 98
    · exact ⟨4, 98, by omega, hx0, r13⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 98
    · exact ⟨10, 98, by omega, hx0, r14⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 98
    · exact ⟨12, 98, by omega, hx0, r15⟩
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
  · by_cases hx0 : x ≤ 98
    · exact ⟨34, 98, by omega, hx0, r16⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- No valid 7-subset of `ZMod 99`. -/
theorem not_valid {A : Finset (ZMod 99)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 59 hU hR hA

end MinModulusGap.C7Cert.N099
