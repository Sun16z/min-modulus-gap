import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 119`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N119

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 119 95 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 119 95 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 119 95 3 10 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 119 95 3 13 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 119 95 3 17 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 119 95 3 22 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 119 95 3 27 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 119 95 3 34 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 119 95 3 43 58 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 119 95 3 59 84 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 119 95 3 85 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 119 95 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 119 95 4 19 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 119 95 4 30 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 119 95 4 50 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 119 95 5 6 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 119 95 5 28 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 119 95 6 7 54 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnit 119 95 6 55 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 119 95 7 8 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 119 95 7 50 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnitRange 119 95 8 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnitRange 119 95 10 117 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : checkRoot 119 7 8 118 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 119 17 18 118 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 119 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 119 95 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 119 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨4, 9, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 12
    · exact ⟨10, 12, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 16
    · exact ⟨13, 16, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 21
    · exact ⟨17, 21, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 26
    · exact ⟨22, 26, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 33
    · exact ⟨27, 33, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 42
    · exact ⟨34, 42, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 58
    · exact ⟨43, 58, by omega, hd7, u8⟩
    by_cases hd8 : d ≤ 84
    · exact ⟨59, 84, by omega, hd8, u9⟩
    by_cases hd9 : d ≤ 118
    · exact ⟨85, 118, by omega, hd9, u10⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨19, 29, by omega, hd1, u12⟩
    by_cases hd2 : d ≤ 49
    · exact ⟨30, 49, by omega, hd2, u13⟩
    by_cases hd3 : d ≤ 118
    · exact ⟨50, 118, by omega, hd3, u14⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨6, 27, by omega, hd0, u15⟩
    by_cases hd1 : d ≤ 118
    · exact ⟨28, 118, by omega, hd1, u16⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 54
    · exact ⟨7, 54, by omega, hd0, u17⟩
    by_cases hd1 : d ≤ 118
    · exact ⟨55, 118, by omega, hd1, u18⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 49
    · exact ⟨8, 49, by omega, hd0, u19⟩
    by_cases hd1 : d ≤ 118
    · exact ⟨50, 118, by omega, hd1, u20⟩
    exfalso; omega
  by_cases h6 : c ≤ 9
  · exact ⟨c + 1, 119 - 1, by omega, by omega, unitRange_spec u21 c (by omega) h6⟩
  by_cases h7 : c ≤ 117
  · exact ⟨c + 1, 119 - 1, by omega, by omega, unitRange_spec u22 c (by omega) h7⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 119 → g ∣ 119 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 119 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 119 := by omega
  interval_cases g
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 118
    · exact ⟨8, 118, by omega, hx0, r23⟩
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
  · by_cases hx0 : x ≤ 118
    · exact ⟨18, 118, by omega, hx0, r24⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- No valid 7-subset of `ZMod 119`. -/
theorem not_valid {A : Finset (ZMod 119)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 95 hU hR hA

end MinModulusGap.C7Cert.N119
