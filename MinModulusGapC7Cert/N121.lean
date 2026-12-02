import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 121`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N121

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 121 109 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 121 109 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 121 109 3 10 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 121 109 3 13 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 121 109 3 16 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 121 109 3 19 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 121 109 3 23 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 121 109 3 28 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 121 109 3 34 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 121 109 3 41 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 121 109 3 52 70 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 121 109 3 71 120 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 121 109 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 121 109 4 19 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 121 109 4 30 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 121 109 4 53 120 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 121 109 5 6 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 121 109 5 28 106 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnit 121 109 5 107 120 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 121 109 6 7 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 121 109 6 56 120 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnitRange 121 109 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnitRange 121 109 8 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnitRange 121 109 11 119 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 121 11 12 120 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 121 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 121 109 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 121 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨4, 9, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 12
    · exact ⟨10, 12, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 15
    · exact ⟨13, 15, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 18
    · exact ⟨16, 18, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 22
    · exact ⟨19, 22, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 27
    · exact ⟨23, 27, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 33
    · exact ⟨28, 33, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 40
    · exact ⟨34, 40, by omega, hd7, u8⟩
    by_cases hd8 : d ≤ 51
    · exact ⟨41, 51, by omega, hd8, u9⟩
    by_cases hd9 : d ≤ 70
    · exact ⟨52, 70, by omega, hd9, u10⟩
    by_cases hd10 : d ≤ 120
    · exact ⟨71, 120, by omega, hd10, u11⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, u12⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨19, 29, by omega, hd1, u13⟩
    by_cases hd2 : d ≤ 52
    · exact ⟨30, 52, by omega, hd2, u14⟩
    by_cases hd3 : d ≤ 120
    · exact ⟨53, 120, by omega, hd3, u15⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨6, 27, by omega, hd0, u16⟩
    by_cases hd1 : d ≤ 106
    · exact ⟨28, 106, by omega, hd1, u17⟩
    by_cases hd2 : d ≤ 120
    · exact ⟨107, 120, by omega, hd2, u18⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 55
    · exact ⟨7, 55, by omega, hd0, u19⟩
    by_cases hd1 : d ≤ 120
    · exact ⟨56, 120, by omega, hd1, u20⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 121 - 1, by omega, by omega, unitRange_spec u21 c (by omega) h5⟩
  by_cases h6 : c ≤ 10
  · exact ⟨c + 1, 121 - 1, by omega, by omega, unitRange_spec u22 c (by omega) h6⟩
  by_cases h7 : c ≤ 119
  · exact ⟨c + 1, 121 - 1, by omega, by omega, unitRange_spec u23 c (by omega) h7⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 121 → g ∣ 121 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 121 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 121 := by omega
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
  · by_cases hx0 : x ≤ 120
    · exact ⟨12, 120, by omega, hx0, r24⟩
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
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- No valid 7-subset of `ZMod 121`. -/
theorem not_valid {A : Finset (ZMod 121)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 109 hU hR hA

end MinModulusGap.C7Cert.N121
