import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 117`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N117

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 117 71 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 117 71 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 117 71 3 10 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 117 71 3 13 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 117 71 3 16 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 117 71 3 20 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 117 71 3 25 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 117 71 3 31 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 117 71 3 38 48 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 117 71 3 49 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 117 71 3 70 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 117 71 4 5 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 117 71 4 17 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 117 71 4 26 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 117 71 4 39 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 117 71 4 78 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 117 71 5 6 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 117 71 5 24 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnit 117 71 5 40 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 117 71 6 7 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 117 71 6 27 90 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnit 117 71 6 91 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnit 117 71 7 8 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnit 117 71 7 56 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u24 : checkUnitRange 117 71 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u25 : checkUnitRange 117 71 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u26 : checkUnitRange 117 71 10 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u27 : checkUnitRange 117 71 12 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u28 : checkUnitRange 117 71 15 115 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r29 : checkRoot 117 3 4 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r30 : checkRoot 117 9 10 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r31 : checkRoot 117 13 14 116 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r32 : checkRoot 117 39 40 116 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 117 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 117 71 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 117 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨4, 9, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 12
    · exact ⟨10, 12, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 15
    · exact ⟨13, 15, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 19
    · exact ⟨16, 19, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 24
    · exact ⟨20, 24, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 30
    · exact ⟨25, 30, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 37
    · exact ⟨31, 37, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 48
    · exact ⟨38, 48, by omega, hd7, u8⟩
    by_cases hd8 : d ≤ 69
    · exact ⟨49, 69, by omega, hd8, u9⟩
    by_cases hd9 : d ≤ 116
    · exact ⟨70, 116, by omega, hd9, u10⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 16
    · exact ⟨5, 16, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 25
    · exact ⟨17, 25, by omega, hd1, u12⟩
    by_cases hd2 : d ≤ 38
    · exact ⟨26, 38, by omega, hd2, u13⟩
    by_cases hd3 : d ≤ 77
    · exact ⟨39, 77, by omega, hd3, u14⟩
    by_cases hd4 : d ≤ 116
    · exact ⟨78, 116, by omega, hd4, u15⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 23
    · exact ⟨6, 23, by omega, hd0, u16⟩
    by_cases hd1 : d ≤ 39
    · exact ⟨24, 39, by omega, hd1, u17⟩
    by_cases hd2 : d ≤ 116
    · exact ⟨40, 116, by omega, hd2, u18⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨7, 26, by omega, hd0, u19⟩
    by_cases hd1 : d ≤ 90
    · exact ⟨27, 90, by omega, hd1, u20⟩
    by_cases hd2 : d ≤ 116
    · exact ⟨91, 116, by omega, hd2, u21⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 55
    · exact ⟨8, 55, by omega, hd0, u22⟩
    by_cases hd1 : d ≤ 116
    · exact ⟨56, 116, by omega, hd1, u23⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 117 - 1, by omega, by omega, unitRange_spec u24 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 117 - 1, by omega, by omega, unitRange_spec u25 c (by omega) h7⟩
  by_cases h8 : c ≤ 11
  · exact ⟨c + 1, 117 - 1, by omega, by omega, unitRange_spec u26 c (by omega) h8⟩
  by_cases h9 : c ≤ 14
  · exact ⟨c + 1, 117 - 1, by omega, by omega, unitRange_spec u27 c (by omega) h9⟩
  by_cases h10 : c ≤ 115
  · exact ⟨c + 1, 117 - 1, by omega, by omega, unitRange_spec u28 c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 117 → g ∣ 117 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 117 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 117 := by omega
  interval_cases g
  · exfalso; omega
  · by_cases hx0 : x ≤ 116
    · exact ⟨4, 116, by omega, hx0, r29⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 116
    · exact ⟨10, 116, by omega, hx0, r30⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 116
    · exact ⟨14, 116, by omega, hx0, r31⟩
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
  · by_cases hx0 : x ≤ 116
    · exact ⟨40, 116, by omega, hx0, r32⟩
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

/-- No valid 7-subset of `ZMod 117`. -/
theorem not_valid {A : Finset (ZMod 117)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 71 hU hR hA

end MinModulusGap.C7Cert.N117
