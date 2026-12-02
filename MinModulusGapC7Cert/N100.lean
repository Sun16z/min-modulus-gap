import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 100`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N100

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 100 39 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 100 39 3 4 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 100 39 3 14 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 100 39 3 24 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 100 39 3 39 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 100 39 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 100 39 4 19 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 100 39 4 44 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 100 39 5 6 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 100 39 5 23 64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 100 39 5 65 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 100 39 6 7 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 100 39 6 37 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnitRange 100 39 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnitRange 100 39 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnitRange 100 39 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnitRange 100 39 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitRange 100 39 14 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 100 39 19 98 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r19 : checkRoot 100 2 3 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : checkRoot 100 2 16 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r21 : checkRoot 100 2 34 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r22 : checkRoot 100 4 5 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : checkRoot 100 5 6 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 100 10 11 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r25 : checkRoot 100 20 21 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r26 : checkRoot 100 25 26 99 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r27 : checkRoot 100 50 51 99 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 100 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 100 39 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 13
    · exact ⟨4, 13, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 23
    · exact ⟨14, 23, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 38
    · exact ⟨24, 38, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 99
    · exact ⟨39, 99, by omega, hd3, u4⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, u5⟩
    by_cases hd1 : d ≤ 43
    · exact ⟨19, 43, by omega, hd1, u6⟩
    by_cases hd2 : d ≤ 99
    · exact ⟨44, 99, by omega, hd2, u7⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨6, 22, by omega, hd0, u8⟩
    by_cases hd1 : d ≤ 64
    · exact ⟨23, 64, by omega, hd1, u9⟩
    by_cases hd2 : d ≤ 99
    · exact ⟨65, 99, by omega, hd2, u10⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 36
    · exact ⟨7, 36, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 99
    · exact ⟨37, 99, by omega, hd1, u12⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u13 c (by omega) h5⟩
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u14 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u15 c (by omega) h7⟩
  by_cases h8 : c ≤ 13
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u16 c (by omega) h8⟩
  by_cases h9 : c ≤ 18
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u17 c (by omega) h9⟩
  by_cases h10 : c ≤ 98
  · exact ⟨c + 1, 100 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 100 → g ∣ 100 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 100 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 100 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 15
    · exact ⟨3, 15, by omega, hx0, r19⟩
    by_cases hx1 : x ≤ 33
    · exact ⟨16, 33, by omega, hx1, r20⟩
    by_cases hx2 : x ≤ 99
    · exact ⟨34, 99, by omega, hx2, r21⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨5, 99, by omega, hx0, r22⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨6, 99, by omega, hx0, r23⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨11, 99, by omega, hx0, r24⟩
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
  · by_cases hx0 : x ≤ 99
    · exact ⟨21, 99, by omega, hx0, r25⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 99
    · exact ⟨26, 99, by omega, hx0, r26⟩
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
  · by_cases hx0 : x ≤ 99
    · exact ⟨51, 99, by omega, hx0, r27⟩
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

/-- No valid 7-subset of `ZMod 100`. -/
theorem not_valid {A : Finset (ZMod 100)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 39 hU hR hA

end MinModulusGap.C7Cert.N100
