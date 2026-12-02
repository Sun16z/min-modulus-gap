import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 102`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N102

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 102 31 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 102 31 3 4 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 102 31 3 12 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 102 31 3 19 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 102 31 3 30 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 102 31 3 51 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 102 31 4 5 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 102 31 4 16 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 102 31 4 30 73 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 102 31 4 74 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 102 31 5 6 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 102 31 5 21 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 102 31 5 44 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 102 31 6 7 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 102 31 6 27 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 102 31 6 70 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 102 31 7 8 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 102 31 7 39 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 102 31 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 102 31 9 10 68 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 102 31 9 69 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnitRange 102 31 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnitRange 102 31 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnitRange 102 31 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u24 : checkUnitRange 102 31 15 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u25 : checkUnitRange 102 31 17 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u26 : checkUnitRange 102 31 22 100 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r27 : checkRoot 102 2 3 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r28 : checkRoot 102 2 16 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r29 : checkRoot 102 2 32 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r30 : checkRoot 102 3 4 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r31 : checkRoot 102 6 7 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r32 : checkRoot 102 17 18 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r33 : checkRoot 102 34 35 101 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r34 : checkRoot 102 51 52 101 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 102 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 102 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨4, 11, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 18
    · exact ⟨12, 18, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 29
    · exact ⟨19, 29, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 50
    · exact ⟨30, 50, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 101
    · exact ⟨51, 101, by omega, hd4, u5⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨5, 15, by omega, hd0, u6⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨16, 29, by omega, hd1, u7⟩
    by_cases hd2 : d ≤ 73
    · exact ⟨30, 73, by omega, hd2, u8⟩
    by_cases hd3 : d ≤ 101
    · exact ⟨74, 101, by omega, hd3, u9⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 20
    · exact ⟨6, 20, by omega, hd0, u10⟩
    by_cases hd1 : d ≤ 43
    · exact ⟨21, 43, by omega, hd1, u11⟩
    by_cases hd2 : d ≤ 101
    · exact ⟨44, 101, by omega, hd2, u12⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 26
    · exact ⟨7, 26, by omega, hd0, u13⟩
    by_cases hd1 : d ≤ 69
    · exact ⟨27, 69, by omega, hd1, u14⟩
    by_cases hd2 : d ≤ 101
    · exact ⟨70, 101, by omega, hd2, u15⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 38
    · exact ⟨8, 38, by omega, hd0, u16⟩
    by_cases hd1 : d ≤ 101
    · exact ⟨39, 101, by omega, hd1, u17⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 68
    · exact ⟨10, 68, by omega, hd0, u19⟩
    by_cases hd1 : d ≤ 101
    · exact ⟨69, 101, by omega, hd1, u20⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u21 c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u22 c (by omega) h9⟩
  by_cases h10 : c ≤ 14
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u23 c (by omega) h10⟩
  by_cases h11 : c ≤ 16
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u24 c (by omega) h11⟩
  by_cases h12 : c ≤ 21
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u25 c (by omega) h12⟩
  by_cases h13 : c ≤ 100
  · exact ⟨c + 1, 102 - 1, by omega, by omega, unitRange_spec u26 c (by omega) h13⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 102 → g ∣ 102 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 102 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 102 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 15
    · exact ⟨3, 15, by omega, hx0, r27⟩
    by_cases hx1 : x ≤ 31
    · exact ⟨16, 31, by omega, hx1, r28⟩
    by_cases hx2 : x ≤ 101
    · exact ⟨32, 101, by omega, hx2, r29⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 101
    · exact ⟨4, 101, by omega, hx0, r30⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 101
    · exact ⟨7, 101, by omega, hx0, r31⟩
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
  · by_cases hx0 : x ≤ 101
    · exact ⟨18, 101, by omega, hx0, r32⟩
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
  · by_cases hx0 : x ≤ 101
    · exact ⟨35, 101, by omega, hx0, r33⟩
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
  · by_cases hx0 : x ≤ 101
    · exact ⟨52, 101, by omega, hx0, r34⟩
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

/-- No valid 7-subset of `ZMod 102`. -/
theorem not_valid {A : Finset (ZMod 102)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 31 hU hR hA

end MinModulusGap.C7Cert.N102
