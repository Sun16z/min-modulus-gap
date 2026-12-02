import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 106`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N106

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 106 51 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 106 51 3 4 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 106 51 3 12 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 106 51 3 18 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 106 51 3 27 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 106 51 3 38 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 106 51 3 67 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 106 51 4 5 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 106 51 4 17 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 106 51 4 32 76 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 106 51 4 77 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 106 51 5 6 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 106 51 5 23 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 106 51 5 64 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 106 51 6 7 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 106 51 6 42 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 106 51 7 8 65 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 106 51 7 66 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 106 51 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnitRange 106 51 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnitRange 106 51 11 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnitRange 106 51 23 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r22 : checkRoot 106 2 3 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : checkRoot 106 2 14 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 106 2 28 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r25 : checkRoot 106 2 72 105 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r26 : checkRoot 106 53 54 105 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 106 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 106 51 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 11
    · exact ⟨4, 11, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 17
    · exact ⟨12, 17, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 26
    · exact ⟨18, 26, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 37
    · exact ⟨27, 37, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 66
    · exact ⟨38, 66, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 105
    · exact ⟨67, 105, by omega, hd5, u6⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 16
    · exact ⟨5, 16, by omega, hd0, u7⟩
    by_cases hd1 : d ≤ 31
    · exact ⟨17, 31, by omega, hd1, u8⟩
    by_cases hd2 : d ≤ 76
    · exact ⟨32, 76, by omega, hd2, u9⟩
    by_cases hd3 : d ≤ 105
    · exact ⟨77, 105, by omega, hd3, u10⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨6, 22, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 63
    · exact ⟨23, 63, by omega, hd1, u12⟩
    by_cases hd2 : d ≤ 105
    · exact ⟨64, 105, by omega, hd2, u13⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 41
    · exact ⟨7, 41, by omega, hd0, u14⟩
    by_cases hd1 : d ≤ 105
    · exact ⟨42, 105, by omega, hd1, u15⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 65
    · exact ⟨8, 65, by omega, hd0, u16⟩
    by_cases hd1 : d ≤ 105
    · exact ⟨66, 105, by omega, hd1, u17⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h6⟩
  by_cases h7 : c ≤ 10
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec u19 c (by omega) h7⟩
  by_cases h8 : c ≤ 22
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec u20 c (by omega) h8⟩
  by_cases h9 : c ≤ 104
  · exact ⟨c + 1, 106 - 1, by omega, by omega, unitRange_spec u21 c (by omega) h9⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 106 → g ∣ 106 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 106 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 106 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 13
    · exact ⟨3, 13, by omega, hx0, r22⟩
    by_cases hx1 : x ≤ 27
    · exact ⟨14, 27, by omega, hx1, r23⟩
    by_cases hx2 : x ≤ 71
    · exact ⟨28, 71, by omega, hx2, r24⟩
    by_cases hx3 : x ≤ 105
    · exact ⟨72, 105, by omega, hx3, r25⟩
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
  · by_cases hx0 : x ≤ 105
    · exact ⟨54, 105, by omega, hx0, r26⟩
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

/-- No valid 7-subset of `ZMod 106`. -/
theorem not_valid {A : Finset (ZMod 106)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 51 hU hR hA

end MinModulusGap.C7Cert.N106
