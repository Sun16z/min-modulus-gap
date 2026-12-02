import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 98`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N098

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 98 41 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 98 41 3 4 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 98 41 3 16 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 98 41 3 30 69 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 98 41 3 70 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 98 41 4 5 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 98 41 4 23 76 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 98 41 4 77 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 98 41 5 6 34 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 98 41 5 35 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnitRange 98 41 6 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 98 41 7 8 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 98 41 7 67 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnitRange 98 41 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnitRange 98 41 9 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnitRange 98 41 13 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnitRange 98 41 25 96 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r17 : checkRoot 98 2 3 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r18 : checkRoot 98 2 22 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r19 : checkRoot 98 7 8 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : checkRoot 98 14 15 97 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r21 : checkRoot 98 49 50 97 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 98 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 98 41 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨4, 15, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨16, 29, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 69
    · exact ⟨30, 69, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 97
    · exact ⟨70, 97, by omega, hd3, u4⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨5, 22, by omega, hd0, u5⟩
    by_cases hd1 : d ≤ 76
    · exact ⟨23, 76, by omega, hd1, u6⟩
    by_cases hd2 : d ≤ 97
    · exact ⟨77, 97, by omega, hd2, u7⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 34
    · exact ⟨6, 34, by omega, hd0, u8⟩
    by_cases hd1 : d ≤ 97
    · exact ⟨35, 97, by omega, hd1, u9⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec u10 c (by omega) h4⟩
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 66
    · exact ⟨8, 66, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 97
    · exact ⟨67, 97, by omega, hd1, u12⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec u13 c (by omega) h6⟩
  by_cases h7 : c ≤ 12
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec u14 c (by omega) h7⟩
  by_cases h8 : c ≤ 24
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec u15 c (by omega) h8⟩
  by_cases h9 : c ≤ 96
  · exact ⟨c + 1, 98 - 1, by omega, by omega, unitRange_spec u16 c (by omega) h9⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 98 → g ∣ 98 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 98 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 98 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 21
    · exact ⟨3, 21, by omega, hx0, r17⟩
    by_cases hx1 : x ≤ 97
    · exact ⟨22, 97, by omega, hx1, r18⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 97
    · exact ⟨8, 97, by omega, hx0, r19⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 97
    · exact ⟨15, 97, by omega, hx0, r20⟩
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
  · by_cases hx0 : x ≤ 97
    · exact ⟨50, 97, by omega, hx0, r21⟩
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

/-- No valid 7-subset of `ZMod 98`. -/
theorem not_valid {A : Finset (ZMod 98)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 41 hU hR hA

end MinModulusGap.C7Cert.N098
