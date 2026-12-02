import MinModulusGapAHCore

/-! A-type conjecture, `n = 7`, `N = 125`: kernel-checked chunks. -/

namespace MinModulusGap.AHCert.H7N125

open MinModulusGap.C7Defs MinModulusGap.AHDefs MinModulusGap.AHCore

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRangeH 125 99 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnitH 125 99 3 4 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnitH 125 99 3 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnitH 125 99 3 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnitH 125 99 3 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnitH 125 99 3 15 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnitH 125 99 3 18 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnitH 125 99 3 21 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnitH 125 99 3 25 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnitH 125 99 3 28 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnitH 125 99 3 32 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnitH 125 99 3 37 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnitH 125 99 3 44 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnitH 125 99 3 54 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnitH 125 99 3 68 96 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnitH 125 99 3 97 124 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnitH 125 99 4 5 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitH 125 99 4 16 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitH 125 99 4 23 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnitH 125 99 4 32 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnitH 125 99 4 47 88 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnitH 125 99 4 89 124 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnitH 125 99 5 6 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnitH 125 99 5 20 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u24 : checkUnitH 125 99 5 30 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u25 : checkUnitH 125 99 5 52 124 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u26 : checkUnitH 125 99 6 7 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u27 : checkUnitH 125 99 6 29 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u28 : checkUnitH 125 99 6 76 124 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u29 : checkUnitH 125 99 7 8 76 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u30 : checkUnitH 125 99 7 77 124 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u31 : checkUnitRangeH 125 99 8 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u32 : checkUnitRangeH 125 99 10 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u33 : checkUnitRangeH 125 99 25 123 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r34 : checkRootH 125 5 6 124 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r35 : checkRootH 125 25 26 124 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 125 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnitH 125 99 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 125 - 1, by omega, by omega, unitRangeH_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 8
    · exact ⟨4, 8, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 10
    · exact ⟨9, 10, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 12
    · exact ⟨11, 12, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 14
    · exact ⟨13, 14, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 17
    · exact ⟨15, 17, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 20
    · exact ⟨18, 20, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 24
    · exact ⟨21, 24, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 27
    · exact ⟨25, 27, by omega, hd7, u8⟩
    by_cases hd8 : d ≤ 31
    · exact ⟨28, 31, by omega, hd8, u9⟩
    by_cases hd9 : d ≤ 36
    · exact ⟨32, 36, by omega, hd9, u10⟩
    by_cases hd10 : d ≤ 43
    · exact ⟨37, 43, by omega, hd10, u11⟩
    by_cases hd11 : d ≤ 53
    · exact ⟨44, 53, by omega, hd11, u12⟩
    by_cases hd12 : d ≤ 67
    · exact ⟨54, 67, by omega, hd12, u13⟩
    by_cases hd13 : d ≤ 96
    · exact ⟨68, 96, by omega, hd13, u14⟩
    by_cases hd14 : d ≤ 124
    · exact ⟨97, 124, by omega, hd14, u15⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨5, 15, by omega, hd0, u16⟩
    by_cases hd1 : d ≤ 22
    · exact ⟨16, 22, by omega, hd1, u17⟩
    by_cases hd2 : d ≤ 31
    · exact ⟨23, 31, by omega, hd2, u18⟩
    by_cases hd3 : d ≤ 46
    · exact ⟨32, 46, by omega, hd3, u19⟩
    by_cases hd4 : d ≤ 88
    · exact ⟨47, 88, by omega, hd4, u20⟩
    by_cases hd5 : d ≤ 124
    · exact ⟨89, 124, by omega, hd5, u21⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 19
    · exact ⟨6, 19, by omega, hd0, u22⟩
    by_cases hd1 : d ≤ 29
    · exact ⟨20, 29, by omega, hd1, u23⟩
    by_cases hd2 : d ≤ 51
    · exact ⟨30, 51, by omega, hd2, u24⟩
    by_cases hd3 : d ≤ 124
    · exact ⟨52, 124, by omega, hd3, u25⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 28
    · exact ⟨7, 28, by omega, hd0, u26⟩
    by_cases hd1 : d ≤ 75
    · exact ⟨29, 75, by omega, hd1, u27⟩
    by_cases hd2 : d ≤ 124
    · exact ⟨76, 124, by omega, hd2, u28⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 76
    · exact ⟨8, 76, by omega, hd0, u29⟩
    by_cases hd1 : d ≤ 124
    · exact ⟨77, 124, by omega, hd1, u30⟩
    exfalso; omega
  by_cases h6 : c ≤ 9
  · exact ⟨c + 1, 125 - 1, by omega, by omega, unitRangeH_spec u31 c (by omega) h6⟩
  by_cases h7 : c ≤ 24
  · exact ⟨c + 1, 125 - 1, by omega, by omega, unitRangeH_spec u32 c (by omega) h7⟩
  by_cases h8 : c ≤ 123
  · exact ⟨c + 1, 125 - 1, by omega, by omega, unitRangeH_spec u33 c (by omega) h8⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 125 → g ∣ 125 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRootH 125 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 125 := by omega
  interval_cases g
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 124
    · exact ⟨6, 124, by omega, hx0, r34⟩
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
  · by_cases hx0 : x ≤ 124
    · exact ⟨26, 124, by omega, hx0, r35⟩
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

theorem not_valid {A : Finset (ZMod 125)} (hA : A.card = 7)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A :=
  not_isValidMod_H7 (by norm_num) 99 hU hR hA hHT

end MinModulusGap.AHCert.H7N125
