import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 110`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N110

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 110 39 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 110 39 3 4 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 110 39 3 11 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 110 39 3 16 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 110 39 3 22 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 110 39 3 30 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 110 39 3 41 61 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 110 39 3 62 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 110 39 4 5 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 110 39 4 14 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 110 39 4 23 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 110 39 4 36 70 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 110 39 4 71 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 110 39 5 6 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 110 39 5 15 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 110 39 5 25 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 110 39 5 45 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 110 39 6 7 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnit 110 39 6 22 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 110 39 6 53 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 110 39 7 8 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnit 110 39 7 31 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnit 110 39 8 9 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnit 110 39 8 41 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u24 : checkUnit 110 39 9 10 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u25 : checkUnit 110 39 9 50 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u26 : checkUnit 110 39 10 11 71 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u27 : checkUnit 110 39 10 72 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u28 : checkUnit 110 39 11 12 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u29 : checkUnit 110 39 11 46 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u30 : checkUnitRange 110 39 12 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u31 : checkUnitRange 110 39 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u32 : checkUnitRange 110 39 15 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u33 : checkUnitRange 110 39 19 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u34 : checkUnitRange 110 39 26 108 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r35 : checkRoot 110 2 3 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r36 : checkRoot 110 2 12 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r37 : checkRoot 110 2 22 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r38 : checkRoot 110 2 36 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r39 : checkRoot 110 5 6 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r40 : checkRoot 110 10 11 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r41 : checkRoot 110 11 12 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r42 : checkRoot 110 22 23 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r43 : checkRoot 110 55 56 109 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 110 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 110 39 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 10
    · exact ⟨4, 10, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 15
    · exact ⟨11, 15, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 21
    · exact ⟨16, 21, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 29
    · exact ⟨22, 29, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 40
    · exact ⟨30, 40, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 61
    · exact ⟨41, 61, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 109
    · exact ⟨62, 109, by omega, hd6, u7⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 13
    · exact ⟨5, 13, by omega, hd0, u8⟩
    by_cases hd1 : d ≤ 22
    · exact ⟨14, 22, by omega, hd1, u9⟩
    by_cases hd2 : d ≤ 35
    · exact ⟨23, 35, by omega, hd2, u10⟩
    by_cases hd3 : d ≤ 70
    · exact ⟨36, 70, by omega, hd3, u11⟩
    by_cases hd4 : d ≤ 109
    · exact ⟨71, 109, by omega, hd4, u12⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 14
    · exact ⟨6, 14, by omega, hd0, u13⟩
    by_cases hd1 : d ≤ 24
    · exact ⟨15, 24, by omega, hd1, u14⟩
    by_cases hd2 : d ≤ 44
    · exact ⟨25, 44, by omega, hd2, u15⟩
    by_cases hd3 : d ≤ 109
    · exact ⟨45, 109, by omega, hd3, u16⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨7, 21, by omega, hd0, u17⟩
    by_cases hd1 : d ≤ 52
    · exact ⟨22, 52, by omega, hd1, u18⟩
    by_cases hd2 : d ≤ 109
    · exact ⟨53, 109, by omega, hd2, u19⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 30
    · exact ⟨8, 30, by omega, hd0, u20⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨31, 109, by omega, hd1, u21⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 40
    · exact ⟨9, 40, by omega, hd0, u22⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨41, 109, by omega, hd1, u23⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 49
    · exact ⟨10, 49, by omega, hd0, u24⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨50, 109, by omega, hd1, u25⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · obtain rfl : c = 10 := by omega
    by_cases hd0 : d ≤ 71
    · exact ⟨11, 71, by omega, hd0, u26⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨72, 109, by omega, hd1, u27⟩
    exfalso; omega
  by_cases h9 : c ≤ 11
  · obtain rfl : c = 11 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨12, 45, by omega, hd0, u28⟩
    by_cases hd1 : d ≤ 109
    · exact ⟨46, 109, by omega, hd1, u29⟩
    exfalso; omega
  by_cases h10 : c ≤ 12
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec u30 c (by omega) h10⟩
  by_cases h11 : c ≤ 14
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec u31 c (by omega) h11⟩
  by_cases h12 : c ≤ 18
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec u32 c (by omega) h12⟩
  by_cases h13 : c ≤ 25
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec u33 c (by omega) h13⟩
  by_cases h14 : c ≤ 108
  · exact ⟨c + 1, 110 - 1, by omega, by omega, unitRange_spec u34 c (by omega) h14⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 110 → g ∣ 110 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 110 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 110 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 11
    · exact ⟨3, 11, by omega, hx0, r35⟩
    by_cases hx1 : x ≤ 21
    · exact ⟨12, 21, by omega, hx1, r36⟩
    by_cases hx2 : x ≤ 35
    · exact ⟨22, 35, by omega, hx2, r37⟩
    by_cases hx3 : x ≤ 109
    · exact ⟨36, 109, by omega, hx3, r38⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 109
    · exact ⟨6, 109, by omega, hx0, r39⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 109
    · exact ⟨11, 109, by omega, hx0, r40⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 109
    · exact ⟨12, 109, by omega, hx0, r41⟩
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
  · by_cases hx0 : x ≤ 109
    · exact ⟨23, 109, by omega, hx0, r42⟩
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
  · by_cases hx0 : x ≤ 109
    · exact ⟨56, 109, by omega, hx0, r43⟩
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

/-- No valid 7-subset of `ZMod 110`. -/
theorem not_valid {A : Finset (ZMod 110)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 39 hU hR hA

end MinModulusGap.C7Cert.N110
