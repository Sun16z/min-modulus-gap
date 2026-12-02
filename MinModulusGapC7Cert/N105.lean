import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 105`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N105

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 105 47 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 105 47 3 4 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 105 47 3 13 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 105 47 3 21 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 105 47 3 32 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 105 47 3 56 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 105 47 4 5 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 105 47 4 21 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 105 47 4 45 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 105 47 5 6 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 105 47 5 28 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 105 47 6 7 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 105 47 6 33 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 105 47 7 8 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 105 47 7 37 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnitRange 105 47 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnitRange 105 47 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitRange 105 47 10 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 105 47 12 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnitRange 105 47 21 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : checkRoot 105 3 4 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r21 : checkRoot 105 5 6 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r22 : checkRoot 105 7 8 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : checkRoot 105 15 16 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 105 21 22 104 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r25 : checkRoot 105 35 36 104 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 105 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 105 47 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 105 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨4, 12, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 20
    · exact ⟨13, 20, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 31
    · exact ⟨21, 31, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 55
    · exact ⟨32, 55, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 104
    · exact ⟨56, 104, by omega, hd4, u5⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 20
    · exact ⟨5, 20, by omega, hd0, u6⟩
    by_cases hd1 : d ≤ 44
    · exact ⟨21, 44, by omega, hd1, u7⟩
    by_cases hd2 : d ≤ 104
    · exact ⟨45, 104, by omega, hd2, u8⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨6, 27, by omega, hd0, u9⟩
    by_cases hd1 : d ≤ 104
    · exact ⟨28, 104, by omega, hd1, u10⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨7, 32, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 104
    · exact ⟨33, 104, by omega, hd1, u12⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 36
    · exact ⟨8, 36, by omega, hd0, u13⟩
    by_cases hd1 : d ≤ 104
    · exact ⟨37, 104, by omega, hd1, u14⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 105 - 1, by omega, by omega, unitRange_spec u15 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 105 - 1, by omega, by omega, unitRange_spec u16 c (by omega) h7⟩
  by_cases h8 : c ≤ 11
  · exact ⟨c + 1, 105 - 1, by omega, by omega, unitRange_spec u17 c (by omega) h8⟩
  by_cases h9 : c ≤ 20
  · exact ⟨c + 1, 105 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h9⟩
  by_cases h10 : c ≤ 103
  · exact ⟨c + 1, 105 - 1, by omega, by omega, unitRange_spec u19 c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 105 → g ∣ 105 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 105 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 105 := by omega
  interval_cases g
  · exfalso; omega
  · by_cases hx0 : x ≤ 104
    · exact ⟨4, 104, by omega, hx0, r20⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 104
    · exact ⟨6, 104, by omega, hx0, r21⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 104
    · exact ⟨8, 104, by omega, hx0, r22⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 104
    · exact ⟨16, 104, by omega, hx0, r23⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 104
    · exact ⟨22, 104, by omega, hx0, r24⟩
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
  · by_cases hx0 : x ≤ 104
    · exact ⟨36, 104, by omega, hx0, r25⟩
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

/-- No valid 7-subset of `ZMod 105`. -/
theorem not_valid {A : Finset (ZMod 105)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 47 hU hR hA

end MinModulusGap.C7Cert.N105
