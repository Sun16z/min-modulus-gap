import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 115`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N115

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 115 87 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 115 87 3 4 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 115 87 3 11 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 115 87 3 15 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 115 87 3 20 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 115 87 3 26 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 115 87 3 34 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 115 87 3 44 66 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 115 87 3 67 114 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 115 87 4 5 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 115 87 4 21 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 115 87 4 36 114 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 115 87 5 6 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 115 87 5 25 55 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 115 87 5 56 114 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 115 87 6 7 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 115 87 6 46 114 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitRange 115 87 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 115 87 8 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnitRange 115 87 12 113 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : checkRoot 115 5 6 114 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r21 : checkRoot 115 23 24 114 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 115 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 115 87 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 115 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 10
    · exact ⟨4, 10, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 14
    · exact ⟨11, 14, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 19
    · exact ⟨15, 19, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 25
    · exact ⟨20, 25, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 33
    · exact ⟨26, 33, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 43
    · exact ⟨34, 43, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 66
    · exact ⟨44, 66, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 114
    · exact ⟨67, 114, by omega, hd7, u8⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 20
    · exact ⟨5, 20, by omega, hd0, u9⟩
    by_cases hd1 : d ≤ 35
    · exact ⟨21, 35, by omega, hd1, u10⟩
    by_cases hd2 : d ≤ 114
    · exact ⟨36, 114, by omega, hd2, u11⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 24
    · exact ⟨6, 24, by omega, hd0, u12⟩
    by_cases hd1 : d ≤ 55
    · exact ⟨25, 55, by omega, hd1, u13⟩
    by_cases hd2 : d ≤ 114
    · exact ⟨56, 114, by omega, hd2, u14⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 45
    · exact ⟨7, 45, by omega, hd0, u15⟩
    by_cases hd1 : d ≤ 114
    · exact ⟨46, 114, by omega, hd1, u16⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 115 - 1, by omega, by omega, unitRange_spec u17 c (by omega) h5⟩
  by_cases h6 : c ≤ 11
  · exact ⟨c + 1, 115 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h6⟩
  by_cases h7 : c ≤ 113
  · exact ⟨c + 1, 115 - 1, by omega, by omega, unitRange_spec u19 c (by omega) h7⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 115 → g ∣ 115 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 115 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 115 := by omega
  interval_cases g
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 114
    · exact ⟨6, 114, by omega, hx0, r20⟩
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
  · by_cases hx0 : x ≤ 114
    · exact ⟨24, 114, by omega, hx0, r21⟩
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

/-- No valid 7-subset of `ZMod 115`. -/
theorem not_valid {A : Finset (ZMod 115)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 87 hU hR hA

end MinModulusGap.C7Cert.N115
