import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 111`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N111

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 111 71 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 111 71 3 4 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 111 71 3 11 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 111 71 3 16 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 111 71 3 22 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 111 71 3 30 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 111 71 3 40 62 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 111 71 3 63 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 111 71 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 111 71 4 19 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 111 71 4 33 75 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 111 71 4 76 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 111 71 5 6 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 111 71 5 33 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 111 71 6 7 39 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 111 71 6 40 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnitRange 111 71 7 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitRange 111 71 8 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 111 71 10 109 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r19 : checkRoot 111 3 4 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : checkRoot 111 37 38 110 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 111 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 111 71 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 111 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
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
    by_cases hd4 : d ≤ 39
    · exact ⟨30, 39, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 62
    · exact ⟨40, 62, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 110
    · exact ⟨63, 110, by omega, hd6, u7⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, u8⟩
    by_cases hd1 : d ≤ 32
    · exact ⟨19, 32, by omega, hd1, u9⟩
    by_cases hd2 : d ≤ 75
    · exact ⟨33, 75, by omega, hd2, u10⟩
    by_cases hd3 : d ≤ 110
    · exact ⟨76, 110, by omega, hd3, u11⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨6, 32, by omega, hd0, u12⟩
    by_cases hd1 : d ≤ 110
    · exact ⟨33, 110, by omega, hd1, u13⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 39
    · exact ⟨7, 39, by omega, hd0, u14⟩
    by_cases hd1 : d ≤ 110
    · exact ⟨40, 110, by omega, hd1, u15⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · exact ⟨c + 1, 111 - 1, by omega, by omega, unitRange_spec u16 c (by omega) h5⟩
  by_cases h6 : c ≤ 9
  · exact ⟨c + 1, 111 - 1, by omega, by omega, unitRange_spec u17 c (by omega) h6⟩
  by_cases h7 : c ≤ 109
  · exact ⟨c + 1, 111 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h7⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 111 → g ∣ 111 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 111 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 111 := by omega
  interval_cases g
  · exfalso; omega
  · by_cases hx0 : x ≤ 110
    · exact ⟨4, 110, by omega, hx0, r19⟩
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
  · by_cases hx0 : x ≤ 110
    · exact ⟨38, 110, by omega, hx0, r20⟩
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

/-- No valid 7-subset of `ZMod 111`. -/
theorem not_valid {A : Finset (ZMod 111)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 71 hU hR hA

end MinModulusGap.C7Cert.N111
