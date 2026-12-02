import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 113`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N113

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 113 111 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 113 111 3 4 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 113 111 3 11 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 113 111 3 16 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 113 111 3 22 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 113 111 3 30 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 113 111 3 41 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 113 111 3 64 112 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 113 111 4 5 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 113 111 4 24 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 113 111 4 51 112 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 113 111 5 6 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 113 111 5 60 112 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnitRange 113 111 6 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnitRange 113 111 7 111 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 113 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 113 111 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 113 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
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
    by_cases hd5 : d ≤ 63
    · exact ⟨41, 63, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 112
    · exact ⟨64, 112, by omega, hd6, u7⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 23
    · exact ⟨5, 23, by omega, hd0, u8⟩
    by_cases hd1 : d ≤ 50
    · exact ⟨24, 50, by omega, hd1, u9⟩
    by_cases hd2 : d ≤ 112
    · exact ⟨51, 112, by omega, hd2, u10⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 59
    · exact ⟨6, 59, by omega, hd0, u11⟩
    by_cases hd1 : d ≤ 112
    · exact ⟨60, 112, by omega, hd1, u12⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · exact ⟨c + 1, 113 - 1, by omega, by omega, unitRange_spec u13 c (by omega) h4⟩
  by_cases h5 : c ≤ 111
  · exact ⟨c + 1, 113 - 1, by omega, by omega, unitRange_spec u14 c (by omega) h5⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 113 → g ∣ 113 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 113 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 113 := by omega
  interval_cases g
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega

/-- No valid 7-subset of `ZMod 113`. -/
theorem not_valid {A : Finset (ZMod 113)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 111 hU hR hA

end MinModulusGap.C7Cert.N113
