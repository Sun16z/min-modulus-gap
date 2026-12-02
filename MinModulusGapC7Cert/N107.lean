import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 107`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N107

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 107 105 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 107 105 3 4 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 107 105 3 13 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 107 105 3 21 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 107 105 3 32 56 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 107 105 3 57 106 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 107 105 4 5 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 107 105 4 29 106 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnitRange 107 105 5 5 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnitRange 107 105 6 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnitRange 107 105 14 105 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 107 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 107 105 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 107 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨4, 12, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 20
    · exact ⟨13, 20, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 31
    · exact ⟨21, 31, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 56
    · exact ⟨32, 56, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 106
    · exact ⟨57, 106, by omega, hd4, u5⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 28
    · exact ⟨5, 28, by omega, hd0, u6⟩
    by_cases hd1 : d ≤ 106
    · exact ⟨29, 106, by omega, hd1, u7⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · exact ⟨c + 1, 107 - 1, by omega, by omega, unitRange_spec u8 c (by omega) h3⟩
  by_cases h4 : c ≤ 13
  · exact ⟨c + 1, 107 - 1, by omega, by omega, unitRange_spec u9 c (by omega) h4⟩
  by_cases h5 : c ≤ 105
  · exact ⟨c + 1, 107 - 1, by omega, by omega, unitRange_spec u10 c (by omega) h5⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 107 → g ∣ 107 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 107 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 107 := by omega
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

/-- No valid 7-subset of `ZMod 107`. -/
theorem not_valid {A : Finset (ZMod 107)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 105 hU hR hA

end MinModulusGap.C7Cert.N107
