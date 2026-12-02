import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 123`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N123

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 123 79 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 123 79 3 4 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 123 79 3 9 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 123 79 3 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 123 79 3 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 123 79 3 15 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 123 79 3 17 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 123 79 3 20 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 123 79 3 24 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 123 79 3 28 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 123 79 3 32 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 123 79 3 37 42 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 123 79 3 43 52 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 123 79 3 53 67 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 123 79 3 68 122 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 123 79 4 5 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 123 79 4 15 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 123 79 4 20 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnit 123 79 4 28 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 123 79 4 38 57 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 123 79 4 58 122 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnit 123 79 5 6 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnit 123 79 5 22 34 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnit 123 79 5 35 64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u24 : checkUnit 123 79 5 65 122 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u25 : checkUnit 123 79 6 7 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u26 : checkUnit 123 79 6 23 44 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u27 : checkUnit 123 79 6 45 122 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u28 : checkUnit 123 79 7 8 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u29 : checkUnit 123 79 7 41 122 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u30 : checkUnitRange 123 79 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u31 : checkUnitRange 123 79 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u32 : checkUnitRange 123 79 10 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u33 : checkUnitRange 123 79 12 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u34 : checkUnitRange 123 79 22 121 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r35 : checkRoot 123 3 4 122 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r36 : checkRoot 123 41 42 122 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 123 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 123 79 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 123 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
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
    by_cases hd4 : d ≤ 16
    · exact ⟨15, 16, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 19
    · exact ⟨17, 19, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 23
    · exact ⟨20, 23, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 27
    · exact ⟨24, 27, by omega, hd7, u8⟩
    by_cases hd8 : d ≤ 31
    · exact ⟨28, 31, by omega, hd8, u9⟩
    by_cases hd9 : d ≤ 36
    · exact ⟨32, 36, by omega, hd9, u10⟩
    by_cases hd10 : d ≤ 42
    · exact ⟨37, 42, by omega, hd10, u11⟩
    by_cases hd11 : d ≤ 52
    · exact ⟨43, 52, by omega, hd11, u12⟩
    by_cases hd12 : d ≤ 67
    · exact ⟨53, 67, by omega, hd12, u13⟩
    by_cases hd13 : d ≤ 122
    · exact ⟨68, 122, by omega, hd13, u14⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 14
    · exact ⟨5, 14, by omega, hd0, u15⟩
    by_cases hd1 : d ≤ 19
    · exact ⟨15, 19, by omega, hd1, u16⟩
    by_cases hd2 : d ≤ 27
    · exact ⟨20, 27, by omega, hd2, u17⟩
    by_cases hd3 : d ≤ 37
    · exact ⟨28, 37, by omega, hd3, u18⟩
    by_cases hd4 : d ≤ 57
    · exact ⟨38, 57, by omega, hd4, u19⟩
    by_cases hd5 : d ≤ 122
    · exact ⟨58, 122, by omega, hd5, u20⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨6, 21, by omega, hd0, u21⟩
    by_cases hd1 : d ≤ 34
    · exact ⟨22, 34, by omega, hd1, u22⟩
    by_cases hd2 : d ≤ 64
    · exact ⟨35, 64, by omega, hd2, u23⟩
    by_cases hd3 : d ≤ 122
    · exact ⟨65, 122, by omega, hd3, u24⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨7, 22, by omega, hd0, u25⟩
    by_cases hd1 : d ≤ 44
    · exact ⟨23, 44, by omega, hd1, u26⟩
    by_cases hd2 : d ≤ 122
    · exact ⟨45, 122, by omega, hd2, u27⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 40
    · exact ⟨8, 40, by omega, hd0, u28⟩
    by_cases hd1 : d ≤ 122
    · exact ⟨41, 122, by omega, hd1, u29⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 123 - 1, by omega, by omega, unitRange_spec u30 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 123 - 1, by omega, by omega, unitRange_spec u31 c (by omega) h7⟩
  by_cases h8 : c ≤ 11
  · exact ⟨c + 1, 123 - 1, by omega, by omega, unitRange_spec u32 c (by omega) h8⟩
  by_cases h9 : c ≤ 21
  · exact ⟨c + 1, 123 - 1, by omega, by omega, unitRange_spec u33 c (by omega) h9⟩
  by_cases h10 : c ≤ 121
  · exact ⟨c + 1, 123 - 1, by omega, by omega, unitRange_spec u34 c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 123 → g ∣ 123 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 123 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 123 := by omega
  interval_cases g
  · exfalso; omega
  · by_cases hx0 : x ≤ 122
    · exact ⟨4, 122, by omega, hx0, r35⟩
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
  · by_cases hx0 : x ≤ 122
    · exact ⟨42, 122, by omega, hx0, r36⟩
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

/-- No valid 7-subset of `ZMod 123`. -/
theorem not_valid {A : Finset (ZMod 123)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 79 hU hR hA

end MinModulusGap.C7Cert.N123
