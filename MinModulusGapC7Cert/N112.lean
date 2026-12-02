import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 112`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N112

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 112 47 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 112 47 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 112 47 3 10 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 112 47 3 14 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 112 47 3 19 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 112 47 3 25 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 112 47 3 32 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 112 47 3 41 58 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 112 47 3 59 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 112 47 4 5 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 112 47 4 13 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 112 47 4 20 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 112 47 4 29 45 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 112 47 4 46 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 112 47 5 6 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 112 47 5 16 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 112 47 5 29 63 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnit 112 47 5 64 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnit 112 47 6 7 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnit 112 47 6 22 41 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnit 112 47 6 42 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnit 112 47 7 8 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u22 : checkUnit 112 47 7 22 49 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u23 : checkUnit 112 47 7 50 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u24 : checkUnit 112 47 8 9 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u25 : checkUnit 112 47 8 28 77 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u26 : checkUnit 112 47 8 78 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u27 : checkUnit 112 47 9 10 56 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u28 : checkUnit 112 47 9 57 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u29 : checkUnitRange 112 47 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u30 : checkUnitRange 112 47 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u31 : checkUnitRange 112 47 13 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u32 : checkUnitRange 112 47 15 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u33 : checkUnitRange 112 47 21 110 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r34 : checkRoot 112 2 3 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r35 : checkRoot 112 2 10 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r36 : checkRoot 112 2 16 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r37 : checkRoot 112 2 24 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r38 : checkRoot 112 2 34 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r39 : checkRoot 112 2 54 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r40 : checkRoot 112 4 5 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r41 : checkRoot 112 7 8 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r42 : checkRoot 112 8 9 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r43 : checkRoot 112 14 15 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r44 : checkRoot 112 16 17 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r45 : checkRoot 112 28 29 111 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r46 : checkRoot 112 56 57 111 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 112 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 112 47 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 9
    · exact ⟨4, 9, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 13
    · exact ⟨10, 13, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 18
    · exact ⟨14, 18, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 24
    · exact ⟨19, 24, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 31
    · exact ⟨25, 31, by omega, hd4, u5⟩
    by_cases hd5 : d ≤ 40
    · exact ⟨32, 40, by omega, hd5, u6⟩
    by_cases hd6 : d ≤ 58
    · exact ⟨41, 58, by omega, hd6, u7⟩
    by_cases hd7 : d ≤ 111
    · exact ⟨59, 111, by omega, hd7, u8⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨5, 12, by omega, hd0, u9⟩
    by_cases hd1 : d ≤ 19
    · exact ⟨13, 19, by omega, hd1, u10⟩
    by_cases hd2 : d ≤ 28
    · exact ⟨20, 28, by omega, hd2, u11⟩
    by_cases hd3 : d ≤ 45
    · exact ⟨29, 45, by omega, hd3, u12⟩
    by_cases hd4 : d ≤ 111
    · exact ⟨46, 111, by omega, hd4, u13⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 15
    · exact ⟨6, 15, by omega, hd0, u14⟩
    by_cases hd1 : d ≤ 28
    · exact ⟨16, 28, by omega, hd1, u15⟩
    by_cases hd2 : d ≤ 63
    · exact ⟨29, 63, by omega, hd2, u16⟩
    by_cases hd3 : d ≤ 111
    · exact ⟨64, 111, by omega, hd3, u17⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨7, 21, by omega, hd0, u18⟩
    by_cases hd1 : d ≤ 41
    · exact ⟨22, 41, by omega, hd1, u19⟩
    by_cases hd2 : d ≤ 111
    · exact ⟨42, 111, by omega, hd2, u20⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 21
    · exact ⟨8, 21, by omega, hd0, u21⟩
    by_cases hd1 : d ≤ 49
    · exact ⟨22, 49, by omega, hd1, u22⟩
    by_cases hd2 : d ≤ 111
    · exact ⟨50, 111, by omega, hd2, u23⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · obtain rfl : c = 8 := by omega
    by_cases hd0 : d ≤ 27
    · exact ⟨9, 27, by omega, hd0, u24⟩
    by_cases hd1 : d ≤ 77
    · exact ⟨28, 77, by omega, hd1, u25⟩
    by_cases hd2 : d ≤ 111
    · exact ⟨78, 111, by omega, hd2, u26⟩
    exfalso; omega
  by_cases h7 : c ≤ 9
  · obtain rfl : c = 9 := by omega
    by_cases hd0 : d ≤ 56
    · exact ⟨10, 56, by omega, hd0, u27⟩
    by_cases hd1 : d ≤ 111
    · exact ⟨57, 111, by omega, hd1, u28⟩
    exfalso; omega
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec u29 c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec u30 c (by omega) h9⟩
  by_cases h10 : c ≤ 14
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec u31 c (by omega) h10⟩
  by_cases h11 : c ≤ 20
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec u32 c (by omega) h11⟩
  by_cases h12 : c ≤ 110
  · exact ⟨c + 1, 112 - 1, by omega, by omega, unitRange_spec u33 c (by omega) h12⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 112 → g ∣ 112 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 112 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 112 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 9
    · exact ⟨3, 9, by omega, hx0, r34⟩
    by_cases hx1 : x ≤ 15
    · exact ⟨10, 15, by omega, hx1, r35⟩
    by_cases hx2 : x ≤ 23
    · exact ⟨16, 23, by omega, hx2, r36⟩
    by_cases hx3 : x ≤ 33
    · exact ⟨24, 33, by omega, hx3, r37⟩
    by_cases hx4 : x ≤ 53
    · exact ⟨34, 53, by omega, hx4, r38⟩
    by_cases hx5 : x ≤ 111
    · exact ⟨54, 111, by omega, hx5, r39⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨5, 111, by omega, hx0, r40⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨8, 111, by omega, hx0, r41⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨9, 111, by omega, hx0, r42⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨15, 111, by omega, hx0, r43⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 111
    · exact ⟨17, 111, by omega, hx0, r44⟩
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
  · by_cases hx0 : x ≤ 111
    · exact ⟨29, 111, by omega, hx0, r45⟩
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
  · by_cases hx0 : x ≤ 111
    · exact ⟨57, 111, by omega, hx0, r46⟩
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

/-- No valid 7-subset of `ZMod 112`. -/
theorem not_valid {A : Finset (ZMod 112)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 47 hU hR hA

end MinModulusGap.C7Cert.N112
