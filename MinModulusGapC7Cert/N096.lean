import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 96`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N096

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 96 31 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 96 31 3 4 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 96 31 3 15 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 96 31 3 27 53 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 96 31 3 54 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 96 31 4 5 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 96 31 4 19 46 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 96 31 4 47 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 96 31 5 6 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 96 31 5 25 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 96 31 6 7 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 96 31 6 33 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 96 31 7 8 73 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 96 31 7 74 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnitRange 96 31 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnitRange 96 31 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnitRange 96 31 10 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitRange 96 31 11 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 96 31 13 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnitRange 96 31 17 94 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r20 : checkRoot 96 2 3 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r21 : checkRoot 96 2 18 47 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r22 : checkRoot 96 2 48 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : checkRoot 96 3 4 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 96 4 5 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r25 : checkRoot 96 6 7 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r26 : checkRoot 96 8 9 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r27 : checkRoot 96 12 13 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r28 : checkRoot 96 16 17 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r29 : checkRoot 96 24 25 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r30 : checkRoot 96 32 33 95 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r31 : checkRoot 96 48 49 95 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 96 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 96 31 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 14
    · exact ⟨4, 14, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 26
    · exact ⟨15, 26, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 53
    · exact ⟨27, 53, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 95
    · exact ⟨54, 95, by omega, hd3, u4⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 18
    · exact ⟨5, 18, by omega, hd0, u5⟩
    by_cases hd1 : d ≤ 46
    · exact ⟨19, 46, by omega, hd1, u6⟩
    by_cases hd2 : d ≤ 95
    · exact ⟨47, 95, by omega, hd2, u7⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 24
    · exact ⟨6, 24, by omega, hd0, u8⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨25, 95, by omega, hd1, u9⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨7, 32, by omega, hd0, u10⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨33, 95, by omega, hd1, u11⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 73
    · exact ⟨8, 73, by omega, hd0, u12⟩
    by_cases hd1 : d ≤ 95
    · exact ⟨74, 95, by omega, hd1, u13⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u14 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u15 c (by omega) h7⟩
  by_cases h8 : c ≤ 10
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u16 c (by omega) h8⟩
  by_cases h9 : c ≤ 12
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u17 c (by omega) h9⟩
  by_cases h10 : c ≤ 16
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h10⟩
  by_cases h11 : c ≤ 94
  · exact ⟨c + 1, 96 - 1, by omega, by omega, unitRange_spec u19 c (by omega) h11⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 96 → g ∣ 96 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 96 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 96 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 17
    · exact ⟨3, 17, by omega, hx0, r20⟩
    by_cases hx1 : x ≤ 47
    · exact ⟨18, 47, by omega, hx1, r21⟩
    by_cases hx2 : x ≤ 95
    · exact ⟨48, 95, by omega, hx2, r22⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨4, 95, by omega, hx0, r23⟩
    exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨5, 95, by omega, hx0, r24⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨7, 95, by omega, hx0, r25⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨9, 95, by omega, hx0, r26⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨13, 95, by omega, hx0, r27⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨17, 95, by omega, hx0, r28⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨25, 95, by omega, hx0, r29⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 95
    · exact ⟨33, 95, by omega, hx0, r30⟩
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
  · by_cases hx0 : x ≤ 95
    · exact ⟨49, 95, by omega, hx0, r31⟩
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

/-- No valid 7-subset of `ZMod 96`. -/
theorem not_valid {A : Finset (ZMod 96)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 31 hU hR hA

end MinModulusGap.C7Cert.N096
