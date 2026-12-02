import MinModulusGapC7Core

/-! Cyclic `n = 7`, modulus `N = 104`: kernel-checked search chunks (`decide +kernel`). -/

namespace MinModulusGap.C7Cert.N104

open MinModulusGap.C7Defs MinModulusGap.C7Core

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u0 : checkUnitRange 104 47 2 2 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u1 : checkUnit 104 47 3 4 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u2 : checkUnit 104 47 3 13 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u3 : checkUnit 104 47 3 20 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u4 : checkUnit 104 47 3 30 50 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u5 : checkUnit 104 47 3 51 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u6 : checkUnit 104 47 4 5 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u7 : checkUnit 104 47 4 17 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u8 : checkUnit 104 47 4 31 72 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u9 : checkUnit 104 47 4 73 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u10 : checkUnit 104 47 5 6 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u11 : checkUnit 104 47 5 23 86 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u12 : checkUnit 104 47 5 87 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u13 : checkUnit 104 47 6 7 32 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u14 : checkUnit 104 47 6 33 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u15 : checkUnit 104 47 7 8 64 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u16 : checkUnit 104 47 7 65 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u17 : checkUnitRange 104 47 8 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u18 : checkUnitRange 104 47 9 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u19 : checkUnitRange 104 47 10 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u20 : checkUnitRange 104 47 13 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem u21 : checkUnitRange 104 47 26 102 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r22 : checkRoot 104 2 3 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r23 : checkRoot 104 2 14 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r24 : checkRoot 104 2 26 51 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r25 : checkRoot 104 2 52 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r26 : checkRoot 104 4 5 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r27 : checkRoot 104 8 9 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r28 : checkRoot 104 13 14 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r29 : checkRoot 104 26 27 103 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem r30 : checkRoot 104 52 53 103 = true := by decide +kernel

theorem hU : ∀ c d, 2 ≤ c → c < d → d < 104 →
    ∃ dlo dhi, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit 104 47 c dlo dhi = true := by
  intro c d hc hcd hd
  by_cases h0 : c ≤ 2
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec u0 c (by omega) h0⟩
  by_cases h1 : c ≤ 3
  · obtain rfl : c = 3 := by omega
    by_cases hd0 : d ≤ 12
    · exact ⟨4, 12, by omega, hd0, u1⟩
    by_cases hd1 : d ≤ 19
    · exact ⟨13, 19, by omega, hd1, u2⟩
    by_cases hd2 : d ≤ 29
    · exact ⟨20, 29, by omega, hd2, u3⟩
    by_cases hd3 : d ≤ 50
    · exact ⟨30, 50, by omega, hd3, u4⟩
    by_cases hd4 : d ≤ 103
    · exact ⟨51, 103, by omega, hd4, u5⟩
    exfalso; omega
  by_cases h2 : c ≤ 4
  · obtain rfl : c = 4 := by omega
    by_cases hd0 : d ≤ 16
    · exact ⟨5, 16, by omega, hd0, u6⟩
    by_cases hd1 : d ≤ 30
    · exact ⟨17, 30, by omega, hd1, u7⟩
    by_cases hd2 : d ≤ 72
    · exact ⟨31, 72, by omega, hd2, u8⟩
    by_cases hd3 : d ≤ 103
    · exact ⟨73, 103, by omega, hd3, u9⟩
    exfalso; omega
  by_cases h3 : c ≤ 5
  · obtain rfl : c = 5 := by omega
    by_cases hd0 : d ≤ 22
    · exact ⟨6, 22, by omega, hd0, u10⟩
    by_cases hd1 : d ≤ 86
    · exact ⟨23, 86, by omega, hd1, u11⟩
    by_cases hd2 : d ≤ 103
    · exact ⟨87, 103, by omega, hd2, u12⟩
    exfalso; omega
  by_cases h4 : c ≤ 6
  · obtain rfl : c = 6 := by omega
    by_cases hd0 : d ≤ 32
    · exact ⟨7, 32, by omega, hd0, u13⟩
    by_cases hd1 : d ≤ 103
    · exact ⟨33, 103, by omega, hd1, u14⟩
    exfalso; omega
  by_cases h5 : c ≤ 7
  · obtain rfl : c = 7 := by omega
    by_cases hd0 : d ≤ 64
    · exact ⟨8, 64, by omega, hd0, u15⟩
    by_cases hd1 : d ≤ 103
    · exact ⟨65, 103, by omega, hd1, u16⟩
    exfalso; omega
  by_cases h6 : c ≤ 8
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec u17 c (by omega) h6⟩
  by_cases h7 : c ≤ 9
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec u18 c (by omega) h7⟩
  by_cases h8 : c ≤ 12
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec u19 c (by omega) h8⟩
  by_cases h9 : c ≤ 25
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec u20 c (by omega) h9⟩
  by_cases h10 : c ≤ 102
  · exact ⟨c + 1, 104 - 1, by omega, by omega, unitRange_spec u21 c (by omega) h10⟩
  exfalso; omega

theorem hR : ∀ g x, 1 < g → g < x → x < 104 → g ∣ 104 →
    ∃ lo hi, lo ≤ x ∧ x ≤ hi ∧ checkRoot 104 g lo hi = true := by
  intro g x hg hgx hx hdvd
  have hgN : g < 104 := by omega
  interval_cases g
  · by_cases hx0 : x ≤ 13
    · exact ⟨3, 13, by omega, hx0, r22⟩
    by_cases hx1 : x ≤ 25
    · exact ⟨14, 25, by omega, hx1, r23⟩
    by_cases hx2 : x ≤ 51
    · exact ⟨26, 51, by omega, hx2, r24⟩
    by_cases hx3 : x ≤ 103
    · exact ⟨52, 103, by omega, hx3, r25⟩
    exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 103
    · exact ⟨5, 103, by omega, hx0, r26⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 103
    · exact ⟨9, 103, by omega, hx0, r27⟩
    exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · exfalso; omega
  · by_cases hx0 : x ≤ 103
    · exact ⟨14, 103, by omega, hx0, r28⟩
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
  · by_cases hx0 : x ≤ 103
    · exact ⟨27, 103, by omega, hx0, r29⟩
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
  · by_cases hx0 : x ≤ 103
    · exact ⟨53, 103, by omega, hx0, r30⟩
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

/-- No valid 7-subset of `ZMod 104`. -/
theorem not_valid {A : Finset (ZMod 104)} (hA : A.card = 7) : ¬ IsValidMod A :=
  not_isValidMod_of_checks (by norm_num) 47 hU hR hA

end MinModulusGap.C7Cert.N104
