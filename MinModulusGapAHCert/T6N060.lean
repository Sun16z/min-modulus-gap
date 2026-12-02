import MinModulusGapAHCore

/-! A-type conjecture, `n = 6`, `N = 60`: kernel-checked chunks. -/

namespace MinModulusGap.AHCert.T6N060

open MinModulusGap.C7Defs MinModulusGap.AHDefs MinModulusGap.AHCore

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t0 : checkT 60 6 1 2 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t1 : checkT 60 6 1 8 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t2 : checkT 60 6 1 17 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t3 : checkT 60 6 2 3 8 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t4 : checkT 60 6 2 9 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t5 : checkT 60 6 2 17 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t6 : checkT 60 6 3 4 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t7 : checkT 60 6 3 11 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t8 : checkT 60 6 3 21 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t9 : checkT 60 6 4 5 11 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t10 : checkT 60 6 4 12 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t11 : checkT 60 6 4 23 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t12 : checkT 60 6 5 6 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t13 : checkT 60 6 5 14 35 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t14 : checkT 60 6 5 36 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t15 : checkT 60 6 6 7 14 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t16 : checkT 60 6 6 15 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t17 : checkT 60 6 6 27 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t18 : checkT 60 6 7 8 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t19 : checkT 60 6 7 18 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t20 : checkT 60 6 8 9 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t21 : checkT 60 6 8 19 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t22 : checkT 60 6 9 10 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t23 : checkT 60 6 9 21 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t24 : checkT 60 6 10 11 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t25 : checkT 60 6 10 26 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t26 : checkT 60 6 11 12 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t27 : checkT 60 6 11 27 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t28 : checkT 60 6 12 13 26 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t29 : checkT 60 6 12 27 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t30 : checkT 60 6 13 14 36 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t31 : checkT 60 6 13 37 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t32 : checkT 60 6 14 15 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t33 : checkT 60 6 14 39 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t34 : checkT 60 6 15 16 43 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t35 : checkT 60 6 15 44 59 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t36 : checkTRange 60 6 16 16 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t37 : checkTRange 60 6 17 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t38 : checkTRange 60 6 18 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t39 : checkTRange 60 6 19 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t40 : checkTRange 60 6 20 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t41 : checkTRange 60 6 21 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t42 : checkTRange 60 6 22 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t43 : checkTRange 60 6 24 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t44 : checkTRange 60 6 26 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t45 : checkTRange 60 6 29 33 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t46 : checkTRange 60 6 34 58 = true := by decide +kernel

theorem hT : ∀ b1 b2, 0 < b1 → b1 < b2 → b2 < 60 →
    ∃ lo hi, lo ≤ b2 ∧ b2 ≤ hi ∧ checkT 60 6 b1 lo hi = true := by
  intro b1 b2 h1 h12 h2
  by_cases h0 : b1 ≤ 1
  · obtain rfl : b1 = 1 := by omega
    by_cases hb0 : b2 ≤ 7
    · exact ⟨2, 7, by omega, hb0, t0⟩
    by_cases hb1 : b2 ≤ 16
    · exact ⟨8, 16, by omega, hb1, t1⟩
    by_cases hb2 : b2 ≤ 59
    · exact ⟨17, 59, by omega, hb2, t2⟩
    exfalso; omega
  by_cases h1 : b1 ≤ 2
  · obtain rfl : b1 = 2 := by omega
    by_cases hb0 : b2 ≤ 8
    · exact ⟨3, 8, by omega, hb0, t3⟩
    by_cases hb1 : b2 ≤ 16
    · exact ⟨9, 16, by omega, hb1, t4⟩
    by_cases hb2 : b2 ≤ 59
    · exact ⟨17, 59, by omega, hb2, t5⟩
    exfalso; omega
  by_cases h2 : b1 ≤ 3
  · obtain rfl : b1 = 3 := by omega
    by_cases hb0 : b2 ≤ 10
    · exact ⟨4, 10, by omega, hb0, t6⟩
    by_cases hb1 : b2 ≤ 20
    · exact ⟨11, 20, by omega, hb1, t7⟩
    by_cases hb2 : b2 ≤ 59
    · exact ⟨21, 59, by omega, hb2, t8⟩
    exfalso; omega
  by_cases h3 : b1 ≤ 4
  · obtain rfl : b1 = 4 := by omega
    by_cases hb0 : b2 ≤ 11
    · exact ⟨5, 11, by omega, hb0, t9⟩
    by_cases hb1 : b2 ≤ 22
    · exact ⟨12, 22, by omega, hb1, t10⟩
    by_cases hb2 : b2 ≤ 59
    · exact ⟨23, 59, by omega, hb2, t11⟩
    exfalso; omega
  by_cases h4 : b1 ≤ 5
  · obtain rfl : b1 = 5 := by omega
    by_cases hb0 : b2 ≤ 13
    · exact ⟨6, 13, by omega, hb0, t12⟩
    by_cases hb1 : b2 ≤ 35
    · exact ⟨14, 35, by omega, hb1, t13⟩
    by_cases hb2 : b2 ≤ 59
    · exact ⟨36, 59, by omega, hb2, t14⟩
    exfalso; omega
  by_cases h5 : b1 ≤ 6
  · obtain rfl : b1 = 6 := by omega
    by_cases hb0 : b2 ≤ 14
    · exact ⟨7, 14, by omega, hb0, t15⟩
    by_cases hb1 : b2 ≤ 26
    · exact ⟨15, 26, by omega, hb1, t16⟩
    by_cases hb2 : b2 ≤ 59
    · exact ⟨27, 59, by omega, hb2, t17⟩
    exfalso; omega
  by_cases h6 : b1 ≤ 7
  · obtain rfl : b1 = 7 := by omega
    by_cases hb0 : b2 ≤ 17
    · exact ⟨8, 17, by omega, hb0, t18⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨18, 59, by omega, hb1, t19⟩
    exfalso; omega
  by_cases h7 : b1 ≤ 8
  · obtain rfl : b1 = 8 := by omega
    by_cases hb0 : b2 ≤ 18
    · exact ⟨9, 18, by omega, hb0, t20⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨19, 59, by omega, hb1, t21⟩
    exfalso; omega
  by_cases h8 : b1 ≤ 9
  · obtain rfl : b1 = 9 := by omega
    by_cases hb0 : b2 ≤ 20
    · exact ⟨10, 20, by omega, hb0, t22⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨21, 59, by omega, hb1, t23⟩
    exfalso; omega
  by_cases h9 : b1 ≤ 10
  · obtain rfl : b1 = 10 := by omega
    by_cases hb0 : b2 ≤ 25
    · exact ⟨11, 25, by omega, hb0, t24⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨26, 59, by omega, hb1, t25⟩
    exfalso; omega
  by_cases h10 : b1 ≤ 11
  · obtain rfl : b1 = 11 := by omega
    by_cases hb0 : b2 ≤ 26
    · exact ⟨12, 26, by omega, hb0, t26⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨27, 59, by omega, hb1, t27⟩
    exfalso; omega
  by_cases h11 : b1 ≤ 12
  · obtain rfl : b1 = 12 := by omega
    by_cases hb0 : b2 ≤ 26
    · exact ⟨13, 26, by omega, hb0, t28⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨27, 59, by omega, hb1, t29⟩
    exfalso; omega
  by_cases h12 : b1 ≤ 13
  · obtain rfl : b1 = 13 := by omega
    by_cases hb0 : b2 ≤ 36
    · exact ⟨14, 36, by omega, hb0, t30⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨37, 59, by omega, hb1, t31⟩
    exfalso; omega
  by_cases h13 : b1 ≤ 14
  · obtain rfl : b1 = 14 := by omega
    by_cases hb0 : b2 ≤ 38
    · exact ⟨15, 38, by omega, hb0, t32⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨39, 59, by omega, hb1, t33⟩
    exfalso; omega
  by_cases h14 : b1 ≤ 15
  · obtain rfl : b1 = 15 := by omega
    by_cases hb0 : b2 ≤ 43
    · exact ⟨16, 43, by omega, hb0, t34⟩
    by_cases hb1 : b2 ≤ 59
    · exact ⟨44, 59, by omega, hb1, t35⟩
    exfalso; omega
  by_cases h15 : b1 ≤ 16
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t36 b1 (by omega) h15⟩
  by_cases h16 : b1 ≤ 17
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t37 b1 (by omega) h16⟩
  by_cases h17 : b1 ≤ 18
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t38 b1 (by omega) h17⟩
  by_cases h18 : b1 ≤ 19
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t39 b1 (by omega) h18⟩
  by_cases h19 : b1 ≤ 20
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t40 b1 (by omega) h19⟩
  by_cases h20 : b1 ≤ 21
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t41 b1 (by omega) h20⟩
  by_cases h21 : b1 ≤ 23
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t42 b1 (by omega) h21⟩
  by_cases h22 : b1 ≤ 25
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t43 b1 (by omega) h22⟩
  by_cases h23 : b1 ≤ 28
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t44 b1 (by omega) h23⟩
  by_cases h24 : b1 ≤ 33
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t45 b1 (by omega) h24⟩
  by_cases h25 : b1 ≤ 58
  · exact ⟨b1 + 1, 60 - 1, by omega, by omega, tRange_spec t46 b1 (by omega) h25⟩
  exfalso; omega

theorem not_valid {A : Finset (ZMod 60)} (hA : A.card = 6)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A :=
  not_isValidMod_T6 (by norm_num) hT hA hHT

end MinModulusGap.AHCert.T6N060
