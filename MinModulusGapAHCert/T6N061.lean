import MinModulusGapAHCore

/-! A-type conjecture, `n = 6`, `N = 61`: kernel-checked chunks. -/

namespace MinModulusGap.AHCert.T6N061

open MinModulusGap.C7Defs MinModulusGap.AHDefs MinModulusGap.AHCore

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t0 : checkT 61 6 1 2 6 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t1 : checkT 61 6 1 7 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t2 : checkT 61 6 1 13 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t3 : checkT 61 6 1 25 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t4 : checkT 61 6 2 3 7 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t5 : checkT 61 6 2 8 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t6 : checkT 61 6 2 14 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t7 : checkT 61 6 2 26 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t8 : checkT 61 6 3 4 9 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t9 : checkT 61 6 3 10 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t10 : checkT 61 6 3 18 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t11 : checkT 61 6 4 5 10 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t12 : checkT 61 6 4 11 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t13 : checkT 61 6 4 19 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t14 : checkT 61 6 5 6 12 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t15 : checkT 61 6 5 13 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t16 : checkT 61 6 5 23 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t17 : checkT 61 6 6 7 13 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t18 : checkT 61 6 6 14 24 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t19 : checkT 61 6 6 25 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t20 : checkT 61 6 7 8 15 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t21 : checkT 61 6 7 16 31 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t22 : checkT 61 6 7 32 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t23 : checkT 61 6 8 9 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t24 : checkT 61 6 8 18 38 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t25 : checkT 61 6 8 39 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t26 : checkT 61 6 9 10 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t27 : checkT 61 6 9 20 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t28 : checkT 61 6 10 11 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t29 : checkT 61 6 10 21 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t30 : checkT 61 6 11 12 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t31 : checkT 61 6 11 24 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t32 : checkT 61 6 12 13 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t33 : checkT 61 6 12 26 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t34 : checkT 61 6 13 14 28 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t35 : checkT 61 6 13 29 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t36 : checkT 61 6 14 15 29 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t37 : checkT 61 6 14 30 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t38 : checkT 61 6 15 16 40 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t39 : checkT 61 6 15 41 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t40 : checkT 61 6 16 17 37 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t41 : checkT 61 6 16 38 60 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t42 : checkTRange 61 6 17 17 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t43 : checkTRange 61 6 18 18 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t44 : checkTRange 61 6 19 19 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t45 : checkTRange 61 6 20 20 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t46 : checkTRange 61 6 21 21 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t47 : checkTRange 61 6 22 22 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t48 : checkTRange 61 6 23 23 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t49 : checkTRange 61 6 24 25 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t50 : checkTRange 61 6 26 27 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t51 : checkTRange 61 6 28 30 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t52 : checkTRange 61 6 31 34 = true := by decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t53 : checkTRange 61 6 35 59 = true := by decide +kernel

theorem hT : ∀ b1 b2, 0 < b1 → b1 < b2 → b2 < 61 →
    ∃ lo hi, lo ≤ b2 ∧ b2 ≤ hi ∧ checkT 61 6 b1 lo hi = true := by
  intro b1 b2 h1 h12 h2
  by_cases h0 : b1 ≤ 1
  · obtain rfl : b1 = 1 := by omega
    by_cases hb0 : b2 ≤ 6
    · exact ⟨2, 6, by omega, hb0, t0⟩
    by_cases hb1 : b2 ≤ 12
    · exact ⟨7, 12, by omega, hb1, t1⟩
    by_cases hb2 : b2 ≤ 24
    · exact ⟨13, 24, by omega, hb2, t2⟩
    by_cases hb3 : b2 ≤ 60
    · exact ⟨25, 60, by omega, hb3, t3⟩
    exfalso; omega
  by_cases h1 : b1 ≤ 2
  · obtain rfl : b1 = 2 := by omega
    by_cases hb0 : b2 ≤ 7
    · exact ⟨3, 7, by omega, hb0, t4⟩
    by_cases hb1 : b2 ≤ 13
    · exact ⟨8, 13, by omega, hb1, t5⟩
    by_cases hb2 : b2 ≤ 25
    · exact ⟨14, 25, by omega, hb2, t6⟩
    by_cases hb3 : b2 ≤ 60
    · exact ⟨26, 60, by omega, hb3, t7⟩
    exfalso; omega
  by_cases h2 : b1 ≤ 3
  · obtain rfl : b1 = 3 := by omega
    by_cases hb0 : b2 ≤ 9
    · exact ⟨4, 9, by omega, hb0, t8⟩
    by_cases hb1 : b2 ≤ 17
    · exact ⟨10, 17, by omega, hb1, t9⟩
    by_cases hb2 : b2 ≤ 60
    · exact ⟨18, 60, by omega, hb2, t10⟩
    exfalso; omega
  by_cases h3 : b1 ≤ 4
  · obtain rfl : b1 = 4 := by omega
    by_cases hb0 : b2 ≤ 10
    · exact ⟨5, 10, by omega, hb0, t11⟩
    by_cases hb1 : b2 ≤ 18
    · exact ⟨11, 18, by omega, hb1, t12⟩
    by_cases hb2 : b2 ≤ 60
    · exact ⟨19, 60, by omega, hb2, t13⟩
    exfalso; omega
  by_cases h4 : b1 ≤ 5
  · obtain rfl : b1 = 5 := by omega
    by_cases hb0 : b2 ≤ 12
    · exact ⟨6, 12, by omega, hb0, t14⟩
    by_cases hb1 : b2 ≤ 22
    · exact ⟨13, 22, by omega, hb1, t15⟩
    by_cases hb2 : b2 ≤ 60
    · exact ⟨23, 60, by omega, hb2, t16⟩
    exfalso; omega
  by_cases h5 : b1 ≤ 6
  · obtain rfl : b1 = 6 := by omega
    by_cases hb0 : b2 ≤ 13
    · exact ⟨7, 13, by omega, hb0, t17⟩
    by_cases hb1 : b2 ≤ 24
    · exact ⟨14, 24, by omega, hb1, t18⟩
    by_cases hb2 : b2 ≤ 60
    · exact ⟨25, 60, by omega, hb2, t19⟩
    exfalso; omega
  by_cases h6 : b1 ≤ 7
  · obtain rfl : b1 = 7 := by omega
    by_cases hb0 : b2 ≤ 15
    · exact ⟨8, 15, by omega, hb0, t20⟩
    by_cases hb1 : b2 ≤ 31
    · exact ⟨16, 31, by omega, hb1, t21⟩
    by_cases hb2 : b2 ≤ 60
    · exact ⟨32, 60, by omega, hb2, t22⟩
    exfalso; omega
  by_cases h7 : b1 ≤ 8
  · obtain rfl : b1 = 8 := by omega
    by_cases hb0 : b2 ≤ 17
    · exact ⟨9, 17, by omega, hb0, t23⟩
    by_cases hb1 : b2 ≤ 38
    · exact ⟨18, 38, by omega, hb1, t24⟩
    by_cases hb2 : b2 ≤ 60
    · exact ⟨39, 60, by omega, hb2, t25⟩
    exfalso; omega
  by_cases h8 : b1 ≤ 9
  · obtain rfl : b1 = 9 := by omega
    by_cases hb0 : b2 ≤ 19
    · exact ⟨10, 19, by omega, hb0, t26⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨20, 60, by omega, hb1, t27⟩
    exfalso; omega
  by_cases h9 : b1 ≤ 10
  · obtain rfl : b1 = 10 := by omega
    by_cases hb0 : b2 ≤ 20
    · exact ⟨11, 20, by omega, hb0, t28⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨21, 60, by omega, hb1, t29⟩
    exfalso; omega
  by_cases h10 : b1 ≤ 11
  · obtain rfl : b1 = 11 := by omega
    by_cases hb0 : b2 ≤ 23
    · exact ⟨12, 23, by omega, hb0, t30⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨24, 60, by omega, hb1, t31⟩
    exfalso; omega
  by_cases h11 : b1 ≤ 12
  · obtain rfl : b1 = 12 := by omega
    by_cases hb0 : b2 ≤ 25
    · exact ⟨13, 25, by omega, hb0, t32⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨26, 60, by omega, hb1, t33⟩
    exfalso; omega
  by_cases h12 : b1 ≤ 13
  · obtain rfl : b1 = 13 := by omega
    by_cases hb0 : b2 ≤ 28
    · exact ⟨14, 28, by omega, hb0, t34⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨29, 60, by omega, hb1, t35⟩
    exfalso; omega
  by_cases h13 : b1 ≤ 14
  · obtain rfl : b1 = 14 := by omega
    by_cases hb0 : b2 ≤ 29
    · exact ⟨15, 29, by omega, hb0, t36⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨30, 60, by omega, hb1, t37⟩
    exfalso; omega
  by_cases h14 : b1 ≤ 15
  · obtain rfl : b1 = 15 := by omega
    by_cases hb0 : b2 ≤ 40
    · exact ⟨16, 40, by omega, hb0, t38⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨41, 60, by omega, hb1, t39⟩
    exfalso; omega
  by_cases h15 : b1 ≤ 16
  · obtain rfl : b1 = 16 := by omega
    by_cases hb0 : b2 ≤ 37
    · exact ⟨17, 37, by omega, hb0, t40⟩
    by_cases hb1 : b2 ≤ 60
    · exact ⟨38, 60, by omega, hb1, t41⟩
    exfalso; omega
  by_cases h16 : b1 ≤ 17
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t42 b1 (by omega) h16⟩
  by_cases h17 : b1 ≤ 18
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t43 b1 (by omega) h17⟩
  by_cases h18 : b1 ≤ 19
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t44 b1 (by omega) h18⟩
  by_cases h19 : b1 ≤ 20
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t45 b1 (by omega) h19⟩
  by_cases h20 : b1 ≤ 21
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t46 b1 (by omega) h20⟩
  by_cases h21 : b1 ≤ 22
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t47 b1 (by omega) h21⟩
  by_cases h22 : b1 ≤ 23
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t48 b1 (by omega) h22⟩
  by_cases h23 : b1 ≤ 25
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t49 b1 (by omega) h23⟩
  by_cases h24 : b1 ≤ 27
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t50 b1 (by omega) h24⟩
  by_cases h25 : b1 ≤ 30
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t51 b1 (by omega) h25⟩
  by_cases h26 : b1 ≤ 34
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t52 b1 (by omega) h26⟩
  by_cases h27 : b1 ≤ 59
  · exact ⟨b1 + 1, 61 - 1, by omega, by omega, tRange_spec t53 b1 (by omega) h27⟩
  exfalso; omega

theorem not_valid {A : Finset (ZMod 61)} (hA : A.card = 6)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A :=
  not_isValidMod_T6 (by norm_num) hT hA hHT

end MinModulusGap.AHCert.T6N061
