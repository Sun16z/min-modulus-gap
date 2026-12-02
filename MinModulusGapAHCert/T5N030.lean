import MinModulusGapAHCore

/-! A-type conjecture, `n = 5`, `N = 30`: kernel-checked chunks. -/

namespace MinModulusGap.AHCert.T5N030

open MinModulusGap.C7Defs MinModulusGap.AHDefs MinModulusGap.AHCore

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem t0 : checkTRange 30 5 1 28 = true := by decide +kernel

theorem hT : ∀ b1 b2, 0 < b1 → b1 < b2 → b2 < 30 →
    ∃ lo hi, lo ≤ b2 ∧ b2 ≤ hi ∧ checkT 30 5 b1 lo hi = true := by
  intro b1 b2 h1 h12 h2
  by_cases h0 : b1 ≤ 28
  · exact ⟨b1 + 1, 30 - 1, by omega, by omega, tRange_spec t0 b1 (by omega) h0⟩
  exfalso; omega

theorem not_valid {A : Finset (ZMod 30)} (hA : A.card = 5)
    (hHT : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → 2 • (a - b) ≠ 0) : ¬ IsValidMod A :=
  not_isValidMod_T5 (by norm_num) hT hA hHT

end MinModulusGap.AHCert.T5N030
