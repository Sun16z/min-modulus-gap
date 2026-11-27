import MinModulusGap
import MinModulusGapN5
import MinModulusGapN6

/-!
# Transitive Axiom Audit for `MinModulusGap`

Run `lake build MinModulusGap MinModulusGapN5 MinModulusGapN6 && lake env lean CheckAxioms.lean` to verify that
every headline theorem and key lemma depends strictly on the three standard
Lean axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorryAx` or
custom axioms.
-/

#print axioms MinModulusGap.level_drop
#print axioms MinModulusGap.layer_exit_sum_le
#print axioms MinModulusGap.erdos_moser_d_to_one
#print axioms MinModulusGap.abelian_fourier_gap_raw
#print axioms MinModulusGap.abelian_quadratic_gap_of_badChars_le_two
#print axioms MinModulusGap.cyclic_min_modulus_quadratic_gap
#print axioms MinModulusGap.odd_order_abelian_gap
#print axioms MinModulusGap.abelian_mgf_gap_of_badChars_le_two
#print axioms MinModulusGap.cyclic_min_modulus_mgf_gap
#print axioms MinModulusGap.odd_order_abelian_mgf_gap
#print axioms MinModulusGap.no_two_torsion_diff_two_ge_three
#print axioms MinModulusGap.no_two_torsion_diff_three_ge_seven
#print axioms MinModulusGap.no_two_torsion_diff_linear_gap
#print axioms MinModulusGap.iterated_two_torsion_reduction
#print axioms MinModulusGap.non_elem2_abelian_gap
#print axioms MinModulusGap.cyclic_min_modulus_three
#print axioms MinModulusGap.cyclic_min_modulus_four
#print axioms MinModulusGap.N5.not_isValidMod_five
#print axioms MinModulusGap.cyclic_min_modulus_five
#print axioms MinModulusGap.N6.not_isValidMod_six
-- Uses `native_decide` for the 18 facts `check N = true` (N = 42..59): besides the standard
-- axioms it lists one `check_N._native.native_decide.ax_…` axiom per call.
#print axioms MinModulusGap.cyclic_min_modulus_six
