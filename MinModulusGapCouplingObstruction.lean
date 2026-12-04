import MinModulusGapEvenBounds

/-!
# A counterexample to singleton-only doubling control

At modulus 50, the tuple (0,1,8,21,35,39) is dissociated at its first anchor,
has no order-two differences, and every doubled individual difference misses Sigma.
Its doubled-image excess has size 7 < 32/4. Full validity excludes this example
through a two-subset relation. All finite computations are checked by the kernel.
-/

open Finset
namespace MinModulusGap.CouplingObstruction
open EvenBounds

def exampleTuple : Fin 6 → ZMod (2 * 25) := ![0, 1, 8, 21, 35, 39]

theorem example_subset_sums_injective : Function.Injective (ssum exampleTuple) := by
  decide +kernel

theorem example_no_two_torsion_diff :
    ∀ r s : Fin 6, r ≠ s → 2 • (exampleTuple r - exampleTuple s) ≠ 0 := by
  decide +kernel

theorem example_singleton_doubles_miss :
    ∀ i : Fin 5, ∀ S : Finset (Fin 5), 2 • diff exampleTuple i ≠ ssum exampleTuple S := by
  decide +kernel

theorem example_excess_card : (TwoSigma exampleTuple \ SigmaSet exampleTuple).card = 7 := by
  decide +kernel

theorem example_coupling_cards :
    (DoublingHitSubsets exampleTuple).card = 20 ∧
    (HalfTurnHitSubsets exampleTuple).card = 24 ∧
    (DoublingHitSubsets exampleTuple ∪ HalfTurnHitSubsets exampleTuple).card = 30 := by
  decide +kernel

theorem example_two_subset_relation :
    2 • ssum exampleTuple {0, 1} = ssum exampleTuple {1, 2, 4} := by
  decide +kernel

theorem example_not_valid : ¬ ValidTuple exampleTuple := by
  intro hv
  have h := TypeAStructure.doubling_hit_card_bound exampleTuple hv
    {0, 1} {1, 2, 4} (by simp) example_two_subset_relation
  norm_num at h

end MinModulusGap.CouplingObstruction
