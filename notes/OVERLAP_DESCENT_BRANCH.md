# Overlap with the `descent` branch of jarfo/min-modulus

Checked 2026-12-05 against `jarfo/min-modulus` branch `descent`, head
`2d552a8` (2026-10-09). Their `PROVE2ME.md` warns that the recorded gate
status may lag the Prove2Me server, so newer work may exist there.

## The two reductions side by side

**Theirs** (`MinModulus/GlobalRoadmap.lean`, `global_lower_bound_of_deleteStep`):
Conjecture 1 follows from three open gates (their README: "0/3 closed").

| Gate | Lean name | Statement |
|---|---|---|
| G1 | `CriticalRangeDeleteStep` (or `CriticalRangeCommonTouchedHalfWitnesses`) | a valid `(n+1)`-tuple mod `2^(s+1) q`, strictly below the stratum endpoint, gives a valid `n`-tuple mod `2^s q` |
| G2 | `OddStratumLowerBound` | odd `N` admitting a valid `n`-tuple has `N ≥ 2^n − 1` |
| G3 | `ExceptionalLiftObstruction` | for `n` not a power of two, no valid `n`-tuple mod `2 · globalBound (n − 1)` |

**Ours** (`MinModulusGapReduction.lean`, `MinModulusGapRigidity.lean`):

* `conjecture_of_typeA_and_critical`: Conjecture 1 follows from `WeakTypeA`
  (a half-turn-free valid `s`-subset of `ZMod M` has `2^s ≤ M + 2`) and the
  critical-modulus statement `hC`.
* `conjecture_of_typeA_and_rigidity`: `hC` follows, under `WeakTypeA`, from
  Mersenne rigidity (`s ≥ 5`) and even rigidity (`m ≥ 5`). For `n ≤ 8` it
  follows from the exact values `N_min(n)`.

## Item by item

| # | Item | Ours | Theirs | Verdict |
|---|---|---|---|---|
| 1 | Fold along a half-turn pair | `cyclic_fold`, `descent` | `pair_descent`, `deletion_descent` (`Descent.lean`) | Same. Not new (Fonollosa said so). |
| 2 | Critical modulus | `hC`: `N = 2^n − 2^(⌊log₂ n⌋+1)`, `n` not a power of two | G3: `N = 2 (2^(n−1) − 2^⌊log₂(n−1)⌋)` | **Same obligation.** For `n` not a power of two, `⌊log₂(n−1)⌋ = ⌊log₂ n⌋`, so the two moduli are equal. |
| 3 | The non-G3 part | `WeakTypeA` | G1 + G2 | **Different split.** `WeakTypeA` on odd `M` implies G2: an odd group has no order-two element, so every set is half-turn-free, and `2^s ≤ M + 2` with `M` odd gives `M ≥ 2^s − 1`. We never use G1: sets with a half-turn pair are folded unconditionally, and half-turn-free sets are bounded by `WeakTypeA`. `WeakTypeA` is Fonollosa's A-type conjecture, so the conjecture itself is not ours. Only the use of it in place of G1 + G2 is. |
| 4 | Reduction of G3 | `chain`, `mersenne_no_overfold`, `even_construction_affine_no_lift`: under `WeakTypeA` and the two rigidity statements, a critical set is forced to be an iterated lift of the binary set, and such a lift cannot reach the critical modulus | G3 is closed only for tuples that already contain an SI prefix (`SILiftCover`, `SIExtensionBound`, `SITwoExtension*`, `SIMultiplier*`). Their README: "G3 remains open for arbitrary tuples without such a lifted SI prefix." | **Our forced chain looks new.** It supplies the missing extraction step, conditional on rigidity. The final exclusion step (an SI lift has a full sumset at the G3 modulus, `exists_multiset_sum_of_si_lifts`) parallels our `mersenne_no_overfold`. |
| 5 | Mersenne rigidity (a valid `s`-set mod `2^s − 1` is affine binary) | assumed (`s ≥ 5`) | no unconditional theorem. All their rigidity results assume an SI prefix or affine doubling closure (`exists_unit_affine_fixed_of_valid_*`). | **Open on both sides.** |
| 6 | Even rigidity at `2 (2^m − 1)` | assumed (`m ≥ 5`, half-turn-free) | `StratumOneClassify.lean` (2026-10-09): if the `d`-block reduces mod `2^d − 1` to the SI block, the tuple is either the reflected family (rigid) or contains an antipodal pair | **Partial overlap.** Under their block hypothesis, their theorem gives our even rigidity, because only the reflected branch is half-turn-free and the reflected family is our `evenCandidate`. Without the block hypothesis, both sides face the same extraction gap. |
| 7 | Unconditional `(23/16)·2^(n−1)` bound; kernel-only `N_min(7) = 124` | proved | not present | New (Fonollosa confirmed). |
| 8 | Two-chain sets | `MinModulusGapTwoChain.lean` (`chainSet` valid mod `5 (2^m − 1)`) | `TwoChain*.lean` (two-chain relations and joins inside G3) | Same theme. The overlap of the precise statements was not checked. |

## Summary for correspondence

* **Equivalent:** the critical modulus is exactly their G3. The fold is
  theirs.
* **New in our approach:** replacing G1 + G2 by `WeakTypeA`, with G2 as its
  odd special case. Also the forced descent chain, which reduces G3 to
  Mersenne rigidity plus even rigidity. This is the "extraction" step their
  README lists as missing.
* **Shared bottleneck:** both programs need a classification of extremal
  sets with no structural hypothesis. For us this is Mersenne rigidity and
  even rigidity. For them it is SI-prefix extraction. Mersenne rigidity is
  the base case of both.
