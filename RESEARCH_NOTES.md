# Research Notes: Breaking Past `1.4` (`45/32 · 2^(n-1)`), Local Subgroup Packing, Barriers, and Path Toward `3/2` and `2`

This note records our progression from `1 / √(n - 1)` through `9/8`, `5/4` (`v3.0.0`), `4/3` (`v4.0.0`), and `11/8` (`v5.0.0`) to **breaking past `1.4` with the unconditional `45/32 · 2^(n-1)` (`1.40625`, 81.25% of the gap to `3/2`, `v6.0.0`)** in `MinModulusGapFortyFiveThirtySeconds.lean` + `MinModulusGapSubgroupPacking.lean`, and maps the exact obstructions toward `(3/2) · 2^(n-1)` and Fonollosa's cyclic conjecture `2^n - 2^(⌊log₂ n⌋)`.

---

## 0a. The `v6.0.0` Breakthrough: Breaking Past `1.4` (`11/8 → 45/32`) & Local Subgroup Packing

In `MinModulusGapFortyFiveThirtySeconds.lean` + `MinModulusGapSubgroupPacking.lean` (**134 audited declarations**, 20 library modules):
1. **`(1, 1)` Directions (`2a_i + a_u = a_v`) Upgraded to `23/16 = 1.4375`** (`case_two_smul_one_one_twentythree_sixteenths`):
   Reduced `2 × 2` blocks `{(2,0),(2,1),(3,0)}` on `Q_00` and `{(0,2),(1,2),(0,3)}` on `Q_11` (3-line injectivity via `ssum_injective`, exceptions `4a_i = a_u` and `3a_i + a_v = 0` closed directly with `L + Δ = 3`) yield `6/8 + 6/8 + 2/8 = 14/8 = 7/4` on `2|E|/h` (`23/16 = 1.4375`, zero direction switching).
2. **No-Small-Pairs Branch Upgraded to `45/32 = 1.40625`** (`case_no_small_b00_fortyfive_thirtyseconds`):
   Combining `card_cd1Pairs22_le_three` with `160 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) ≤ 288` yields total penalty `≤ 304 h` (`45/32 = 1.40625`, and `23/16` whenever `k = 0`).
3. **Exact Single-Direction Tight Primal at `45/32`**:
   Red-team analysis confirms `c(0,0) = 11/32, c(0,2) = 1/4, c(2,0) = 1/4` (`∑ L = ∑ Δ = 13/16`) is the exact tight primal for the single-direction `K = 4` 5-block LP with `k ∈ {1, 2, 3}` `(2, 2)` pairs; pushing past `45/32` to `23/16` and `3/2` now focuses on **multi-direction `(L, D)` coupling** (combined with the newly formalized `MinModulusGapSubgroupPacking.lean` constraints).

---

## 0. The `v5.0.0` Foundation: Exact `(L, D)` Conservation Law & Universal `2 × 2` Bollobás Blocks (`4/3 → 11/8`)

In `MinModulusGapElevenEighths.lean`, we replace `Master A'/B'`, `orbitPot`, `wDist`, and `Fin 6` casework with a much cleaner, lossless framework:
1. **Exact `(L, D)` Global Conservation Law (`sum_holeLen_le_excess`, `sum_defect_eq_sum_holeLen`)**:
   For each `S ∈ H_0(i)`, define `L(S) ≥ 0` (hole run length), `T(S) ∈ H_0(i)` (`(L(S)+2)a_i + Φ(S) = Φ(T(S))`), and `Δ(S) := (|S| + L(S)) - |T(S)| ≥ 0`. Because `T` permutes `H_0(i)`, **`∑ Δ(S) = ∑ L(S) ≤ |G| - 2^m`** identically!
2. **Universal `2 × 2` Symmetric Bollobás Blocks (`gridBlock_bollobas`)**:
   Every `2 × 2` block `{L_0, L_0+1} × {D_0, D_0+1}` is a single disjoint, mutually cross-intersecting symmetric Bollobás family (since `k + δ = D + 2` is independent of `L`).
3. **Small-Order Sharp Theorems**: `3a_i = 0 ⇒ 3/2`, `4a_i = 0 ⇒ 3/2`, `5a_i = 0 ⇒ 15/8 > 3/2`.
4. **5-Case Closure for `ord(a_i) ≥ 6`**: `(1,0) ⇒ 3/2`, `(0,1) ⇒ 23/16`, `(1,1)` in `(1,1) ⇒ 3/2`, `(1,1)` in `(0,0) ⇒ 11/8`, and no small pairs in `B(0,0) ⇒ 11/8` via the exact 5-block integer dual certificate `192 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) ≤ 320` (with true `|δ| = 3` supremum `C(7, 5)/128 = 21/128`).

### New Red-Team Discoveries Mapping the Remaining Gap (`11/8 → 3/2`)
- **All-Directions-Isomorphic `(1, 1)`-Cycle Family**: `Z_14 [1, 9, 11]` (`m = 3`) and `Z_62 [1, 33, 35, 39, 47]` (`m = 5`, satisfying `2a_i + a_{i+1} = a_{i+2}` for all `i`) are genuine `NoTwoTorsionDiff` valid tuples where **every** direction is isomorphic and carries a `(1, 1)` pair (`|C_i| = 1/4` for all `i`). This falsifies any naive attempt to claim `∃ i, no (1, 1) pair`.
- **Single-Direction `(L, D)` Saturation Barrier (`93/64 = 1.453125`)**: With true supremum binomial ratios (`|δ| = 0,1: 3/8`, `|δ| = 2: 1/4`, `|δ| = 3: 21/128`, `|δ| = 4: 1001/8192`), the `2 × 2` symmetric Bollobás LP gives `11/8` (`s ≥ 3`), `93/64 = 1.453125` (`s ≥ 5`), and **`193/128 = 1.5078125 > 3/2`** (`s ≥ 7`).
- **Non-Uniform Skew Bollobás (Frankl) is FALSE**: Self-red-teamed against `Fonollosa Z_60 i=2` (`({0}, {3})` + `({3, 4}, ∅)` has weight `1/2 + 1 = 3/2 > 1`). Only **symmetric** `2 × 2` Bollobás blocks are valid.
- **Cross-Direction `(L, D)` Hook for `(1, 1)` Directions**: For `2a_i + a_u = a_v`, `(Q_11, 0, 2) ⊔ (Q_11, 1, 2) ⊆ C_v ∩ {u ∉ S_v}` directly links `Q_11` to direction `v` (`91/64 = 1.421875` even before direction switching).
- **Local Subgroup Packing & Minimal Counterexample Structure (`MinModulusGapSubgroupPacking.lean`)**:
  - Arbitrary-difference re-anchoring (`reanchor_difference`) upgrades our order-3 (`3/2`), order-4 (`3/2`), and order-5 (`15/8 > 3/2`, strictly stronger than `25/16` and `325/192`) theorems to **any** pair `g r - g s`.
  - `local_subgroup_packing_of_lt_two_pow`: whenever `|⟨a_i : i ∈ I⟩| < 2^(|I| + 1)`, at most one translate of `P_I` fits per coset, giving `|H_I| · 2^(m - |I|) ≤ |G|`.
  - Consequently, in any minimal counterexample to the `3/2` bound, every nonempty proper `I ⊂ Fin m` satisfies `|H_I| ≥ 2^(|I| + 1)`, every `m - 1` differences generate `G`, every `m - 2` differences have index `≤ 2`, and no surjective quotient `φ : G →+ Q` (`|Q| ≥ 3`) can put `n - 2` tuple entries in one fiber.
- **No-Go Barrier 5 (Unconditional Order-2 Translation Overlap `≤ 1/2` is FALSE)**:
  In `ZMod 34`, `(0, 1, 4, 6, 16)` is valid with `NoTwoTorsionDiff`, yet its 16-element subset-sum cube `P` satisfies `|P ∩ (P + 17)| = 10 > 8`. (Independently verified; rules out any unconditional `≤ 1/2` overlap claim for order-2 group elements.)

---

## 1. How the `81/64` Single-Direction Ceiling Was Broken (`v4.0.0`: `5/4 → 4/3`)

In `v3.0.0`, single-direction symmetric Bollobás treated `CD1Pairs` and `A1pPairs` as **separate** families, allowing each to saturate near `5/16` simultaneously (`|E|/2^(m-1) = 17/32`, i.e. `81/64 = 1.265625`), and left the `(1, 1)` pair `2aᵢ + aᵤ = aᵥ` capped at `5/4`.

**Key Discoveries (`MinModulusGapFourThirds.lean`)**:
1. **Joint Bollobás (`jointPairs_bollobas`) + Sharpened Master A'/B' (`master_ineq_A'`, `master_ineq_B'`)**:
   `CD1Pairs g i` and `A1pPairs g i` are disjoint and **mutually cross-intersecting**, forming a single Bollobás family `JointPairs g i` on `Fin m \ {i}`. Splitting `CD1 = C ⊔ D1` yields `2^m ≤ 2|C| + |D1| + |A1p| + 2|E|` (`master_ineq_A'`) and `2^m + 2|Age2| ≤ 2|C| + |D1| + 3|E|` (`master_ineq_B'`), immediately breaking the `81/64` ceiling on all non-`(1, 1)` directions (pushing `(0, 1)` to `11/8`, `(2, 1)/(1, 2)` to `43/32`, and `|CD1Pairs22| ≤ 2` to `4/3`).
2. **Super-Age2 (`super_age2_mem`)**:
   Every `(A, B) ∈ CD1Pairs g i` forces not only `Q_00(A, B)`, but every `S ∈ HalfSubsets i` with `Disjoint S B ∧ ¬ A ⊆ S` into `Age2Subsets g i` (density `(2^|A| - 1) / 2^(|A| + |B|)`).
3. **Universal Multi-Direction Shortest-Path Potential `wDist` & `Q_11` Weight-2 Coupling (`wDist_q11_le_excess`, `coupled_q11_q01_ineq`)**:
   When `2aᵢ + aᵤ = aᵥ` (`4aᵢ ≠ 0`), defining a shortest-path potential `wDist : G → ℕ` using shifts `+aᵢ` and `+aᵥ` harvests **weight 2** on `Q_11 = {S ∈ HalfSubsets i : u ∈ S ∧ v ∈ S}` (`2|Q11| + |D1 ∩ Q01| + 2|D2 ∩ Q01| + |A1le ∩ Q01| ≤ |E|`). Coupled with the reduced joint Bollobás bound on `Q_01` (`card_q01_weighted_le_seven_thirtyseconds`, `≤ 7/32`), this turns the `(1, 1)` bottleneck into an upper bound on `|Q11 \ Exit|`.
4. **`i → v` Double-`(1, 1)` Direction Switching (`case_both_one_one_four_thirds`)**:
   Switching from direction `i` to direction `v` either closes `4/3` immediately on `v`, or exposes a second `(1, 1)` pair `2aᵥ + a_w = a_z`, where the `≤ 5`-element coordinate set `K = {i, u, v, w, z}` forces `16|Q11 \ Exit| ≤ 3·2^(m-1)` and closes `171/128 > 4/3`!
5. **Pure-Kernel `Fin 6` Four-Branch Audit for `|CD1Pairs22| = 3` (`case_cd1Pairs22_eq_three_four_thirds`)**:
   Any three distinct `(2, 2)` pairs have union `U` of size `≤ 6`. Pure-kernel `decide` (`checkAll3Cliques6_true`, 404 ordered compatible triples, 0 failures) closes every triple via 4 branches: `killedTriple6` (188), `age2Ok6` (160, `32|Age2| ≥ 11·2^(m-1)`), `disjointA_clique4` (32, `|CD1Pairs33| ≤ 4`), and `orbit0_bound4` (24, `|CD1Pairs33| ≤ 4`, giving `683/512 > 4/3`).

---

## 2. Earlier Single-Direction Foundation (`v3.0.0`: `1/√n → 9/8 → 5/4`)

1. **Multi-Step Level-Drop (`multi_step_level_drop`)** + **Global Orbit Potential `orbitPot`**: exact `|Aᵢ|` cancellation (`|Dᵢ| ≤ |E|`) gives `9/8 · 2^(n-1)` in one page (`MinModulusGapConst.lean`).
2. **Five-Way Partition + Order-4 Bonus (`3/2`) + No-4-Clique `(2, 2)`**: gives `5/4 · 2^(n-1)` unconditionally and `3/2 · 2^(n-1)` whenever `4·aᵢ = 0` (`MinModulusGapFiveFourths.lean`).

---

## 3. Next Frontiers: Pushing From `4/3` to `3/2` (Sharp General Abelian) and Past `3/2` (Cyclic)

- **Exact General-Abelian Ceiling (`MinModulusGapHighMult.lean`, `sharp_three_halves_non_elem2`)**:
  `G = ZMod 3 × (ZMod 2)^(n - 2)` of order `3 · 2^(n - 2) = (3/2) · 2^(n - 1)` carries an explicit `ValidTuple` for every `n ≥ 2`. No theorem using only general non-elementary-2 abelian group axioms can exceed `(3/2) · 2^(n - 1)`.
- **Infinite-Family Sharpness (`MinModulusGapT6.lean`)**:
  For every `n ≥ 2` with 2-torsion quotient length `1 ≤ t ≤ 6`, `|G| ≥ (3/2) · 2^(n - 1)` (`two_torsion_reduced_three_halves_gap_le_six`).
- **Remaining Gap (`4/3 → 3/2`, excess `1/3 → 1/2`)**:
  In `Master A'`: `2^m ≤ 2|C| + |D1| + |A1p| + 2|E|`, if `|C| = |D1| = |A1p| = 0`, we ALREADY get `2|E| ≥ 2^m`, i.e. **`|G| ≥ (3/2) · 2^m`**!
  Why did our `4/3` proof stop at `4/3` instead of `3/2`? Because a single direction `i` with `2|C_i| + |D1_i| + |A1p_i| = (1/3) · 2^m` (for instance, high-degree `(3, 3)` / `(4, 4)` same-layer pairs, or a chain of `(1, 1)` pairs `2aᵢ + aᵤ = aᵥ`) can still satisfy `JointPairs` locally in one direction. Reaching `3/2` requires **multi-direction coupling across `E_i ∩ E_j` / multi-direction `wDist` over all `m` shifts** (or proving that averaging `2|C_i| + |D1_i| + |A1p_i|` over directions `i` forces larger multi-direction hole coverage `|⋃_i E_i|`).
- **Past `3/2` (Cyclic Groups Only)**:
  Once `3/2` is reached, any bound exceeding `3/2` must exclude `ZMod 3 × (ZMod 2)^(n-2)` (e.g. via cyclic structure or Fourier anti-correlation `η < 1/4` in `MinModulusGapHighMult.lean`).

---

## 4. Earlier No-Go Barriers (Still Valid for Black-Box Methods)

1. **Barrier 2 (Bare Kneser / Generic Sumset Bounds on `Q_k + P_{≤ m/2 + 1 - 2k}`)**: `a_j = 2^j` in `ZMod p` (`p > 2^(m+2)`).
2. **Barrier 3 (Non-Commutative Multi-Direction Level-Drop DAGs)**: ignoring `Tᵢ Tⱼ = Tⱼ Tᵢ` allows `|E| = Θ(2^m / √m)`.
3. **Barrier 4 (Pure Dissociated-Set Fourier Energy Bound `η ≤ 1 - δ`)**: `a_j = 2^j` in `ZMod(2^m + 1)` has `η → 1`, whereas valid Fonollosa sets have `η ≈ 0.24–0.31`.

---

## 5. Multi-Model Adversarial Red-Team Protocol

Every new theorem is red-teamed by an independent adversarial subagent + Python exact-DP falsifier before Lean formalization:
- In `v4.0.0`, the red-team subagent caught a real gap in reusing `excess_ge_of_three_smul_eq_diff` for `(0, 1)` (only gave `5/4`, fixed to `11/8` via `JointPairs`) and 3 Lean formalization edge-case traps (`m = 4` `ℕ`-subtraction, `w, z` overlap cases, `Fin 6` injectivity), all resolved before compiling.

---

## 6. (v10) The rigidity hypotheses as subset-sum covering problems

`MinModulusGapRigidity.conjecture_of_typeA_and_rigidity` reduces Conjecture 1 to the weak A-type
conjecture plus two rigidity statements. Computer checks (`experiments/rigidity_tiling/`) connect
both rigidity statements to the published theory of reconstructing a set from its subset sums.

**Mersenne case (`M = 2^s − 1`).** Call an `s`-subset of `Z/M` a *near-tiling* if its `2^s`
subset sums cover every residue (necessarily one residue twice).
* For `s = 3, 4, 5` the near-tilings are exactly the signed dilations `λ·{±1, ±2, …, ±2^(s−1)}`
  (8, 16, 96 sets). Only the all-same-sign ones are valid.
* This classification should follow in general from Glaudo–Kravitz, *Reconstructing a set from its
  subset sums: 2-torsion-free groups* (Discrete Analysis 2024, arXiv:2305.11062). For odd moduli,
  sets with the same subset-sum multiset (up to translation) differ by sign flips and dilations of
  `{1, 2, …, 2^(k−1)}`, where `k` is the order of 2 up to sign. Here `k = s`. The modular
  Erdős distinct-subset-sums paper of Cambie–Gao–Kim–Liu (Acta Arith. 2025, arXiv:2308.03748) uses
  the same tool for `N = 2^n + 1, 2^n + 3`.
* Every valid set for `s = 3` and `s = 5` has a translate that is a near-tiling. The exception
  `{0, 1, 3, 10}` mod 15 (`s = 4`) does not, which is why Mersenne rigidity is stated for `s ≥ 5`.
* **Reformulation.** For `s ≥ 5`, Mersenne rigidity ⇐ "every valid `s`-subset of `Z/(2^s − 1)`
  has a translate whose subset sums cover `Z/(2^s − 1)`" (plus Glaudo–Kravitz and an elementary
  sign check).

**Even case (`M = 2(2^m − 1)`).** For `m = 3, 5`, every half-turn-free valid `(m + 1)`-set (8 and 36
sets with `0 ∈ A`) has a translate whose subset sums cover all `M` residues. Its parity classes have
sizes `1` and `m`. This matches Cambie–Gao–Kim–Liu Theorem 1.7 (`N = 2^n + 2`), where a
sumset-distinct set is "one odd element ∪ twice a smaller solution". Their Claim 6.2 (exactly one odd
element, via a parity/divisor count of subset sums) is the template for the missing step
"`min(#even, #odd) ≤ 1`", which the existing counting bounds of `MinModulusGapEvenBounds` are too
weak to give. With that step, even rigidity reduces to Mersenne rigidity at `m` via
`even_modulus_parity_decomposition` and a binary-weight argument that pins the odd element.

**Other leads checked.** The `trureturing` issue #20156 restates validity as a lattice condition
`L ∩ P = {0}` (`L` = kernel of the difference map, `P = {x : x_i ≥ −1, Σx_i ≤ 1}`), but it has no new
bounds. The Savchev–Chen structure theorem for long zero-sum-free sequences needs length `> N/2`, so
it does not apply (our sets have length about `log₂ N`).

### 6.1 Attempt at "exactly one odd element" (even rigidity)

* **Why Cambie–Gao–Kim–Liu Claim 6.2 does not transfer directly.** Their argument evaluates
  `∏(1 + x^{a_i})` at `x = −1`, and that needs the *exact* subset-sum covering of a sumset-distinct
  set. Valid sets are not known to have this covering. It is the open covering property of §6, so the
  method can only be used after that property is proved.
* **The target has a lot of slack.** `experiments/rigidity_tiling/balanced_search.c` finds the least
  even `N` with a half-turn-free valid `n`-set whose parity classes both have size `≥ 2`:
  `N = 20, 40, 78` for `n = 4, 5, 6`, about `1.25 · 2^n`, against the extremal `2^n − 2 = 14, 30, 62`.
  So "exactly one odd element" at `N = 2^n − 2` follows from the cleaner statement
  **balanced half-turn-free valid `n`-sets mod `2M` have `2M ≥ 2^n`**. Together with
  `even_modulus_parity_decomposition`, Mersenne rigidity and a binary-weight argument that pins the
  odd element, this would make even rigidity a consequence of Mersenne rigidity.
* **Half-turn target.** For `M` odd, a half-turn-free valid `B ⊆ Z/2M` is valid mod `M` after
  reduction exactly when no size-`n` multiset hits `ΣB + M`. Every such multiset moves an odd number
  of units between the parity classes. For the extremal sets at `14` and `62` there are exactly `n`
  such multisets (`halfturn_target.py`). This candidate invariant has not been exploited yet.


### 6.2 Testing the covering route to Mersenne rigidity

Programs: `experiments/rigidity_tiling/cover/` (`layer.c`, `distinct.c`, `centered.py`). Here `D(A)`
means the largest number of distinct subset sums over all translates `A + t`.

* **Distinct sums inside each layer are far too weak.** Validity implies that subsets of equal size
  have distinct sums: if `Σ_S = Σ_T` with `|S| = |T|`, then `A − S + T` is another size-`s`
  multiset with sum `ΣA`. But this layer condition alone does not force covering. Modulo 63
  (with `0 ∈ A`), 2,272,536 sets satisfy it, only 792 have a covering translate, and 36 are valid.
  So any proof of covering must use multisets with repeated elements.
* **Covering is an extremal phenomenon, not a general one.** A tempting single lemma would be
  "every valid `s`-set modulo an odd `M` has a translate with at least `2^s − 1` distinct subset
  sums". It would imply both the odd A-type bound and Mersenne rigidity. **It is false.** For
  `s = 5` the smallest value of `D(A)` over valid sets is 28, 29, 28, 29, 29, 30, 30 at
  `M = 35, 37, …, 49`. For `s = 6` it is 60 at `M = 75` and 57 at `M = 77`. Only at
  `M = 2^s − 1` do all valid sets reach `D(A) = M`. A proof of covering therefore has to use
  `M = 2^s − 1` exactly.
* **The Mersenne modulus is isolated.** Among odd moduli, valid `s`-sets (with `0 ∈ A`) exist at
  `M = 2^s − 1` and then not again until a clear gap has passed:
  * `s = 5`: valid sets at 31, none at 33, then valid sets at every odd `M` from 35 on (checked up
    to 49);
  * `s = 6`: valid sets at 63, none at 65, 67, 69, 71, 73, then valid sets at every odd `M` from
    75 on (checked up to 101).

  So the extremal sets are a *sporadic* family sitting below the generic odd threshold (35 ≈ 1.09·2^5,
  75 ≈ 1.17·2^6). This suggests a stability form of the odd A-type conjecture: a valid `s`-set
  modulo an odd `M` has either `M = 2^s − 1` and binary structure, or `M ≥ (1 + c)·2^s`.
* **Which translate.** If `gcd(s, M) = 1`, translating so that the sum is 0 (`t = −ΣA/s`) gives
  the covering translate for every valid set at `s = 5`. For such a centred set, covering is
  equivalent to `∏_{a ∈ A} 2cos(π j a / M) = ±1` for every `j ≢ 0 (mod M)`. For the binary set the
  product telescopes: `∏ 2cos(π j 2^i / M) = sin(2^s π j / M) / sin(π j / M) = (−1)^j`.
* **Doubling reformulation.** The binary set is invariant under `x ↦ 2x` modulo `2^s − 1`, and the
  orbit of a unit `u` under doubling is exactly `u·{1, 2, …, 2^(s−1)}`. So Mersenne rigidity is
  equivalent to: *some translate of a valid set is closed under doubling and is not a union of
  shorter orbits.*

**Takeaway.** Mersenne rigidity cannot be separated from the A-type bound through a covering lemma
that holds for all moduli. The most promising target is a stability theorem for odd moduli
(sporadic binary solution, or a gap of size `c·2^s`). Its equality analysis would give the A-type
bound and Mersenne rigidity together.

### 6.3 The gap after the Mersenne modulus, and a second extremal family

Data: `experiments/rigidity_tiling/cover/` (`casea_w9.c` counts canonical valid sets; `gap8_odd.txt`;
`two_chain.py`). Note: the old `A9_N50*.txt` overnight outputs (n = 9, N = 505–509, billions of
"valid" sets) are artefacts of a 320-bit bitset overflow in the first `casea.c` and are **invalid**.
Their examples fail validity. The `rigid9_*` runs used the corrected 576-bit `casea_w9`.

**Odd moduli.** For each `s` we list the odd `M` that carry a valid `s`-set:

| `s` | sporadic | none at | first odd `M` after the gap | `5(2^(s−2) − 1)` |
|---|---|---|---|---|
| 5 | 31 | 33 | 35 | 35 |
| 6 | 63 | 65 – 73 | 75 | 75 |
| 7 | 127 | 129 – 153 | 155 (1 class) | 155 |
| 8 | 255 | 257 – 313 | 315 (1 class) | 315 |

The first odd modulus after the gap carries a **unique** class (s = 7, 8), and it is the explicit
**two-chain set**

  `A = {0, 1, 3} ∪ {−5(2^k − 1) : 1 ≤ k ≤ s − 3}`  modulo  `M = 5(2^(s−2) − 1)`.

Its elements that are `≡ 0 (mod 5)` are 5 times a binary chain of length `s − 2` in the index-5
subgroup `≅ Z/(2^(s−2) − 1)`. The elements 1 and 3 lie in two further cosets. `two_chain.py`
confirms validity for `4 ≤ s ≤ 12`, and `M / 2^s → 5/4`. At `s = 4` it gives `{0, 1, 3, 10}` mod
15, which is exactly the non-covering exception of §6, because `5(2^2 − 1) = 2^4 − 1`. That explains
why Mersenne rigidity fails at `s = 4`.

**Even moduli (half-turn-free).**
* The sporadic values are `2^s − 2` (even construction, `s` even) and `2^s`, where the binary
  chain `{0, 1, 3, …, 2^(s−1) − 1}` is valid and half-turn-free.
* Then there is a gap: none at 130–142 for `s = 7`, and none at 66 for `s = 6`.
* The next ones are at 68 and 70 (`s = 6`) and at 144 (`s = 7`). For `s = 7` the value 144 is
  the binary chain again: the chain is valid exactly at
  `M ∈ {2^s − 2, 2^s − 1, 2^s, 2^s + 2^(s−3), …}`.

**Conjecture (odd stability).** For `s ≥ 5`, a valid `s`-set modulo an odd `M` has either
`M = 2^s − 1` (and is then binary, i.e. Mersenne rigidity), or `M ≥ 5(2^(s−2) − 1)`. In the
second case equality holds only for the two-chain set.

This is stronger than the odd A-type bound plus Mersenne rigidity, but it has a natural proof
shape: an index-`q` subgroup decomposition (compare `MinModulusGapMultipleHits`: `|T| + 2 ≤ q|S|`)
in which one coset carries a smaller extremal set. The extremal examples are exactly sets with a
binary chain in a subgroup of small index (`q = 1` for the Mersenne set, `q = 5` for the two-chain
set). That suggests an induction on `s` through subgroups.

### 6.4 Near-extremal valid sets are made of very few doubling progressions

A *doubling progression* is a set `c + u·{1, 2, 4, …, 2^(L−1)}`, i.e. a chain of the affine map
`x ↦ 2x − c`. Affine maps send doubling progressions to doubling progressions. Any two points
form one (`c = 2a − b`, `u = b − a`), so every `s`-set splits into at most `⌈s/2⌉` of them. Write
`P(A)` for the least number of doubling progressions that partition `A`
(`experiments/rigidity_tiling/cover/gp_pieces.py`, which reads the canonical classes produced by
`casea_all.c`).

| `s` | `M` | classes | `P(A)` histogram | trivial bound `⌈s/2⌉` |
|---|---|---|---|---|
| 7 | 127, 128 | 1, 1 | 1 | 4 |
| 7 | 144 | 4 | 1: 1, 2: 3 | 4 |
| 7 | 155, 157, 161, 163 | 1, 4, 5, 4 | all 2 | 4 |
| 7 | 159 | 5 | all 1 | 4 |
| 8 | 255, 256 | 1, 1 | 1 | 4 |
| 8 | 315, 317 | 1, 5 | all 2 | 4 |
| 8 | 319 | 7 | all 1 | 4 |

(For `s = 6` the bound 3 is reached at `M = 70` and from `M = 81` on.)

So up to about `1.25·2^s`, every valid set we have found is one or two doubling progressions. That
includes prime moduli such as 157, 163 and 317, where no subgroup decomposition exists. For example
`{0, 1, 3, 7, 15, 94, 125}` mod 157 is `−1 + ({1, 2, 4, 8, 16} ∪ −31·{1, 2})`. A single
progression is valid at `M = 2^s + 2^(s−2) − 1` (79, 159, 319; all 5 classes at 159 and all 7 at
319). The two-chain set of §6.3 is `(−1 + {1, 2, 4}) ∪ (5 − 10·{1, 2, …, 2^(s−4)})`.

**Structural conjecture.** There is `c > 0` such that every valid `s`-set modulo `M < (1 + c)·2^s`
is a union of at most two doubling progressions. For a modulus this small, the A-type bound and
both rigidity statements would then reduce to explicit, finite-parameter checks on one- and
two-progression sets.

**Overnight check in progress.** `s = 9`, odd `M = 513 … 635`. The prediction from §6.3 is that
`M = 513 … 633` carry no valid set and `M = 635` carries exactly one class (the two-chain set).

### 6.5 A proved lemma for one progression, and why doubling progressions appear

**Lemma (single progression, proved).** Let `s ≥ 4`, `B = {1, 2, 4, …, 2^(s−1)}` and `M = 2^s + d`
with `1 ≤ d < 2^(s−3)`. Then `B` is not valid modulo `M`, and hence neither is any `u·B + t` with
`u` a unit.

*Proof.* `ΣB = 2^s − 1 ≡ 2^(s+1) + d − 1 (mod M)`. Take four copies of `2^(s−1)` together with the
binary digits of `d − 1`. Since `d − 1 ≤ 2^(s−3) − 2` has at most `s − 4` binary digits, this is a
multiset of at most `s` elements of `B`, with integer sum `2^(s+1) + d − 1`. Splitting a term
`2^k` (`k ≥ 1`) into two copies of `2^(k−1)` keeps the sum and adds one term. The all-ones
multiset has more than `s` terms, so splitting reaches exactly `s` terms. The resulting size-`s`
multiset hits `ΣB` modulo `M`, and it differs from `B` because its integer sum differs. ∎

The bound is sharp (`single_gp.py`, `4 ≤ s ≤ 11`): near `2^s`, `B` is valid exactly at
`M = 2^s − 2, 2^s − 1, 2^s` and then next at `2^s + 2^(s−3)`. At that value `d − 1` has `s − 3`
digits and the witness would need `s + 1` terms. So **for one progression the gap above `2^s` is
proved**, and its exact length is `2^(s−3)`. (For the general structural conjecture the remaining
case is two progressions, a two-parameter family.)

**Why doubling progressions.** Validity says that no size-`h` multiset with *distinct* elements
(a subset) shares its sum with any other size-`h` multiset. So every coincidence `P ~ Q` must have
a repeated element on both sides. In size 3, after cancelling common elements (which would leave a
forbidden size-2 coincidence), the only allowed shapes are
* `{a, a, d} ~ {b, b, b}`: `d + 2a = 3b`, i.e. `(a, b, d)` is a doubling triple `c + u·{1, 2, 4}`;
* `{a, a, b} ~ {c, c, d}`: `2a + b = 2c + d`;
* `{a, a, a} ~ {b, b, b}`, which needs `3 | M`.

So doubling progressions are chains of the cheapest coincidences that validity allows.
`rel3.py` counts size-3 coincidences per canonical class:

| `s` | `M` | per class |
|---|---|---|
| 7 | 127 (Mersenne) | 21 (7 doubling, 14 two-pairs) |
| 7 | 155 | 17 |
| 7 | 157, 159, 161, 163 | 13, 16, 13, 13 |
| 6 | 75, 77, 79, 81 | 12, 9.5, 10.3, 8.8 |
| 6 | 95, 101 | 6.8, 6.3 |

Near-extremal sets are saturated with the allowed low-order coincidences, and the count falls as
`M` grows. This is the shape of an *inverse theorem* (in the spirit of Freiman): small modulus ⇒
many allowed coincidences ⇒ doubling structure. That is a plausible route to the structural
conjecture of §6.4.

*Correction (s = 9 gap run).* `casea_w9` holds residues in 576-bit sets, so its results for
`N > 576` are invalid. A first run reported a spurious 1.3·10^8 classes at `N = 635`. The programs
now refuse `N > 64·W`. The results for `N = 513 … 547` (all 0) are within range and stand. The rest,
including 635, is being rerun with `casea_w11` (704 bits).

### 6.6 Outside reviews (Gemini, Codex) and what survived checking

Both reviews worked from `experiments/handoff/BRIEF_gap_structure.md`. We checked their claims.

**Confirmed.**
* *One-variable methods cannot see validity* (Gemini). `{1, 2, 4, 8}` and `{1, 2, 4, 7}` mod 15
  have the same subset-sum distribution up to translation by 7, but only the first is valid. So
  `∏(1 + x^a)`, character sums and Riesz products alone cannot prove Mersenne rigidity. The size of
  the multiset has to be tracked, with a second variable `y`.
* *Binary-carry identity* (Codex). With `F_A(y, x) = ∏(1 + y x^a)` and
  `H_A(y, x) = ∏(1 − y x^a)^(−1)` in `Z[Z/M][[y]]`,
  `H_A(y, x) = F_A(y, x) · H_A(y², x²)`. Iterating this writes each multiplicity in binary.
  Validity becomes: the only solution of `Σ_j 2^j |S_j| = s`, `Σ_j 2^j ΣS_j ≡ ΣA`
  (`S_j ⊆ A`) is `S_0 = A`, `S_j = ∅` for `j ≥ 1`. This keeps doubling, multiplicity and length
  together, which matches the doubling-chain structure. It is a reformulation, not yet a bound.
* *Anchor subset sums* (Gemini). For `b ∈ A`, the subset sums `Σ_b` of `D_b = (A − b) \ {0}` are
  pairwise distinct (`2^(s−1)` of them). Padding the smaller subset with copies of `b` would give a
  forbidden coincidence. If `x, y ∈ D_b` with `2x + y = 0` (a doubling triple), then half of the
  translates `Σ(S) − x`, `S ⊆ D_b \ {x}`, fall back into `Σ_b`. Two relations `2x + y₁ + z₁ = 0`
  and `2x + y₂ + z₂ = 0` with the same `x` cannot coexist, because `y₁ + z₁ = y₂ + z₂` is forbidden.
* *Scope of the two-progression conjecture* (Codex). `s = 6`, `M = 70 < 1.25·2^6` needs 3
  progressions, so the conjecture of §6.4 must be stated for odd `M` (or for `s ≥ 7`, or with
  `c ≤ 3/32`).

**Refuted by data.** Gemini's dichotomy "fallback ratio `|E_b(x)|/2^(s−2) ≥ 1/2` iff `x` is in a
doubling triple, and `≤ 1/4` otherwise" is false (`anchor_fallback.py`). With a triple the ratio is
always exactly `1/2`. Without one it reaches `0.469`, and even `0.562` (s = 6, M = 64, 95;
s = 7, M = 157; s = 8, M = 317). So fallback mass does not detect doubling triples. The one-step
signed union `Σ_b ∪ ⋃_x (Σ_b − x)` covers `0.93–1.00` of `Z/M` near the extremum (all of it at
`M = 2^s − 1`), but a lower bound for its size would already be the hard part.

**Agreed next targets.**
1. Prove that the two-chain set `{0, 1, 3} ∪ {−5(2^k − 1)}` is valid modulo `5(2^(s−2) − 1)` for
   every `s ≥ 4`. Use reduction mod 5 to fix the numbers `(n₁, n₃)` of copies of 1 and 3 (with
   `n₁ + 3n₃ ≡ 4 mod 5`), then a binary-representation argument for the chain inside the index-5
   subgroup `≅ Z/(2^(s−2) − 1)`. This is a general construction theorem and can be formalised.
2. The gap for two progressions, via a short vector `p + qu ≡ 0 (mod M)` (Dirichlet/Minkowski) for
   the ratio `u` between the two chains (Gemini, direction 2).
3. Use the binary-carry form of validity to find which zero coefficients force a chain to continue.

### 6.7 Theorem: the two-chain set is valid for every `s ≥ 4` (proved in Lean: `MinModulusGapTwoChain.chainSet_valid`)

**Theorem.** Let `m ≥ 2`, `s = m + 2`, `M = 5(2^m − 1)`. Then
`A = {0, 1, 3} ∪ {−5(2^k − 1) : 1 ≤ k ≤ m − 1}` is a valid `s`-subset of `Z/M`.

*Normalisation.* Validity is preserved by affine maps `x ↦ ux + t` with `u` a unit. The map
`x ↦ −(x − 5)` sends `A` to
  `A' = {2, 4} ∪ {5·2^k : 0 ≤ k ≤ m − 1}`,  and `ΣA' = 6 + 5(2^m − 1) ≡ 6 (mod M)`.
These `s` elements are distinct: 2 and 4 are nonzero mod 5, and the `2^k` are distinct
mod `2^m − 1`.

*Cyclic weight lemma.* Work in `Z/(2^m − 1)`, where `2^m ≡ 1`. Suppose a multiset of `T` powers
`2^k` (`0 ≤ k < m`) sums to `r`. Repeatedly replace a repeated pair `2^k + 2^k` by
`2^(k+1 mod m)`. This keeps the residue and lowers the count by one, and the count never reaches
0 from `T ≥ 1`. The process ends at a set `S` of distinct powers with `|S| ≤ T`, and `|S| = T`
exactly when the multiset had no repeats. If `S` is not all of `{0, …, m − 1}`, then `Σ_S 2^k` is
the representative of `r` in `[0, 2^m − 2]`. If `S` is everything, then `r = 0`. Consequences:
* (a) `r ≢ 0` ⇒ the representative `x` of `r` satisfies `Σ_{k ∉ S} 2^k = 2^m − 1 − x` with
  `|S^c| ≥ m − T`, hence `2^m − 1 − x ≥ 2^(m−T) − 1`;
* (b) `r ≡ 0` and `1 ≤ T ≤ m` ⇒ `T = m` and the multiset is `{1, 2, …, 2^(m−1)}`.

*Proof of the theorem.* Let a size-`s` multiset use 2 `n₂` times, 4 `n₄` times and `5·2^k`
`t_k` times. Put `n = n₂ + n₄`, `T = Σ t_k = s − n = m + 2 − n` and `W = Σ t_k 2^k`. Suppose
`2n₂ + 4n₄ + 5W ≡ 6 (mod 5(2^m − 1))`. Then `R = 2n₂ + 4n₄ − 6` is divisible by 5. Write
`R = 5K`; then `W ≡ −K (mod 2^m − 1)`, and `K` is even with `K ≥ −1`, so `K ≥ 0`. Also
`2n ≤ 5K + 6 ≤ 4n`.
* `K = 0`. Then `2n₂ + 4n₄ = 6`, so `(n₂, n₄) = (1, 1)` or `(3, 0)`.
  * For `(1, 1)` we have `T = m` and `W ≡ 0`, so (b) gives `t_k = 1` for all `k`: the multiset
    is `A'`.
  * For `(3, 0)` we have `T = m − 1 ∈ [1, m)` and `W ≡ 0`, which (b) excludes.
* `K ≥ 2`. Then `n ≥ (5K + 6)/4 ≥ 4`, so `T = m + 2 − n ≤ m − 2`, and `0 < K < 2^m − 1`. By (a),
  with representative `x = 2^m − 1 − K`, we get `K ≥ 2^(m−T) − 1 = 2^(n−2) − 1`. But
  `K ≤ (4n − 6)/5 < 2^(n−2) − 1` for `n ≥ 4`. Contradiction. ∎

So `5(2^(s−2) − 1)` is attained for every `s ≥ 4`. The two numbers `2, 4` play the role of the
residues mod 5 needed to absorb `6 ≡ 1 (mod 5)`. Mod-5 counting forces `(n₂, n₄)`, and the cyclic
binary weight forces the chain. The same scheme should give a family `{a, b} ∪ q·{2^k}` for other
small moduli `q`; this is not yet explored. Checks: `two_chain_proof_check.py` (normalisation,
validity for `m ≤ 6`, the weight lemma for `m ≤ 7`).

### 6.8 The one-negative sumset `U_b`: a modulus-free strengthening of the A-type bound

For a valid `A` and an anchor `b ∈ A`, let `D_b = (A − b) \ {0}` and
  `U_b = Σ(D_b) ∪ ⋃_{x ∈ D_b} (Σ(D_b) − x)`,
the subset sums of `D_b` with at most one element subtracted. `Σ(D_b)` has exactly `2^(s−1)`
elements (§6.6), which is the source of the classical `2^(s−1)` bound. Since `U_b ⊆ Z/M`, any
lower bound `|U_b| ≥ L` gives `M ≥ L`.

**Data** (`one_negative.py`, all canonical valid classes, every anchor):

| `s` | moduli tested | `min_b |U_b|` | `2^s − 1` |
|---|---|---|---|
| 5 | 31; 32–40; 35–61 (odd) | 31 at 31, 31 at 32, otherwise ≥ 32 | 31 |
| 6 | 63; 62–80 (even); 75–121 (odd) | 63 at 63 and 64, **62 at 62**, otherwise ≥ 65 | 63 |
| 7 | 127, 128, 144, 155, 157, 159, 163, 171 | 127 at 127 and 128, otherwise ≥ 138 | 127 |

At `s = 4` the bound fails only at `M = 14` (the even construction, `|U_b| = 14`) and at one
anchor of the exceptional class `{0, 1, 3, 10}` mod 15 (`|U_b| = 14`).

**Conjecture (U-bound).** For `s ≥ 5` and every half-turn-free valid `s`-set and every anchor,
`|U_b| ≥ 2^s − 2`, with `|U_b| ≥ 2^s − 1` unless the difference group `⟨A − A⟩` has order
`2^s − 2` and `A` is the even construction there.

*(Corrected, see §6.10. The first version said "unless `A` is the even construction at
`2^s − 2`". That is false: `2·{0, 1, 16, 24, 28, 30} = {0, 2, 32, 48, 56, 60}` is valid and
half-turn-free modulo 124, and every anchor has `|U_b| = 62`. Multiplying by 2 into `Z/124`
keeps every additive relation, so the set still lives in the 62 even residues. Only the weak
form `|U_b| ≥ 2^s − 2` is needed for the A-type bound, and the example satisfies it.)*

This implies the weak A-type conjecture, and its odd-modulus form gives the odd A-type bound
`M ≥ 2^s − 1`. Unlike the A-type statement, it is a bound on the size of a sumset, the same for
every modulus. That opens sumset methods (Plünnecke, Kneser-type and Cauchy–Davenport-type
arguments) and induction on `s`. Induction is natural because every subset of a valid set is
valid modulo the same `M`: if `T ⊆ A \ {a}` has the right size and sum, then `T + a` competes
with `A`.

**The naive induction fails.** Write `δ(x) = |U_b(A)| − 2|U_b(A \ {x})|`
(`u_doubling.py`). We have `δ(x) < 1` for every choice of `x`, for almost all (set, anchor) pairs.
Even the best `x` gives `δ = −2` (s = 5), down to `−8` (s = 6) and `−23` (s = 7). The reason is
that subsets of a valid set sit at a modulus far above their own extremal size, so `|U_b(A \ {x})|`
is much larger than `2^(s−1) − 1`. An inductive proof needs a hypothesis that keeps track of the
modulus, or a different decomposition (for example splitting `D_b` into two halves and bounding
`|U(D₁ ∪ D₂)|` through `U(D₁) + Σ(D₂)` and `Σ(D₁) + U(D₂)`).

*s = 9 gap run (partial, `casea_w11`).* `N = 635 = 5(2^7 − 1)` carries exactly one canonical
class, `{0, 1, 3, 320, 480, 560, 600, 620, 630}`. This is the two-chain set (635 minus 315, 155, 75,
35, 15, 5), as predicted. Every odd `N` finished so far in `513 … 633` carries none
(`cover/gap9/`); the rest is still running.

### 6.9 Odd non-cyclic groups, and two failed induction schemes for the U-bound

**The odd A-type bound appears to hold in every odd abelian group, with cyclic groups extremal**
(`cover/odd_groups.c`, exhaustive over valid `n`-sets containing 0):

| `n` | group | order | valid `n`-sets | `2^n − 1` |
|---|---|---|---|---|
| 4 | `Z3 × Z3` | 9 | 0 | 15 |
| 5 | `Z5 × Z5`, `Z3 × Z9`, `Z3³` | 25, 27, 27 | 0, 0, 0 | 31 |
| 6 | `Z3 × Z15`, `Z7 × Z7` | 45, 49 | 0, 0 | 63 |
| 6 | `Z3 × Z21` vs `Z63` | 63 | **0** vs 36 | 63 |
| 6 | `Z5 × Z15` vs `Z75` | 75 | **0** vs valid | 63 |
| 6 | `Z3 × Z3 × Z9` | 81 | 209,952 | 63 |

In `Z3 × Z3 × Z9` the U-bound of §6.8 also holds: `min |U_b| = 71 ≥ 63` over 3000 sampled valid
sets and all anchors. So the natural general statement is: *a valid `n`-tuple in an abelian group
of odd order forces `|G| ≥ 2^n − 1`, with equality only for `Z/(2^n − 1)`*. This contrasts with
groups that have 2-torsion, where `Z/3 × (Z/2)^(n−2)` reaches `1.5·2^(n−1)`. Strategic
consequence: methods that work in all odd-order abelian groups (Fourier analysis as in
`odd_order_abelian_gap`, Kneser/Plünnecke sumset bounds) are **not** ruled out. The
non-cyclic groups only make the problem easier.

**Two induction schemes that fail.**
* *Remove one element* (§6.8): `|U_b(A)| ≥ 2|U_b(A \ {x})| + 1` fails for every `x`.
* *Split into two halves* (`cover/split_test.py`). For `D_b = D₁ ⊔ D₂`, the sumset
  `U(D₁) + Σ(D₂)` is not collision-free. Its size is only about 0.65–0.71 of
  `|U(D₁)|·|Σ(D₂)|` in the worst split (s = 5, 6, M near the extremum). Most splits have
  collisions.

The collisions are exactly the coincidences validity allows (both sides with a repeated element),
so any working induction must count them rather than exclude them.

### 6.10 Two progressions in the odd gap; outside proposals checked

**The odd gap holds for every union of at most two doubling progressions, `s = 7 … 10`**
(`experiments/rigidity_tiling/twogp/twogp.c`). Up to affine maps such a set is
`P ∪ Q` with `P = g·{1, 2, …, 2^(a−1)}` (`g | M`) and `Q = c + u·{1, 2, …, 2^(b−1)}`,
`a + b = s`, `a ≥ b ≥ 0`. The program runs over all `g, u, c` and checks validity with an exact
multiset-count DP. It agrees with the exhaustive searches (0 at 33, 65–73, 129–153; valid sets at
35, 75, 155, 157). Over every odd `M` from `2^s − 1` to `5(2^(s−2) − 1)`:

| `s` | odd `M` checked | valid two-progression sets |
|---|---|---|
| 7 | 127 … 155 | only at 127 and 155 |
| 8 | 255 … 315 | only at 255 and 315 |
| 9 | 511 … 635 | only at 511 and 635 |
| 10 | 1023 … 1275 | only at 1023 and 1275 |
| 11 | 2047 … 2555 | only at 2047 (7 sets) and 2555 (76 sets) |

So the two-progression conjecture of §6.4 implies the odd gap (odd stability, §6.3) at least for
`s ≤ 11`. For `s = 9` the full exhaustive search has since finished (§6.15) and agrees.
`s = 11` finished (`gap_s11/summary.txt`, 255 odd moduli).

*Small witnesses are not enough.* Many gap candidates pass the size-2 and size-3 tests (for
example 1350–12245 per modulus at `s = 9`) and are killed only by longer coincidences. A hand
proof of the two-progression gap therefore needs a general witness construction, like
Lemma 6.5, not a case check of short relations.

**Mersenne last point (outside proposal, checked).** Let `M = 2^s − 1` and `s ≥ 6`. Every
nonzero residue is a sum of exactly `s` terms from `{1, 2, …, 2^(s−2)}`.
*Proof.* Put `B = 2^(s−2)`, so `M = 4B − 1`.
* For `s ≤ r ≤ 4B − 2`, write `r = qB + t` with `0 ≤ t < B`. This uses `q + popcount(t) ≤ s` terms,
  except when `q = 3` and `t = B − 1`, which gives `r = M`.
* For `1 ≤ r < s`, use `M + r = 4·B + (r − 1)`. Here `r − 1 < 2^(s−3) − 1`, so it has at most
  `s − 4` binary digits.

In both cases the integer is at least `s`. Splitting a term `2^k` into two copies of `2^(k−1)`
raises the count to exactly `s`. ∎

Hence if a valid `s`-set contains the chain `{1, …, 2^(s−2)}`, its sum is `≡ 0`, and the last
point is `2^(s−1)`. At `s = 5` the residues 0 and 4 are missed, but the candidate 20 is invalid,
because `2 + 4 + 20 + 20 + 20 ≡ 35`. The computer confirms this for `s = 5 … 11`.

*One step further (computer).* With `s − 2` chain points `{1, …, 2^(s−3)}`, the only valid
completion modulo `2^s − 1` is `{2^(s−2), 2^(s−1)}` for `s = 5 … 11` (`chain_free2.c`). The
exact-`s` sums of the shorter chain now miss more residues: 25, 38, 55, 76, 103, 140 for
`s = 6 … 11`, mostly near the top of `[0, M)`. A proof needs one more layer, using one copy of a
free point. This ladder settles rigidity only once a chain of length about `s − 2` is known to
exist. Forcing such a long chain from validity is the real open step.

**Cauchy–Schwarz for `U_b` (outside proposal, measured).** Write `Y = U_b \ Σ_b` and join
`(S, x)` to `Σ(S) − x ∈ Y`. Then `|Y| ≥ E² / Σ_y deg(y)²`. On the actual extremal sets this gives
`|U_b| / 2^(s−1) ≥ 1.81–1.82` at `M = 2^s − 1` (true value `1.94–1.98`), and `≥ 1.9–2.1` at the
two-chain and nearby moduli (`cs_test.py`). So the method is not capped at `3/2`. To turn it into
a proof, one needs a lower bound for the edge count `E` (how often `Σ(S) − x` leaves `Σ_b`) and an
upper bound for the collision sum `Σ deg²` (how often `Σ(S₁) − x₁ = Σ(S₂) − x₂`), both from
validity alone. Neither is proved. In a collision of two edges into `Y` we have `x₁ ∉ S₁` and
`x₂ ∉ S₂`, and a collision with `x₂ ∉ S₁`, `x₁ ∉ S₂` would equate two subset sums. So
`x₂ ∈ S₁` or `x₁ ∈ S₂`, which restricts how directions can share a target.

**Counterexample to the first U-bound wording** (outside report, checked by
`check_reviews.py`): see the correction in §6.8.

### 6.11 Anatomy of the Cauchy–Schwarz route for `U_b`

Notation: `D = D_b`, `m = s − 1`, `Σ = Σ(D)` (`2^m` distinct sums). An *edge* is a pair `(S, x)`
with `S ⊆ D` and `x ∈ D \ S`. Its endpoint is `Σ(S) − x`. Edges with `x ∈ S` land in `Σ`.
There are `m·2^(m−1)` edges. Each *falls back* (endpoint in `Σ`) or lands in `Y = U_b \ Σ`.

We use one rule throughout. In anchored form, validity says that a subset `T ⊆ D` of size `k`
never has the same sum as a different multiset on `D` of size at most `k + 1`. (Replace `T` by
the multiset and pad with the anchor.)

**Lemma (fallback).** `(S, x)` falls back iff `Σ(S) = Σ(T) + 2x` for some `T ⊆ D` with
`x ∉ S ∪ T` and `|T| ≥ |S|`.
*Proof.* Write `Σ(S) − x = Σ(T₁)`. If `x ∉ T₁`, then `T₁ + x` and `S` are subsets with equal
sums, so `S = T₁ + x ∋ x`, which is impossible. So `T₁ = T + x`. If `|T| < |S|`, the multiset
`T + 2x` has size `≤ |S| + 1`, which the rule forbids. ∎

**Lemma (tournament).** Let two distinct edges `(S₁, x₁)` and `(S₂, x₂)` have the same endpoint
in `Y`. Then `x₂ ∈ S₁` or `x₁ ∈ S₂`.
*Proof.* Otherwise `S₁ + x₂` and `S₂ + x₁` are subsets with equal sums, hence equal. Then
`x₁ ∈ S₁`, a contradiction. ∎

**Lemma (grading).** If, in addition, `x₂ ∈ S₁` and `x₁ ∉ S₂` (a *one-sided* collision), then
`|S₁| ≥ |S₂| + 2`.
*Proof.* `Σ(S₁ − x₂) + 2x₂ = Σ(S₂ + x₁)`. The left side is a multiset of size `|S₁| + 1`, and
the right side is a subset of size `|S₂| + 1`. ∎

Two-sided collisions (`x₂ ∈ S₁` and `x₁ ∈ S₂`) are the coincidences `P + 2x₂ = Q + 2x₁`. Both
sides have a repeated element, so no single coincidence constrains them.

**Data** (`collisions.py`, `deg_survey.py`, `deg_structure.py`; no violation of the three lemmas
found):

| quantity | `s = 5` | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|
| max in-degree of a point of `Y` | 3 | 4 | 5 | 5 | 5 (binary set) |
| max fallback fraction `f` (over all anchors and sets tested) | 0.50 | 0.45 | 0.33 | 0.35 | |
| largest two-sided clique (binary set) | | | 3 | 4 | 4 |
| `Σ deg² / E` at the Mersenne set | 1.78 | 2.09 | 2.44 | 2.79 | |

The Cauchy–Schwarz bound reads
  `|U_b| / 2^(m) ≥ 1 + (1 − f)·m / (2·Σdeg²/E)`.
With the separate bounds suggested by the data, `f ≤ 1/2` and `Σdeg²/E ≤ max deg ≤ m/2 + 2`,
this only gives `1 + m/(2m + 8) → 3/2`. The extremal sets sit at about `1.82` because a large
fallback and large in-degrees do not occur together. A proof past `3/2` along this route needs a
**joint inequality** of the form `Σ deg²/E ≤ c·(1 − f)·m` with `c < 1`. The data have
`c ≈ 0.6` at the Mersenne sets. Two-sided collisions are the main term (for example 160 two-sided
against 102 one-sided at `s = 8`, `M = 255`), and they form cliques of growing size. Bounding them
needs constraints between *several* coincidences, like Gemini's remark that `2x + y₁ + z₁` and
`2x + y₂ + z₂` cannot both vanish. A single coincidence never suffices.

### 6.12 The U-bound as a sumset inequality; fallback as a Kraft sum

**Reformulation** (`twogp/sumset_form.py`, checked on 377 set/anchor pairs). `Σ(D)` is symmetric:
`Σ(D) = ΣD − Σ(D)`. Reflecting `U_b` therefore gives
  `|U_b| = |Σ(D) + D₀|`,  `D₀ = D ∪ {0}`,  and  `Σ(D) + D₀ = Σ(D) ∪ ⋃_x (Σ(D \ x) + 2x)`.
So the U-bound is the sumset inequality
  **`|Σ(D) + D₀| ≥ 2|Σ(D)| − 1`** (odd moduli; `− 2` in general),
that is, adding one more element of `D₀` (with repetition allowed) almost doubles the set of
subset sums. Kneser and Cauchy–Davenport only give `|Σ(D)| + m` here. The doubling has to come
from validity, through the translates `Σ(D \ x) + 2x`, each of size `2^(m−1)`.

**Fallback as a Kraft sum** (`twogp/kraft.py`). Fix a direction `x`. `T ⊆ D \ x` falls back iff
`Σ(T) + 2x = Σ(S)` with `S ⊆ D \ x` and `|S| ≤ |T|` (§6.11). Cancelling `S ∩ T` leaves a
*reduced relation* `r = (T₀, S₀)` of length `w(r) = |T₀| + |S₀|`. Each reduced relation accounts
for a fraction `2^(−w)` of all `T`, so
  `f_x ≤ K_x := Σ_r 2^(−w(r))`.
Here `w = 1` happens only for `y + 2x = 0`, a doubling triple through the anchor, which gives
exactly `1/2` (Gemini's observation). On all half-turn-free valid two-progression sets tested
(`s = 5, 6, 7`), `f_x = K_x`, so the covered families are disjoint. The maximum is
`0.5625 = 1/4 + 1/4 + 1/16` (lengths 2, 2, 4). So bounding the fallback is a Kraft-type question:
which families of reduced relations can coexist in a valid set? This is the same obstruction as
for the collisions of §6.11. Single coincidences are always allowed, and only interactions
between several of them are constrained.

*s = 9 exhaustive gap run:* `N = 619 … 631` all carry no valid set. Only `N = 633` is still
running.

### 6.13 Second-round outside proposals (checked)

Both replies to `experiments/handoff/BRIEF_round2.md` were checked by hand and by
`twogp/verify_round2.py`. The check covers the binary set and the two-chain set for
`s = 5 … 10`, plus the modulus-157 example: 13 sets, every anchor.

**Theorem (fallback is an exact Kraft sum).** For each direction `x`, `f_x = Σ_r 2^(−w(r))`.
*Proof.* Let `r₁ ≠ r₂` be reduced relations. Then `Σ(T₁) + Σ(S₂) = Σ(S₁) + Σ(T₂)`. If both
`T₁ ∩ S₂` and `S₁ ∩ T₂` were empty, both sides would be subsets with equal sums, hence equal,
which forces `r₁ = r₂`. So the cylinders `E_r = {U : T_r ⊆ U, S_r ∩ U = ∅}` are pairwise
disjoint. Every `U ∈ E_r` falls back, and every fallback lies in the cylinder of its own reduced
relation. ∎ (Both reviewers proved this.)

**Laws between relations of one direction** (reviewer 1; proofs checked). Put `Δ(r) = |T₀| − |S₀| ≥ 0`.
* L1: if `Δ(r₁) ≤ Δ(r₂)`, then `S₁ ∩ T₂ ≠ ∅`. Otherwise `S₁ ∪ T₂` would be a subset whose sum
  equals that of a different multiset of size `≤ |S₁| + |T₂|`.
* L2: if `|Δ(r₁) − Δ(r₂)| ≤ 1`, then also `T₁ ∩ S₂ ≠ ∅`.

Consequences:
* A doubling triple through the anchor, `({y}, ∅)`, excludes every other relation of its
  direction, so `f_x = 1/2` exactly.
* A relation `({y, z}, ∅)` leaves only `Δ = 0` relations.
* The layers `Δ ∈ {0, 1}` form a Bollobás pair family, so their Kraft sum is `≤ 1/2`.
* *Dead zone:* if `r₁` has the least `Δ`, then `f_x ≤ 1 − 2^(−|S₁|)(1 − 2^(−|T₁|))`.

No violation of L1 or L2 occurs in the data.

**Abstract test** (`twogp/abstract_kraft.py`, max-weight clique). Keep only the laws L1 and L2,
plus, for odd moduli, the rule that `(T, S)` and `(S, T)` cannot both occur (that would give
`4x = 0`). The largest Kraft sum on an `n`-element ground set is then:

| `n` | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| L1 + L2 | 1/2 | 1/2 | 11/16 | 11/16 | 11/16 |
| L1 + L2 + no swapped pair | 1/2 | 1/2 | 5/8 | 5/8 | 5/8 |

Valid sets reach `9/16`. So, as far as `n = 6`, these purely combinatorial laws already give
`f_x ≤ 5/8` for odd moduli. The extremal abstract families are not realizable: for example,
`({0, 1}, ∅)` together with `({1}, {0})` forces `2y₀ = 0`. Even a uniform bound `f_x ≤ 5/8`
does not pass `3/2` in the Cauchy–Schwarz formula by itself, so direction (B) is still needed.

**Counting identities across anchors** (reviewer 2; verified exactly on all 13 sets).
Edges are `(S, x)` with `x ∉ S` and endpoint `Σ(S) − x`, endpoints inside `Σ(D)` included.
* I1 (per anchor): the number of one-sided colliding pairs equals
  `Σ_{fallbacks (T, x, R)} |R \ T|`. The bijection sends a fallback and `z ∈ R \ T` to the pair
  of edges `(T ∪ {x}, z)` and `(R \ {z}, x)`.
* I2 (summed over anchors): `4 · #{two-sided pairs with layer gap ≤ 1}` equals
  `Σ_{fallbacks with |T| = |R|} (s − 2 + |T Δ R|)`. Rewritten in `A`, such a collision has
  exactly one coefficient `+2` and one `−2`. Moving the anchor to either of them turns the
  collision into an equal-layer fallback.

So one-sided collisions and two-sided collisions of layer gap `≤ 1` are both weighted fallback
counts. Only the two-sided collisions with layer gap `≥ 2` remain unaccounted for. Their share in
`Y` grows with `s`:

| set | one-sided | two-sided, gap ≤ 1 | two-sided, gap ≥ 2 |
|---|---|---|---|
| binary `s = 7` | 273 | 329 | 42 |
| binary `s = 10` | 6160 | 9370 | 2780 |
| `M = 157` | 212 | 257 | 52 |
| two-chain `s = 9` | 1886 | 2601 | 692 |
| two-chain `s = 10` | 5153 | 7681 | 2308 |

Reviewer 2 reports that, with these identities and the measured third column, Cauchy–Schwarz
still gives `|U_b| / 2^(s−1) ≥ 1.5902` on the binary set at `s = 18`. We have not reproduced that
figure. The remaining task is a joint upper bound for the weighted fallback total and the
gap-`≥ 2` collisions.

### 6.14 Validity as a lattice condition, and a packing bound that uses oddness

Let `H = {z ∈ Z^s : Σ z_i = 0}`. For a valid `s`-set `A = {a_1, …, a_s}` in an abelian group `G`,
let `L = {z ∈ H : Σ z_i a_i = 0}`. Then `H/L ≅ ⟨A − A⟩`. Let
`Δ = {z ∈ H : z_i ≥ −1 ∀i}`, the size-`s` multisets minus `A`. This is a lattice simplex with
`C(2s−1, s)` points, and `0` is its only interior point. Then
  **`A` is valid  ⇔  `L ∩ Δ = {0}`.**

*Packing bound.* Let `B ⊆ H` be a set whose pairwise differences lie in a set `C` with
`C ∩ L = {0}`. Then the points of `B` lie in distinct cosets of `L`, so `|G| ≥ |B|`.
* `C₀ = Δ ∪ −Δ` works in every group. Inal's `2^(s−1)` is
  `B = {1_S − |S|e_0 : S ⊆ {1, …, s−1}}`. In fact `2^(s−1)` is the most `C₀` can give, because
  `(Z/2)^(s−1)` carries valid `s`-tuples.
* If `|G|` is odd, then `2w ∈ L ⇒ w ∈ L`. So `C₁ = ∪_j 2^j (Δ ∪ −Δ)` also satisfies
  `C₁ ∩ L = {0}`. This is the first place where oddness enters.

The largest `B` (exact max-clique search, `lattice/packing.py`, scales `j ≤ 3`) is:

| `s` | `C₀` (any group) | `C₁` (odd groups) | true odd minimum `2^s − 1` |
|---|---|---|---|
| 3 | 4 | **7** | 7 |
| 4 | 8 | **15** | 15 |
| 5 | 16 | **25** | 31 |
| 6 | 32 | 43 | 63 |

So for odd groups this purely combinatorial packing gives the exact values `|G| ≥ 7` (`s = 3`)
and `|G| ≥ 15` (`s = 4`), and `|G| ≥ 25 = 1.5625·2^(s−1)` at `s = 5`. The 2-adic scales are
essential: the optimal sets (`lattice/show_clique.py`) use differences from `Δ`, `2Δ`, `4Δ` and
`8Δ` together. **It does not.** At `s = 6` the maximum is 43 (`lattice/packing6.py`, exact, with the same value
for `j ≤ 2` and `j ≤ 3`). That is `1.34·2^(s−1)`, below the proved `23/16`. The ratios
`1.75, 1.875, 1.5625, 1.34` fall with `s`. A single fixed set `B` must separate cosets for
*every* odd valid configuration at once, and that is too strong for large `s`. The lattice form
is still a clean restatement. A stronger version would replace the 0/1 packing by a weighted
(Delsarte-type linear programming) bound over `L`-cosets, or would use extra information about
`L` beyond `L ∩ C₁ = {0}`.

### 6.15 Reproducing the cross-anchor Cauchy–Schwarz figure; the gap-2 collisions dominate

`twogp/colls.c` counts colliding pairs on the binary set modulo `2^s − 1`. All anchors are
equivalent there, since multiplication by 2 permutes the set. Let `E` be the number of edges
into `Y`. *Revised* means `Q' = E + 2(one-sided (all endpoints) + two-sided gap ≤ 1 (all
endpoints) + two-sided gap ≥ 2 (in Y))`. The first two terms are exact fallback sums by
identities I1 and I2 of §6.13.

| `s` | fallback | true CS | revised CS | two-sided pairs in `Y` by gap `g ≥ 2` |
|---|---|---|---|---|
| 7 | 0.333 | 1.821 | 1.700 | 2: 2, 3: 4 |
| 10 | 0.369 | 1.807 | 1.641 | 2: 170, 3: 94, 4: 4, 5: 9, … |
| 12 | 0.384 | 1.801 | 1.619 | 2: 1478, 3: 562, 4: 80, 5: 78, … |
| 14 | 0.394 | 1.797 | 1.606 | 2: 10376, 3: 3017, 4: 818, 5: 493, … |
| 16 | 0.401 | 1.794 | 1.597 | 2: 64500, 3: 15157, 4: 6294, 5: 2708, … |
| 18 | 0.407 | 1.792 | **1.590** | 2: 370560, 3: 72995, 4: 41418, 5: 13789, … |

This reproduces reviewer 2's `1.5902` at `s = 18`. The revised value decreases more and more
slowly: the steps are −0.009 and −0.006, consistent with a limit near 1.57. That is only an
extrapolation, for one set. Gap 2 accounts for about 72% of the gap-`≥ 2` collisions, and gap 3
for 14%.

**Relation shapes.** Every quantity in the Cauchy–Schwarz formula is a weighted count of integer
relations `z` of `A` (`Σz = 0`, `Σ z_i a_i = 0`, i.e. vectors of the lattice `L` of §6.14). A
relation `z` on `A` whose support has `w` elements (anchor included) is realised, at a fixed anchor in its support, by `2^(s−w)` edge configurations. *(Corrected: the first version wrote `2^(s−1−w)` without saying whether the anchor counts; reviewer 3 caught this and confirmed the corrected weights by direct enumeration for `s = 7, 8, 9`.)* Classified by their
coefficients of absolute value `≥ 2`:
* a fallback in direction `x` at anchor `b` is `{+2 at x, −(2 + Δ) at b}`, with all other
  coefficients `±1`;
* one-sided collisions are fallbacks (I1);
* two-sided collisions of gap `≤ 1` are `{+2, −2}`-relations, which are equal-layer fallbacks at
  another anchor (I2);
* two-sided collisions of gap `g ≥ 2` have three large coefficients `{+2, −2, ∓g}`. For `g = 2`
  this is `2x₂ + ΣP = 2x₁ + 2b + ΣQ` with `|P| = |Q| + 2`. Moving the anchor permutes the three
  `±2` positions, so these relations are never fallbacks.

So the open step is a weighted upper bound for the short vectors of `L` of shapes `{+2, −2−Δ}`
and `{+2, −2, −2}`, using only `L ∩ Δ = {0}`. Any two vectors of `L` differ by a vector of `L`,
so the short vectors of each shape form a set with no difference in `Δ ∪ −Δ`. This turns the
bound into a weighted independence problem on a fixed finite set of shapes, with no group in it.
That is the next thing to try.

*s = 9 exhaustive gap run, complete:* every odd `N = 513 … 633` carries no valid 9-set, and
`N = 635` carries exactly the two-chain class (`cover/gap9/summary_513_635.txt`).

### 6.16 Third-round outside proposals (checked)

Both replies to `experiments/handoff/BRIEF_round3.md` were checked by hand. The numbers come
from `twogp/toolB.c`, on the binary set for `s = 8 … 16` and the two-chain set for
`s = 8 … 14` (two anchors).

**Proved (hand-checked).**
1. *Same-triple Bollobás* (reviewer 3a). Fix the three `±2` positions `(u; v, b)`. Two gap-2
   relations `2e_u − 2e_v − 2e_b + 1_P − 1_Q` have difference `1_{P₁} − 1_{Q₁} − 1_{P₂} + 1_{Q₂}`.
   This difference avoids `Δ ∪ −Δ` iff `Q₁ ∩ P₂ ≠ ∅` and `P₁ ∩ Q₂ ≠ ∅`. So the pairs `(P, Q)`
   form a Bollobás family, `Σ C(|P| + |Q|, |Q|)^(−1) ≤ 1`. Since
   `max_q C(2q+2, q)/2^(2q+2) = 1/4`, the Kraft sum is at most `1/4`. Gaps 2 and 3 can be put
   in one family, because their `b`-coefficients differ by 1. For gap 3 the ratio is at most
   `≈ 0.164`.
2. *Injection `Φ_{b,v}`* (reviewer 3a). Suppose two gap-2 partners `u₁, u₂ ∈ U` hit the same
   edge `(U, v)`. Then they give two edges `(R₁, u₁)`, `(R₂, u₂)` of equal size at the same
   endpoint. By the grading lemma (§6.11) this pair is two-sided, of gap 0, and `U` is recovered
   from `Σ(U) = y + 2v`. Hence `Σ_U C(N(U), 2) ≤ C₀(b, v)`.
3. *Parity-support uniqueness* (reviewer 3b; odd groups). Let `z` be a gap-2 relation
   (`{+2, −2, −2}`, other coefficients `0, ±1`), and `z'` a gap-2 or fallback relation
   (`{+2, −k}`) with the same set of odd coordinates. Then `(z ∓ z')/2` are integral and lie in
   `L` (by 2-saturation). If the `+2` sits at the same position, `(z − z')/2 ≥ −1`, so `z = z'`.
   Otherwise `(z + z')/2 ≤ 1`, which forces `z' = −z`, and `−z` has the wrong shape. So the
   independence model must also exclude sums and half-sums, not only differences. For example,
   `z = (2, −2, −2, 1, 1, 0)` and `z' = (−2, 2, 0, 1, 1, −2)` have `(z + z')/2 ∈ Δ`.
4. *Subtracting forced inner collisions* (reviewer 3b). At inner endpoints the fallback edges
   satisfy `Σ deg² ≥ F²/|Σ|`, so `2C_in ≥ F²/N − F`. Hence
   `Q_Y ≤ E + 2C − max(0, F²/N − F)`, where `C` counts all colliding pairs.

**Measured.**

| set | `S₂ / C₀` (tightness of `Φ`) | `ρ` (active fraction) | CS, all pairs | CS, all pairs minus forced inner |
|---|---|---|---|---|
| binary `s = 8` | 0 | 0.027 | 1.673 | 1.697 |
| binary `s = 10` | 0.002 | 0.079 | 1.633 | 1.692 |
| binary `s = 12` | 0.007 | 0.140 | 1.604 | 1.689 |
| binary `s = 14` | 0.012 | 0.202 | 1.584 | 1.687 |
| binary `s = 16` | 0.017 | 0.258 | 1.570 | **1.687** |
| two-chain `s = 14` (anchors 0 / 2) | 0.020 / 0.019 | 0.23 / 0.21 | 1.93 / 1.72 | 2.01 / 1.83 |

* The injection `Φ` is very loose: its image is only 0.2–2% of the gap-0 pairs. Tool B as
  stated loses a factor of 50–500, and `ρ` grows with `s`.
* Subtracting forced inner collisions is the strongest refinement so far. With *all*
  collisions counted, no identities needed, the bound stays at `1.687–1.697` on the binary set
  for `s = 8 … 16` and hardly moves. The earlier route (identities plus gap `≥ 2` in `Y`) gave
  `1.59` at `s = 18`.

So the cleanest form of the target is now a single inequality between three counts that are
all weighted relation counts:
  `E + 2C − (F²/N − F) < 2E²/N`  (`C` = all colliding pairs, `F` = fallbacks, `E = m·2^(m−1) − F`),
for at least one anchor, uniformly in `s`. On the binary set the margin is about
`1.687 − 1.5`.

### 6.17 Fourth-round outside proposals: layered inner subtraction (checked)

Tools: `experiments/rigidity_tiling/twogp/toolC.c` (one set, one anchor) and `cs_all.c`
(every valid `s`-set containing 0, odd `M` in a range, best anchor per set, worst set reported;
outputs `cs_all_s5.txt`, `cs_all_s6.txt`).

**Checked by hand.**

1. *Normalized target* (reviewer 4a). Put `f = F/(m·2^(m−1))`, so `E/N = (m/2)(1 − f)` and
   `F/N = (m/2)f`. Then `E + 2C − (F²/N − F) < 2E²/N` is
   `m/2 + 2C/N < (m²/4)(2 − 4f + 3f²)`.
   The right side is smallest at `f = 2/3`, where it equals `m²/6`. So an `f`-free sufficient
   condition is `2C/N < m²/6 − m/2`.
2. *Layered inner subtraction* (reviewer 4b). Inner endpoints are `Σ(T)` for a unique `T`
   (subset sums are distinct). Group them by `k = |T|` and let `F_k` be the fallbacks landing in
   layer `k`. Cauchy–Schwarz in each layer gives `Q_in ≥ Σ_k F_k² / C(m, k)`, which is at least
   `F²/N`. Since `Q = Q_Y + Q_in = (E + F) + 2C`,
   `Q_Y ≤ E + F + 2C − max(F, Σ_k F_k² / C(m, k))`.
   *Correction:* the reviewer's boxed form omits the `max(F, ·)`. Without it the bound can be
   weaker than the global one when the layered sum is below `F`. At `s = 5`, `M = 31` it gives
   1.7645 against 1.7689. `Q_in ≥ F` always holds because degrees are integers.
3. *Integer correction.* Write `F_k = q_k C(m,k) + r_k`. Then by convexity
   `Q_in,k ≥ (C(m,k) − r_k) q_k² + r_k (q_k + 1)²`, and this is automatically at least `F_k`.
4. *Layer of a fallback.* A fallback `Σ(S) − x = Σ(T)` forces `x ∈ T`; otherwise `S` and
   `T ∪ {x}` would be distinct subsets with equal sums. Write the reduced relation as
   `Σ(S₀) = Σ(T₀) + 2x`, with `h = m − 1 − |S₀| − |T₀|` free coordinates. It then contributes
   `C(h, k − 1 − |T₀|)` fallbacks to layer `k`. So the `F_k` are weighted relation counts, like
   `E`, `F` and `C`.

**Measured (binary set, anchor 0; the reviewer's figures for `s = 8 … 18` are reproduced exactly).**

| `s` | `f` | `2C/N` | `m²/6 − m/2` | CS true | global (§6.16) | layered | layered + integer |
|---|---|---|---|---|---|---|---|
| 8 | 0.348 | 5.45 | 4.67 | 1.816 | 1.697 | 1.757 | 1.776 |
| 10 | 0.369 | 9.91 | 9.00 | 1.807 | 1.692 | 1.746 | 1.757 |
| 12 | 0.384 | 15.64 | 14.67 | 1.801 | 1.689 | 1.739 | 1.747 |
| 14 | 0.394 | 22.65 | 21.67 | 1.797 | 1.687 | 1.733 | 1.739 |
| 16 | 0.401 | 30.92 | 30.00 | 1.794 | 1.687 | 1.729 | 1.734 |
| 18 | 0.407 | 40.47 | 39.67 | 1.792 | 1.687 | 1.726 | 1.730 |
| 20 | 0.412 | 51.28 | 50.67 | 1.791 | 1.687 | 1.724 | 1.726 |
| 22 | 0.415 | 63.36 | 63.00 | 1.789 | 1.687 | 1.722 | 1.724 |

* The layered bound still drifts down, but its steps shrink like `1/m²`
  (0.0106, 0.0075, 0.0056, 0.0041, 0.0032, 0.0025, 0.0020). Extrapolating gives a limit near
  1.70–1.72.
* On the binary set, the `f`-free condition `2C/N < m²/6 − m/2` fails narrowly for `s ≤ 22`.
  The excess is 0.79, 0.91, 0.97, 0.98, 0.92, 0.80, 0.61, 0.36, and it is now shrinking.
  So a proof must use `f`, at least for moderate `s`.
* Two-chain sets (`s = 8 … 16`, anchors 0, 1, 2, `s − 1`) satisfy the `f`-free condition at
  every anchor tested. Their best-anchor CS is 2.04–2.09 (layered).

**Exhaustive check over all valid sets (small `s`).** Each valid set containing 0 gets its
best anchor; the table gives the worst set.

| `s` | odd `M` range | worst best-anchor CS (global / layered / layered + integer) | worst set |
|---|---|---|---|
| 5 | 31 … 61 | 1.769 / 1.769 / 1.806 (at `M = 31`) | binary `{0,1,3,7,15}` |
| 6 | 63 … 95 | 1.733 / 1.765 / 1.794 (at `M = 63`) | binary `{0,1,3,7,15,31}` |

For larger `M` the worst value rises steadily: above 1.95 from `M = 35` (`s = 5`) and above
2.0 from `M = 75` (`s = 6`). So for `s ≤ 6` every valid set on an odd modulus beats 3/2 through
this single inequality, and the binary set is the extremal case. That is consistent with the
target being true and the binary set being the bottleneck.

**Updated target.** For at least one anchor,
  `E + F + 2C − max(F, Σ_k F_k²/C(m,k)) < 2E²/N`,
where all of `E`, `F`, `F_k` and `C` are weighted counts of reduced relations in `L ∩ Δ`-type
shapes. The binary margin is about 0.22. What is missing is still a proof of an upper bound
on `C` (or on `2C/N − (m²/4)(2 − 4f + 3f²)`) valid for every valid set.

### 6.18 Fifth-round proposal: first-order Johnson projection (checked)

**Lemma (reviewer 5a; checked by hand and by brute force at `m = 6`).** Fix a layer `k` with
`1 ≤ k ≤ m − 1`, and let `g(T) = d_in(Σ(T))` on the `n_k = C(m,k)` subsets `T` of size `k`.
Put `F_k = Σ g`, `F_{k,i} = Σ_{T ∋ i} g(T)` and `B_{k,i} = F_{k,i} − (k/m) F_k` (so
`Σ_i B_{k,i} = 0`). Then
  `Q_in,k = Σ g² ≥ F_k²/n_k + m(m−1)/(n_k k(m−k)) · Σ_i B_{k,i}²`.

*Proof.* The functions `X_i(T) = 1[i ∈ T] − k/m` have Gram matrix
`n_k · k(m−k)/(m(m−1)) · (I − J/m)`. The vector `(B_{k,i})` is `(⟨g, X_i⟩)` and is orthogonal to
the all-ones vector. So the squared norm of the projection of `g` onto `span(X_i)` is
`m(m−1)/(n_k k(m−k)) Σ B²`. Bessel's inequality for `1 ⊕ span(X_i)` gives the bound.
Equality holds exactly when `g` is affine in the indicators `1[i ∈ T]`; this was checked
numerically for every `k`. Like `F_k`, each `F_{k,i}` is a binomially weighted count of reduced
fallback relations.

Combined per layer, `Q_in,k ≥ max(F_k, projection bound, integer bound)`. On the binary sets
the projection bound already dominates, so adding the integer correction changes nothing.

**Measured (binary set, anchor 0; `toolC.c`, column `proj`; the reviewer's `s ≤ 18` values are
reproduced).**

| `s` | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 |
|---|---|---|---|---|---|---|---|---|---|---|
| layered + integer (§6.17) | 1.776 | 1.757 | 1.747 | 1.739 | 1.734 | 1.730 | 1.726 | 1.724 | 1.722 | 1.720 |
| projection | 1.796 | 1.785 | 1.781 | 1.778 | 1.776 | 1.7756 | 1.7751 | 1.7749 | 1.7749 | 1.7749 |
| true second moment (ceiling of the method) | 1.816 | 1.807 | 1.801 | 1.797 | 1.794 | 1.792 | 1.791 | 1.789 | 1.789 | 1.788 |

The projection bound levels off at about 1.775, within 0.014 of the exact Cauchy–Schwarz
value. Further projections (second order, pairs `i, j`) can gain at most that 0.014. The inner
subtraction is therefore essentially solved. The remaining difficulty is entirely a universal
upper bound on `C`.

**The `f`-free condition at larger `s`.** On the binary set, `2C/N − (m²/6 − m/2)` is
0.36 at `s = 22`, **+0.033 at `s = 24`** and **−0.355 at `s = 26`**. So the outside
extrapolation "negative from `s = 24`" was off by one step: the condition holds on the binary
set from `s = 26` on (as far as measured), but not at `s = 24`.

### 6.19 Sixth round: the pair-capacity lemma `C_{x,y} ≤ N/4` (checked)

**Lemma (reviewer 6a; checked by hand).** Fix an anchor and two directions `x ≠ y`. Put
`B = Σ(D \ {x, y})`, so `|B| = N/4`, and `R(t) = |B ∩ (B + t)|`. Then `C = Σ_{x<y} C_{x,y}` with
`C_{x,y} = |H_x ∩ H_y|`, where `H_x = Σ(D \ {x}) − x`, and
  `C_{x,y} = R(x − y) + R(2x − y) + R(x − 2y) + R(2x − 2y)`.

* The four terms come from writing `H_x = (B − x) ⊔ (B + y − x)` and
  `H_y = (B − y) ⊔ (B + x − y)`.
* `R(x − y) = 0` by distinct subset sums.
* The other three intersections are pairwise disjoint subsets of `B`. Their pairwise shifts
  are `x + y`, `y` and `x`, and each coincidence would give two distinct subsets of `D` with
  equal sums.
* Hence `C_{x,y} ≤ N/4` and `2C/N ≤ m(m − 1)/4`.

Only distinct subset sums are used, so the lemma holds in every group. The trivial bound is
`N/2`. `toolC.c` confirms numerically that the decomposition sums exactly to `C` (binary
`s = 6 … 18`) and finds no violations.

**The bound is attained.** Take `M = 35`, `A = {0, 1, 3, 20, 30}`, anchor 1, so
`D = {34, 2, 19, 29}`, and the pair `(2, 19)`. Then `B = {0, 28, 29, 34}` and the three terms
are `0 + 2 + 2 = |B|`. In the exhaustive sweeps (`cs_pairs.c`, `cs_pairs_s5.txt`,
`cs_pairs_s6.txt`), the ratio `C_{x,y}/(N/4) = 1` occurs at many odd `M` for `s = 5` and
`s = 6`. A *single-pair* bound below 1 therefore needs the anchor to be chosen. With the best
anchor, the worst maximum pair ratio is `3/4` for `s ≤ 6`. On the binary sets the maximum pair
ratio is `25/32 = 0.781` for `s = 8 … 18`. All anchors are equivalent there under `×2`, so the
reviewer's hope "max pair `< 3/4`" fails for the binary sets.

**Consequences (algebra checked).**
* *Conditional 3/2.* With the global inner subtraction, `C ≤ C(m,2)N/4` gives `|U_b| > 3N/2`
  whenever `f < (2 − √(1 + 3/m))/3` (→ 1/3). The binary sets have `f ≈ 0.35–0.42`, so this
  does not apply to them.
* *Deficit form.* Put `δ = 1 − (avg pair ratio)`. The target becomes
  `δ > (1 + m(4f − 3f² − 1))/(m − 1)`. The `f`-free version is `δ > (m/3 + 1)/(m − 1)`, that is,
  an average pair ratio below `2(m − 3)/(3(m − 1))` → 2/3.
* *Sidon shifts (reviewer 6b).* In an odd group the `m(m − 1)` shifts `2(x₁ − x₂)` are pairwise
  distinct. Equality would give `x₁ + x₄ = x₂ + x₃` or `2x₁ = x₂ + x₃` inside `D`, and validity
  forbids both. *Parseval (reviewer 6b).* For odd `|G|`, `1 + χ(x) ≠ 0`, so
  `Q_all = |G|⁻¹ Σ_χ |1̂_{Σ(D)}(χ)|² · |Σ_x χ(−x)/(1 + χ(x))|²` is exact. The principal
  character gives `m²N²/(4|G|)`. If `|G| ≤ 3N/2`, the non-principal mass of `|1̂_Σ|²/|G|` is at
  most `N/3`. Both statements are correct. The reviewer's third direction (a tail Kraft sum
  per pair) has not been checked yet.

**Measured: average pair ratio against what the target allows.** "Allowed" is the largest
average pair ratio for which the target inequality still holds, given the set's own `E` and
`F` and the stated inner subtraction.

| set | avg ratio | max pair | two-sided part | one-sided part | allowed: global | allowed: projection | allowed: `f`-free |
|---|---|---|---|---|---|---|---|
| binary `s = 6` | 0.463 | 0.625 | 0.263 | 0.200 | 0.838 | 0.914 | 0.333 |
| binary `s = 10` | 0.551 | 0.781 | 0.374 | 0.176 | 0.799 | 0.876 | 0.500 |
| binary `s = 14` | 0.581 | 0.781 | 0.438 | 0.143 | 0.798 | 0.865 | 0.556 |
| binary `s = 18` | 0.595 | 0.781 | 0.478 | 0.117 | 0.798 | 0.861 | 0.583 |
| two-chain `s = 14`, anchor 0 | 0.454 | 0.613 | 0.346 | 0.108 | 0.989 | **1.042** | 0.556 |
| two-chain `s = 14`, anchor 2 | 0.509 | 0.781 | 0.391 | 0.118 | 0.855 | 0.922 | 0.556 |

* On the binary sets the average ratio is about 0.6, and its increments are shrinking. The
  `f`-aware thresholds are about 0.8 (global) and 0.86 (projection), so the margin is
  comfortable. The `f`-free threshold is not met yet; its excess is the one already seen in
  §6.18.
* For two-chain anchor 0, the projection threshold exceeds 1. The lemma alone therefore
  already proves the target for that set and anchor.
* Exhaustive, best anchor per valid set: the worst average ratio is 0.417 at `s = 5` and 0.463
  at `s = 6`, both on the binary set. Every other valid set stays at or below 0.34.

So the open problem can now be stated as a **capacity question**: show that the `C(m,2)`
translates `B_{x,y}` cannot, on average, be more than about 4/5 filled by their three
admissible shifts, with the threshold allowed to depend on `f`.

*Background run.* The abstract Kraft search at `n = 7` (`abstract_kraft.py`, §6.13) did not
finish within one hour (`abstract_n7.txt` is empty). That table stays at `n ≤ 6`.

### 6.20 Seventh round: triple capacity, two-sided overlap and the `r + f ≤ 9/8` criterion

Tool: `experiments/rigidity_tiling/twogp/cap.c`. `cap set …` measures one set; `cap all s lo hi`
sweeps every valid set containing 0 over a range of odd `M`. Outputs: `cap_s5.txt`, `cap_s6.txt`.
Notation: `r` = average pair ratio `C_{x,y}/(N/4)`; `f` = fallback fraction; triple ratio =
`(C_xy + C_yz + C_zx)/(6|T|)` with `|T| = N/8`; `β = R(2x − 2y)/(N/4)` (the two-sided part).

**Criterion `r + f ≤ 9/8` (reviewer 7b; checked).**
* `2 − 4f + 3f² = 5/4 − f + 3(f − 1/2)²` is correct.
* Plug the worst case `r = 9/8 − f` into `m/2 + m(m−1)r/4 < (m²/4)(2 − 4f + 3f²)` (the global
  form). The condition becomes `3m f² − (3m + 1) f + 7(m − 1)/8 > 0`.
* Its discriminant `−(3/2)m² + (33/2)m + 1` is negative exactly when `m ≥ 12`.
* So for `m ≥ 12` (`s ≥ 13`), `r_b + f_b ≤ 9/8` at some anchor implies `|U_b| > 3N/2`. A
  numerical check over `f ∈ [0, 1]` confirms that the threshold `m = 12` is sharp (at `m = 11`
  the claim fails).
* Linear form: `4C + (m − 1)F ≤ (9/8) C(m,2) N`.

**Measured on the binary set.**

| `s` | 8 | 12 | 16 | 18 | 20 | 22 | 24 | 26 | 28 |
|---|---|---|---|---|---|---|---|---|---|
| `r` | 0.519 | 0.569 | 0.589 | 0.595 | 0.600 | 0.603 | 0.606 | 0.609 | 0.611 |
| `f` | 0.348 | 0.384 | 0.401 | 0.407 | 0.412 | 0.415 | 0.418 | 0.421 | 0.423 |
| `r + f` | 0.868 | 0.952 | 0.990 | 1.002 | 1.011 | 1.019 | 1.025 | 1.030 | **1.034** |
| max triple | 0.656 | 0.725 | 0.726 | 0.726 | 0.726 | 0.726 | 0.726 | 0.726 | 0.726 |
| max `β` | 0.656 | 0.713 | 0.723 | 0.724 | 0.725 | 0.725 | 0.725 | 0.725 | 0.725 |

* `r + f` stays below 9/8 through `s = 28` but is still rising. Its steps are
  0.0092, 0.0073, 0.0060, 0.0050, 0.0042, roughly `3/m²`, which extrapolates to a limit near
  1.06–1.09.
* So the 9/8 criterion is consistent with the binary family, but the margin is only a few
  hundredths.
* Two-chain `s = 14`: `r + f` lies between 0.74 and 0.87 over all 14 anchors.

**Exhaustive (`s = 5, 6`, all odd `M` in 31…61 and 63…95).**
* *`r + f`.* The largest value of `min_b (r_b + f_b)` is 0.698 (`s = 5`) and 0.775 (`s = 6`),
  both on the binary set. Every other valid set is at most 0.58.
* *Triple capacity `≤ 5|T|` (reviewer 7a) is false at a bad anchor.* With the best anchor the
  maximum triple ratio is 0.583 for `s ≤ 6`, but over all anchors it reaches 0.875 at `s = 6`.
  Example: `M = 83`, `A = {0, 1, 3, 44, 62, 75}`, anchor 1, `D = {82, 2, 43, 61, 74}`, triple
  `(2, 43, 74)`. The pair counts are 8, 7, 6, total `21 = 5.25|T| > 5|T|`. The pair `(2, 43)` is
  itself tight (8 = `N/4`). On the binary and two-chain sets the maximum triple is 0.726–0.761,
  below 5/6.
* *Two-sided overlap.* Over all anchors the maximum `β` is exactly 3/4 at `s = 5` and `s = 6`,
  so "`β < 3/4` at every anchor" holds only with `≤`. On the binary set `β` tends to about
  0.725.
* The reviewer's LP report (three directions, 230 compatible patterns, optimum `6|B|` from
  distinct subset sums alone) has not been reproduced. It is consistent with the tight pair
  example of §6.19 and with the triple counterexample above: any improvement must use validity
  and the choice of anchor, not distinct sums alone.

**Status.** Any triple, pair or `β` bound below the trivial one must be stated for a
well-chosen anchor (or averaged over anchors). The averaged linear target `4C + (m − 1)F ≤
(9/8) C(m,2) N` at the best anchor is the cleanest open statement. It holds in every measured
case, with the binary set as the extremal family and a thin asymptotic margin (about 0.04–0.09).

### 6.21 Eighth round: adaptive threshold `K_m` and the anchor-free triple weight `W`

Tool: `experiments/rigidity_tiling/twogp/cap2.c`. It computes every anchor's `γ^{(a)}_{b,c}`
and `f^{(a)}_b`, with a `sym` shortcut for rotation-invariant sets such as the binary one.
Outputs: `cap2_s5.txt`, `cap2_s6.txt`.

**Adaptive threshold (reviewer 8a; checked by hand and numerically).** In the worst case
`r = K − f` the global-form condition is `(m − 1)K < 3m f² − (3m + 1) f + 2m − 2`. The right
side is minimal at `f = (3m + 1)/(6m)`. Hence
  `K_m = 5/4 − (5/4 + 1/(12m))/(m − 1)`,
and `r_b + f_b < K_m` at some anchor implies `|U_b| > 3N/2`.
* `K_m > 9/8` exactly for `m ≥ 12`, `K_m > 7/6` exactly for `m ≥ 17`, and `K_m > 6/5` exactly
  for `m ≥ 27`. All three thresholds are sharp; this was checked in exact arithmetic.
* `K_m → 5/4`. For large `s` the binary family (`r + f ≈ 1.03` at `s = 28`, extrapolated
  limit about 1.06–1.09) now has a comfortable margin: at `s = 28` the requirement is
  `< 1.2018`.

**Anchor-free triple weight (reviewer 8b; checked).** Sum the linear target over all anchors and
regroup by unordered triples `{a, b, c} ⊆ A`:
  `W(a,b,c) = 4(γ^{(a)}_{bc} + γ^{(b)}_{ac} + γ^{(c)}_{ab}) + 2(f^{(a)}_b + f^{(a)}_c + f^{(b)}_a + f^{(b)}_c + f^{(c)}_a + f^{(c)}_b)`.
Each direction occurs in `m − 1` triples and each pair in one. So
`avg_{triples} W = 12 · avg_a (r_a + f_a)` exactly; the program confirms this to all printed
digits. The averaged criterion becomes `avg W < 12 K_m` (13.5 for `m ≥ 12`, tending to 15). All
nine terms depend on `A \ {a, b, c}` only through its subset sums, so a *per-triple* bound
`W ≤ 12 K_m` would be a local statement.
* The reviewer's "trivial bound 18" assumes `f_x ≤ 1/2`. That is **false** in general: `f_x`
  reaches `9/16` at `s = 6` (`M = 77, 81, …, 95`). The binary and two-chain sets do have
  `max f_x = 1/2` exactly. The proved bound remains the Kraft one (§6.12).

**Measured.**

| set | `min_a (r + f)` | `avg_a (r + f)` | avg `W` | max `W` |
|---|---|---|---|---|
| binary `s = 8` | 0.868 | 0.868 | 10.41 | 11.78 |
| binary `s = 12` | 0.952 | 0.952 | 11.43 | 12.97 |
| binary `s = 16` | 0.990 | 0.990 | 11.88 | 13.04 |
| binary `s = 20` | 1.011 | 1.011 | 12.14 | 13.036 |
| binary `s = 24` | 1.025 | 1.025 | 12.29 | 13.036 |
| binary `s = 28` | 1.034 | 1.034 | 12.41 | **13.036** |
| two-chain `s = 10` | 0.688 | 0.746 | 8.95 | 11.78 |
| two-chain `s = 14` | 0.741 | 0.840 | 10.08 | 12.97 |
| all valid, `s = 5` (`M` 31…61) | ≤ 0.698 | ≤ 0.698 | ≤ 8.38 | ≤ 12.5 |
| all valid, `s = 6` (`M` 63…95) | ≤ 0.775 | ≤ 0.775 | ≤ 9.30 | ≤ 12.5 |

* On the binary sets all anchors are equivalent, so the average and best-anchor versions
  coincide. For other sets the anchor-averaged version is harder, but the worst case is still
  the binary set (0.698 and 0.775 for `s = 5, 6`). Every other valid set has
  `avg_a (r + f) ≤ 0.60`.
* **The largest single-triple `W` ever observed is 13.036** (binary, constant from `s = 20` to
  28). That is below 13.5. So the strongest local conjecture is consistent with every case
  measured: *every triple of every valid odd set has `W(a,b,c) ≤ 13.5`*. For `s ≥ 13` it would
  imply `|U_b| > 3N/2` at some anchor. Its margin is 0.46 on the binary set.
* Not done this round: the support-length decomposition and the random-deletion survival
  identities (reviewer 8a, items 2–3). Both are described too briefly to reproduce as stated.

### 6.22 Ninth round: `W` in terms of one autocorrelation; single anchors are not enough

Tools: `cap2.c`, now printing the nine-term breakdown of the maximal triple and the largest
single-anchor part. Also `blocks_check.py` and `wa_formula_check.py` (exact checks on binary,
tight and random valid sets). Outputs: `cap2_s4.txt` (odd `M` 15…101), `cap2_s5.txt`,
`cap2_s6.txt`.

**Four-block split of a fallback count (reviewer 9a; checked, with two labels swapped).**
Fix an anchor and directions `x ≠ y`, and put `B = Σ(D \ {x, y})`, `R(t) = |B ∩ (B + t)|`.
Split the fallbacks `Σ(S) − x = Σ(T)` (recall `x ∈ T`) by whether `y ∈ S` and whether `y ∈ T`:
* neither: `R(2x)`;
* both: also `R(2x)`;
* `y ∈ S` only: `R(2x − y)`, which is the one-sided collision term of the pair;
* `y ∈ T` only: `R(2x + y)`.
The reviewer has the last two labels the other way round. Hence
`2f_x = (2R(2x) + R(2x − y) + R(2x + y)) / (N/4)`. Together with §6.19 and `R(t) = R(−t)`,
the single-anchor part `W_a = 4γ_{xy} + 2f_x + 2f_y` is
  `(N/4) · W_a = 5R(2x − y) + 5R(2y − x) + 4R(2x − 2y) + 2R(2x) + 2R(2y) + R(2x + y) + R(2y + x)`.
So `W(a,b,c)` is a fixed combination of autocorrelations of the three sets `B_a, B_b, B_c`.
Each of them is the subset-sum set of `A \ {a,b,c}` seen from a different anchor. The formula
was checked exactly on 420 (anchor, pair) cases.

**Breakdown of the extremes.**

| set | max `W` | its triple | anchor parts `W_a` | max single `W_a` |
|---|---|---|---|---|
| binary `s = 8` | 11.78 | exponents (0, 1, 5) | 3.06 / 5.03 / 3.69 | 5.031 |
| binary `s = 12` | 12.97 | (0, 3, 8) | 4.14 / 4.37 / 4.47 | 5.047 |
| binary `s = 20` | 13.036 | (0, 3, 16) | 4.20 / 4.37 / 4.47 | 5.047 |
| all valid `s = 4` (`M ≤ 101`) | 10.5 | | | 5.000 |
| all valid `s = 5` (`M ≤ 61`) | 12.5 | | | 5.000 |
| all valid `s = 6` (`M ≤ 95`) | 12.5 | | | **5.125** |

* The maximal binary triple is *not* a doubling triple. In exponent terms it is `{0, 3, −4}`
  (gaps 3 and 4), and its three anchor parts are nearly balanced (about 4.2–4.5 each).
* Single anchors can exceed 5: 5.047 on the binary set and 5.125 at `s = 6`. Since
  `12K_m < 15`, a single-anchor bound `W_a < 4K_m` is false. The proof must couple the three
  anchors of a triple. When one anchor is large, the other two drop: at `W_a = 5.05` they are
  3.06 and 3.65.

**Reviewer 9b (weighted-hypergraph MILP; arithmetic checked, MILP not rerun).**
* The three-relation obstruction is correct: `z₁ = (2,1,−2,−1)`, `z₂ = (1,−2,2,−1)`,
  `z₃ = (2,−2,−1,1)` all lie in the zero-sum lattice, and `z₁ + z₂ − z₃ = (1,1,1,−3) ∈ −Δ`.
  So pairwise exclusion rules are not enough, in line with §6.20.
* Its reported optima agree with the exhaustive maxima here. With triple exclusions, one outer
  coordinate (`s = 4`) has MILP optimum 10.5, and `max W = 10.5` exactly over all valid
  4-sets with `M ≤ 101`. Two outer coordinates (`s = 5`): the reviewer's best feasible
  solution is 12.5 (dual bound 14.75); the exhaustive maximum is 12.5. The exhaustive sweeps
  cover only the listed `M` ranges.

**Open local statement (unchanged, sharper form).** For every valid odd set and every triple,
`Σ_{a ∈ {a,b,c}} [5R_a(2x−y) + 5R_a(2y−x) + 4R_a(2x−2y) + 2R_a(2x) + 2R_a(2y) + R_a(2x+y) + R_a(2y+x)] ≤ 12K_m · N/4`,
where `(x, y)` are the other two elements seen from anchor `a`. Observed maximum:
`13.036 · N/4`. The target is `13.5 · N/4` for `m ≥ 12`, tending to `15 · N/4`.

### 6.23 Tenth round: the lifted autocorrelation and why a pure autocorrelation SDP fails

Tools (`experiments/rigidity_tiling/twogp/`):
* `lift_check.py`: exact checks of the lift on every triple of six valid `s = 6` sets, and on
  the binary maxima;
* `lift_lp.py` and `lift_sdp.py`: LP and SDP relaxations (scipy/HiGHS, cvxpy/Clarabel).

**Lift (reviewers 10a and 10b; checked).** Fix a triple `{a, b, c}` and put
`S = A \ {a, b, c}`, `k = |S| = s − 3`. For `v = (α, β, γ) ∈ Z³` let
`R̃(v) = #{(T₁, T₂) ⊆ S : Σ T₁ − Σ T₂ = αa + βb + γc, |T₁| − |T₂| = α + β + γ}`.
Then:
* *Lift identity.* `R_a(βx + γy) = Σ_α R̃(α, β, γ)` with `x = b − a`, `y = c − a`, and
  likewise for anchors `b` and `c` along the other two axes. So all three autocorrelations
  in §6.22 are line sums of the single function `R̃`. The reviewers' layered version `K_kl` is
  the same object.
* *Zero pattern.* A nonzero `R̃(v)` is a relation `(1_{T₁} − 1_{T₂}, −α, −β, −γ) ∈ L`. So
  `R̃(v) = 0` unless `max v ≥ 2` and `min v ≤ −2`. Also `R̃(v) = 0` when `|α + β + γ| > k`.
* *Positivity.* `R̃` is positive definite on `Z³`, being the Gram function of the translates of
  the lifted set `{(Σ T, |T|)}` pulled back along `v ↦ (αa + βb + γc, α + β + γ)`.

All three statements hold exactly on every triple tested. Where the objective's mass sits:
on the extremal binary triple at `s = 12`, 59% of the weight lies on points whose free
coordinate is at offset 0 and 96% within offset 4. The offsets reach `k`, so the mass is
concentrated but not bounded independently of `s`.

**Relaxation test (new).** Maximize `W` over functions `R̃ ≥ 0` subject only to proved facts:
* symmetry, `R̃(0) = 1` and the zero pattern;
* every line sum `≤ 1` for each anchor;
* every 2×2 block of lines `≤ 1` for each anchor, the "disjoint translates" generalization of
  the pair-capacity lemma (§6.19);
* optionally, Bochner positivity `[R̃(u − v)]_{u,v ∈ V} ⪰ 0` on the window `V = {−r…r}³`.

| outer size `k` (`s`) | LP | SDP, `r = 1` (27 points) | SDP, `r = 2` (125 points) | true max (exhaustive) |
|---|---|---|---|---|
| 1 (4) | 24 | 24 | 24 | 10.5 |
| 2 (5) | 24 | 24 | 24 | 12.5 |
| 3 (6) | 24 | 24 | — | 12.5 |
| 4–12 (7–15) | 24 | 24 (`k ≤ 6`) | 24 (`k = 4`) | ≤ 13.04 observed |

The relaxation is stuck at `24 = 3 × 8` (8 per anchor: 5 + 2 + 1 from three non-adjacent
lines) even at `s = 4`. Positivity does not help, because the optimizer spreads small values
along the lines, and positive definiteness barely constrains small values. **Conclusion:** at
the autocorrelation level, the proposed "s-independent SDP certificate" cannot reach 15. The
missing information is that `R̃` comes from a *cube* of subset sums. The relation-level model
of reviewer 9b keeps this information: it weights each relation by `2^{−support}`, and its MILP
reaches 10.5 at `s = 4`. Any certificate should therefore be built on relation-level variables
(possibly with higher-order positivity), not on `R̃` alone.

**Odd-group realizability (reviewer 10b; checked by hand).** Let `M` be the lattice spanned by
a family of sum-zero relations, and `M₍₂₎ = {w : 2^j w ∈ M for some j}`. The family is realized
by a valid set in some finite abelian group of odd order iff `M₍₂₎ ∩ Δ = {0}`.
* *Necessity:* in an odd group the relation lattice is 2-saturated.
* *Sufficiency:* `Λ₀/M₍₂₎` (sum-zero lattice) has no 2-torsion. Write it as `Z^r ⊕ T_odd`
  and map it onto `(Z/p)^r ⊕ T_odd` for an odd prime `p` larger than every coordinate of `Δ`.
  `Δ` is finite (its positive parts sum to at most `s`), so no nonzero element of `Δ` dies.
  Then take `a_i` to be the image of `e_i − e₁`.

Cyclic realizability needs more: `T_odd` must be cyclic and the free part must be mapped
generically. This gives an exact oracle for the relation-level cutting-plane loop the reviewer
proposes. It is not implemented here.

### 6.24 Eleventh round: `s = 4` by hand, exact relation-level optima for `s ≤ 6`, `W = 101/8` at `s = 7`

Tools (`experiments/rigidity_tiling/twogp/`): `s4_check.py`, `zsup1_check.py`, and
`dumpvalid.c` (lists every valid `s`-set containing 0).

**Reviewer 11a: hand proof at `|S| = 1` (`s = 4`), checked with one correction.**
Write `S = {d}` and use the coordinates `(a, b, c, d)`. For ordered pairs `(u, v)` of the
triple, with `w` the third element, put
* `z_uv = −2e_u + 2e_v − e_w + e_d`;
* `p_uv = −3e_u + 2e_v + e_d`;
* `r_uv = −4e_u + 2e_v + e_w + e_d`.

Let `Z, P, R` be the numbers of these vectors lying in `L`. The reviewer claims
`2W = 10Z + 2P + R`. **This misses the relations inside the triple.** When `2v + w = 3u`
(the vector `q_uv = −3e_u + 2e_v + e_w`, which lies in neither `Δ` nor `−Δ`), the shift
`2x + y` at anchor `u` is 0, and `R_u(0) = |B_u|`. The corrected identity is
  `2W = 10Z + 2P + R + 2Q`,  `Q = #{q_uv ∈ L}`.
Over all 1,593,288 valid 4-sets containing 0 with odd `M ≤ 101` (6,373,152 triples):
* the corrected identity has 0 failures; the uncorrected one fails on 532,448 triples, exactly
  those with `Q > 0`;
* `Z ≤ 2`, `P ≤ 2` and `P + R ≤ 3` always hold;
* `max W = 21/2`, and every triple with some `W_a = 5` has parts exactly `(5, 5/2, 5/2)`;
* every triple with `Q > 0` has `W ≤ 7`.

So the theorem `W ≤ 21/2` for `s = 4` and the reviewer's lemmas are consistent with all the
data. The hand proof needs one more case, `Q ≥ 1`, which is far from tight. The reviewer's
example `{0, 3, 4, 13} mod 15` is valid and reaches `21/2`. The mechanism the reviewer
identifies is also confirmed. One relation `z_uv` gives its anchors the weights
`(5, 1, 4)`, so no two anchors can both reach 5. `W_a = 5` needs both `z_ab` and `z_ac`,
and the combination `z_ab + r_bc − z_ac ∈ Δ` then kills every `p` and `r` at the other
anchors.

**Reviewer 11a, Theorem 2 (checked).**
* Over all `d ∈ S`, at most two support-1 vectors `z^{(d)}_uv` lie in `L`, for every `s`.
* The four exclusion rules are correct. In the reverse-pair rule with `d₁ = d₂` the
  difference is `2(e_d − e_w)`, so 2-saturation is needed there.
* Measured maximum: exactly 2 on all 2,483,100 triples at `s = 5` and all 3,753,120 at
  `s = 6`.
* Correction to the stated decomposition: relations inside the triple (support 0) have
  coefficient 1, not 1/2. Hence
  `W(S) = Σ_{d ∈ S} W({d}) − (|S| − 1)·W₀ + W_{sup ≥ 2}`, where `W₀` is the support-0 part.

**Reviewer 11b: exact relation-level optima (constructions checked; certificates not yet
re-run).** The reviewer's branch-and-cut works with 2-saturated lattice closure and no bound
on the modulus. It reports exact optima `21/2, 25/2, 25/2` for `s = 4, 5, 6`, over all finite
odd abelian groups. For `s = 7` it reports only a feasible value, `101/8`, with an upper bound
of 23. All four constructions were re-checked here from the definition of `W`:

| `s` | `M` | `A` (triple first) | `W` | anchor parts | max `W` over all triples |
|---|---|---|---|---|---|
| 4 | 15 | (1, 3, 10; 0) | 21/2 | 9/2, 3, 3 | 21/2 |
| 5 | 39 | (1, 7, 27; 0, 3) | 25/2 | 15/4, 5, 15/4 | 25/2 |
| 6 | 87 | (1, 15, 59; 0, 3, 7) | 25/2 | 15/4, 5, 15/4 | 25/2 |
| 7 | 219 | (40, 11, 157; 215, 116, 9, 0) | **101/8** | 41/8, 15/4, 15/4 | 101/8 |

* All four sets are valid, and every listed relation lies in `L`.
* **`s = 7` gives `W = 12.625`**, above the `s ≤ 6` maximum of 12.5. Its single-anchor part
  41/8 matches the `s = 6` maximum of §6.22.
* The maximum of `W` therefore still grows with `s`: 10.5, 12.5, 12.5, ≥ 12.625, and
  13.036 for the binary set at `s ≥ 20`. It stays below 13.5 everywhere measured.
* *Cross-dimension cut (checked by hand).* Validity is hereditary: deleting an element of a
  valid set leaves a valid set. The weight `2^{−support}` of a relation does not depend on
  `|S|`. Hence, for each outer coordinate `j`, the relations with `z_j = 0` contribute at most
  the `(s − 1)` optimum, so at `s = 7` that part is at most `25/2`.
* *Certificates.* Re-run independently; see §6.25. The `s = 4, 5, 6` optima over all finite
  odd abelian groups are now verified.

### 6.25 Relation-level certificates for `s = 4, 5, 6` re-run independently

Files: `experiments/rigidity_tiling/twogp/relcert/`. The reviewer's package (round 11b) is
copied unchanged: `solve_w.py`, `exactgraph.py`, `input_fast.py`, `verify_certificate.py`,
`fast_cert.cpp`, `cert1.txt`, `cert2.txt`, `cert3.txt.gz` (gunzip before use), `witnesses.json`
and its `README.md`. Two checks were written here: `model_vs_direct.py` and
`pair_conflicts_check.py`. All code was read before it was run; it only computes locally.

**What the certificate proves.** Fix a triple and `n = s − 3` outer points. Each candidate
relation `z` (triple part plus outer part `u ∈ {−1, 0, 1}^n`) carries the weight
`h(z) · 2^{n − supp(u)}`. A family of candidates can occur in `L` for a valid set in some odd
abelian group iff its 2-saturated lattice meets `Δ` only in 0 (§6.24, odd-group realizability).
Then `2^n · W` is at most the maximum weight of a feasible family. The certificate is a
branch-and-cut tree. Each leaf either has weight at most the claimed bound or contains a
family whose 2-saturated span hits `Δ`. The verifier recomputes every cut with exact integer
Hermite normal forms.

**Runs (this machine).**

| `n` | `s` | bound | tree | minimality of cuts | result |
|---|---|---|---|---|---|
| 1 | 4 | 21/2 | 12 nodes, 1 cut | checked | VERIFIED |
| 2 | 5 | 25/2 | 257 nodes, 516 cuts | checked | VERIFIED |
| 3 | 6 | 25/2 | 28,551 nodes, 154,393 cuts | not checked | VERIFIED |

Minimality only says that each cut is irredundant. It is not needed for soundness, so the
unchecked `n = 3` minimality does not weaken the bound. Together with the constructions of §6.24,
**the exact maxima of `W` over all finite odd abelian groups are `21/2, 25/2, 25/2` for
`s = 4, 5, 6`.**

**Checks of the model itself (independent of the reviewer's oracle).**
* *Model = definition.* For 150 random valid cyclic sets at `s = 5` (1,500 triples) and 150 at
  `s = 6` (3,000 triples), the model value `Σ_{z ∈ L} w(z) / 2^n` equals `W` computed directly
  by `s4_check.py`'s `Wparts`. There were 0 mismatches.
* *Pairwise conflicts.* The compatibility graph declares 141, 1,278 and 10,224 candidate pairs
  incompatible for `n = 1, 2, 3`. Each was re-proved with Cramer's rule: a nonzero `δ ∈ Δ`
  equals `αz_i + βz_j` with `α, β` having power-of-2 denominators. None were unconfirmed. No
  single candidate has a forbidden vector in its own 2-saturation. (`255·254/2 = 22,161 +
  10,224` at `n = 3`, matching the compatible-edge count.)

**Still open.** `s = 7` (`n = 4`, 786 candidates). The reviewer's search did not finish. The
lower bound `101/8` (§6.24) is verified; the reported upper bound `368/16 = 23` is only a
search bound. The trend `10.5, 12.5, 12.5, ≥ 12.625` is still below the target `13.5`.


### 6.26 Mersenne rigidity: two quick tests (2026-12-06)

Programs: `experiments/mersenne_rigidity/`.

**Multiplicity cap (`capped.c`).** Call `A` *`c`-capped valid* if the only size-`s` multiset with
every multiplicity `≤ c` and sum `ΣA` is `A` itself. Among `s`-sets modulo `2^s − 1` containing
`{0, 1}`, capped validity forces the binary set exactly when

| `s` | smallest sufficient cap | non-binary survivors one cap lower |
|---|---|---|
| 5 | 4 | 20 (cap 3) |
| 6 | 5 | 2 (cap 4), e.g. `{0, 1, 7, 12, 15, 40}` mod 63 |
| 7 | ≤ 5 | — |

The survivors are killed by relations that use one element `s − 1` times, for example
`{0^5, 12}` against `{0, 1, 7, 12, 15, 40}`. These are anchored subset-sum coincidences
(`Σ(A \ {0, 12}) ≡ 0`), so a proof must use the anchor with high multiplicity. Short relations
with small multiplicities do not suffice.

**Difference-set packing (`omega_clique.py`, `omega_transversal.py`, `omega_transversal_M.py`).**
Relations form the lattice `L ⊂ H = {e ∈ Z^s : Σe = 0}`, and validity is `L ∩ Δ = {0}` with
`Δ = {e ∈ H : e ≥ −1}`. If `H/L` has order coprime to `k`, then `kw ∈ L` forces `w ∈ L`, so `L`
also avoids `k·(Δ \ {0})`. Let `Ω` be the union of `±k·Δ` over such `k`. Any `X ⊂ H` with
`X − X ⊆ Ω` injects into `H/L`, so `|X| ≤ M`. An `X` of size `2^s − 1` would prove the odd A-type
bound (G2) for that `s`, and at `M = 2^s − 1` it would be a fundamental domain of every valid
lattice (a tiling formulation of rigidity).

* With `k` ranging over powers of 2 (valid for every odd `M`), such `X` exist for `s = 3` (7 points)
  and `s = 4` (15 points: `0`, the six `±1` vectors with sum 0, and the eight `±(4δ_i − 1)`).
  So G2 holds for `s = 3, 4` by pure packing.
* For `s = 5` there is none. An `X` of size 31 would be a transversal of the binary lattice. The
  exhaustive transversal search finds none with entries `|e_i| ≤ 6`. Allowing every `k` coprime to
  31 does not help either (none with `|e_i| ≤ 4`). The largest clique found has 24 points.

**Conclusion.** From `s = 5` on, difference-set packing in the relation lattice cannot reach the
Mersenne modulus, even with every dilation the modulus allows. Like covering in §6.2, a proof has
to use validity beyond "the lattice avoids a fixed set of differences". It must use how the
relations of a single set fit together.

### 6.27 Balanced sets, parity colourings, and the A-type bound in all abelian groups (2026-12-06)

Programs: `experiments/mersenne_rigidity/parity_clique.py`, `experiments/abelian_typeA/`
(`gen.c`, `colk.c`, `killers.c`), `experiments/rigidity_tiling/balanced_search.c`.

**Setting.** Let `M` be odd. A half-turn-free `n`-subset `B` of `Z/2M = Z/2 × Z/M` is the same as a
set `C` of `n` distinct residues mod `M` together with a colouring `O ⊆ C` (the odd elements). Let
`R(C)` be the nonzero `Δ`-relations of `C` modulo `M`. Then `B` is valid iff `Σ_{i∈O} d_i` is odd
for every `d ∈ R(C)`. Only `d mod 2` matters, so the valid colourings of a fixed `C` are the
linear functionals `f` on the even-weight space `E_n ⊂ F_2^n` with `f ≡ 1` on the reductions
`R̄(C)`. They form an affine subspace, possibly empty. Two consequences:

* If `B` is valid, then `d + d' ∉ Δ` for any `d, d' ∈ R(C)`: their `−1` entries meet.
* The same holds for `(Z/2)^k × K` with `|K|` odd. A tuple without order-2 differences is a set `C`
  of distinct elements of `K` with a colouring `col : C → (Z/2)^k`. It is valid iff
  `Σ d_i col_i ≠ 0` for every `d ∈ R(C)`. Equivalently, the kernel of `col` (a subspace of `E_n`
  of codimension at most `k`) misses `R̄(C)`.

**Balanced sets.** Call `B` *balanced* if both colour classes have size at least 2. Even rigidity
reduces to Mersenne rigidity once balanced sets are excluded at `2M = 2^n − 2` (§6.1). The least
`N ≡ 2 (mod 4)` with a balanced half-turn-free valid `n`-set is 22, 42, 78 for `n = 4, 5, 6`
(`balanced_search.c`, case A).

* *Packing (`parity_clique.py`).* Look for `X ⊂ H` whose pairwise differences can never lie in the
  relation lattice of `C`. Such differences are `2^j·k·w` (`k` odd and coprime to `M`), where `w ∈ ±Δ`
  is either parity-even or of the form `δ_i − δ_j` (residues are distinct). Then `|X| ≤ M`.
  The target is `|X| = 2^(n−1) > M = 2^(n−1) − 1`.

  | `n` | colour classes | largest `X` | target |
  |---|---|---|---|
  | 4 | 2 + 2 | 11 | 8 ✓ |
  | 5 | 2 + 3 | 16 | 16 ✓ |
  | 6 | 3 + 3 | 26 (box `R = 3`) | 32 ✗ |

  Without the `δ_i − δ_j` rule the clique sizes are only 7 (`n = 4`) and 13 (`n = 5`). Using the
  index-`2M` lattice instead is weaker (10 against 15 at `n = 4`). So packing dies at `n = 6`, as it
  did for Mersenne rigidity at `s = 5`.
* *Killers are short (`killers.c`).* For every `n`-set `C ∋ 0` modulo `M = 2^(n−1) − 1` and every
  balanced colouring, some parity-even `Δ`-relation has every multiplicity `≤ 3` and changes at most
  5 coordinates, for `n = 4, 5, 6` (3,562,650 pairs at `n = 6`). **[Corrected in §6.36: the two
  bounds were computed for possibly different killers; jointly they fail for 2,160 pairs.]** This is much shorter than the
  multiplicity 5 that capped validity needs to force the binary set (§6.26). It suggests that
  balanced colourings die for a local reason, but no proof is known.

**The A-type bound in all finite abelian groups (`gen.c`).** Proposed generalisation: *if `G` is a
finite abelian group carrying a valid `s`-tuple with no order-2 differences, then `2^s ≤ |G| + 2`.*
For cyclic `G` this is the weak A-type conjecture. The general-abelian extremal family
`Z/3 × (Z/2)^(n−2)` of §3 has order-2 differences, so it is not a counterexample. Exhaustive checks
(0 in the tuple, every subset):

* `s = 4`: no valid tuple in `Z2²`, `Z2×Z4`, `Z2³`, `Z3²`, `Z2×Z6`.
* `s = 5`: none in any of the 15 non-cyclic groups of order `< 30`, among them `Z2×Z14`, `Z2²×Z7`,
  `Z3×Z9`, `Z5²` and `Z2³×Z3`.
* `s = 6`: none in any non-cyclic group of order 44–63. That is `Z2×Z22`, `Z3×Z15`, all five
  non-cyclic groups of order 48, `Z5×Z10`, `Z2×Z26`, `Z3×Z18`, `Z3²×Z6`, `Z2×Z28`, `Z2²×Z14`,
  `Z2×Z30`, `Z7²` and `Z3×Z21`. Orders below 42 are excluded by `no_two_torsion_diff_linear_gap`.
* For odd orders: `(Z/3)³` (order 27) carries valid 4-tuples but no valid 5-tuple, and `Z5²`, `Z3×Z9`
  carry none either. So for `s ≤ 6`, every odd-order group with a valid `s`-tuple has order at
  least `2^s − 1`.

So for `s ≤ 6` the bound holds in every finite abelian group. Every group of order `2^s − 2` or
`2^s − 1` that carries such a tuple is cyclic (`Z3×Z21` has none, while `Z63` does). A general-abelian
statement allows induction through non-cyclic quotients and products (for example
`Z/2M ≅ Z/2 × Z/M` and the colouring picture above). A cyclic-only statement does not.

### 6.28 Why short killers exist: the "one 2" lemma (conjecture), verified for `n ≤ 7` (2026-12-06)

Programs: `experiments/abelian_typeA/` (`killers2.c` least cap, `killers3.c` least number of
entries equal to 2, `killsup.c` least support, `hard.c` lists the hard cases). Outputs:
`k7.txt`, `kt7.txt`, `ks7.txt`.

**The phenomenon of §6.27, sharpened.** Call `d ∈ H \ {0}` *short* if every entry is in
`{−1, 0, 1}` except at most one entry equal to 2. A short `d` with `Σ d_i c_i ≡ 0` is one of two
coincidences between disjoint `P, Q ⊆ C`:
* `|P| = |Q|` and `ΣP = ΣQ` (no 2);
* `|Q| = |P| + 2` and `2a + ΣP = ΣQ` for some `a ∉ P ∪ Q` (one 2, at `a`).

In both cases the parity condition `Σ_{i∈O} d_i ≡ 0` is simply `|P ∩ O| ≡ |Q ∩ O| (mod 2)`.

> **Lemma K (conjecture).** Let `M` be odd with `M ≤ 2^(n−1) − 1`, let `C` be `n` distinct residues
> mod `M`, and let `O ⊆ C` with `2 ≤ |O| ≤ n − 2`. Then `C` has a short relation with
> `|P ∩ O| ≡ |Q ∩ O| (mod 2)`.

A short relation lies in `Δ`, so it is a relation of the lift `B ⊂ Z/2M`. Hence Lemma K at
`M = 2^(n−1) − 1` says that **no balanced half-turn-free valid `n`-set exists modulo `2^n − 2`**.
That is the missing step of §6.1. Together with `even_modulus_parity_decomposition`, Mersenne
rigidity and the binary-weight pinning, it would make even rigidity a consequence of Mersenne
rigidity. Lemma K does not mention validity: it is a statement about every `n`-set.

**Verified (exhaustive, `0 ∈ C`, every balanced colouring up to complement).**

| `n` | odd `M` checked | (C, O) pairs at the largest `M` | needs a 2 | no killer |
|---|---|---|---|---|
| 4 | 5, 7 | 60 | 24 | 0 |
| 5 | 5 … 15 | 10,010 | 4,200 | 0 |
| 6 | 7 … 31 | 3,562,650 | 1,053,600 | 0 |
| 7 | 63 | 3,442,573,064 | 602,893,284 | 0 |

**Sharpness.** The statement is tight near `2^(n−1)`:
* *Killers with every multiplicity `≤ 3`* (any number of 2s) exist for every odd `M` up to
  7, 17, 33 (`n = 4, 5, 6`). They first fail at 9, 19, 35. At 19 and 39 the counterexamples are
  binary: `C = {0, 1, 2, 4, 8, …}` with `O` the large powers.
* *Short killers (at most one 2)* already fail at `n = 6`, `M = 33`, where 360 pairs need two 2s.
  So for `n = 6` Lemma K holds exactly up to `2^(n−1) − 1`.

**Killers are global, not local.** At `M = 2^(n−1) − 1` the least support of a cap-3 killer is
3, 4, 5, 6 or `n`. Full support is needed for 2,160 pairs at `n = 6` and for 252 pairs at `n = 7`,
for example `C = {0, 1, 3, 7, 15, 38, 50}` mod 63, `O = {1, 3, 15, 38}`. So no finite list of
small configurations (3-term progressions, additive quadruples, …) can prove Lemma K. In
anchored language, a short killer is a collision `Σ_S(c − a) = Σ_T(c − a)` in the anchored cube
of some anchor `a`, with `||S| − |T|| ≤ 2` and equal parity labels.

**Why the obvious proofs fail.**
* *Pigeonhole / packing.* Any fixed family `X ⊂ H` whose pairwise differences are all forbidden
  gives `|X| ≤ M`. Such families reach only 26 points against the 32 needed at `n = 6` (§6.27),
  even with 2-saturation and the distinctness rule. Lemma K holds anyway, so the proof must choose
  its family depending on `C`, or combine several relations (lattice closure), as in the
  three-relation obstruction of §6.22.
* *Averaging over translates or characters.* The anchored cube has exactly `M + 1` points. A
  Fourier count with a kernel supported on size differences `≤ 2` loses a factor of about
  `√n`, because the cube spreads over about `√n` layers. On the binary set there are no
  `{−1, 0, 1}` relations at all, only the one-2 relations `2·2^i = 2^(i+1) + 0`. So any analytic
  count must be exact on the binary family.
* *Polynomial method (Chevalley–Warning with Legendre-symbol variables).* It needs `n ≥ M`,
  which is useless at `n ≈ log₂ M`.

**A structural reformulation for valid `B`.** If every relation is parity-odd and `a ∈ E`, put
`D_E = {c − a : c ∈ E \ {a}}` and `D_O = {c − a : c ∈ O}`. Then both
`Σ(D_E) + Σ_even(D_O)` and `Σ(D_E) + Σ_odd(D_O)` are direct sums of size `2^(n−2)`. Here `Σ`
denotes all subset sums, and `Σ_even`, `Σ_odd` those over subsets of even or odd size. Their
union has `2^(n−1) = M + 1` elements counted with multiplicity, so they meet. Every anchored
collision is parity-odd. Lemma K says this cannot happen when `M = 2^(n−1) − 1` and the colouring
is balanced.

**Status.** Lemma K is a clean, validity-free conjecture. It is verified for `n ≤ 7` at the
critical modulus, and it would remove the even-rigidity hypothesis. A proof needs an adaptive
(set-dependent) argument; it is the same obstacle as for Mersenne rigidity.

### 6.29 Lemma K as linear algebra over `F_2`; the case `|O| = 2` (2026-12-06)

Programs: `experiments/abelian_typeA/span.c`, `consistent.c`.

**`F_2` form.** For a short relation `d`, its parity vector is `w = d mod 2`. The entry 2 and
the zero entries vanish, so `w = 1_{P ∪ Q}`, of even weight. A colouring `f ∈ F_2^n` escapes
every short killer iff `⟨f, w⟩ = 1` for all `w ∈ W(C)`. The escaping colourings form either the
empty set or a coset `f₀ + W^⊥`, and `1 ∈ W^⊥` (complements). The system is inconsistent exactly
when an odd number of short relations sum to a vector in `2Z^n`. Lemma K says that **every
escaping colouring is a singleton** `e_b` (or its complement).

**Data at `M = 2^(n−1) − 1`.**

| `n` | sets | rank of `span W` (count) | consistent sets | solution weights |
|---|---|---|---|---|
| 4 | 20 | 2 (12), 3 (8) | 8 | all 1 |
| 5 | 1,001 | 2 (150), 3 (640), 4 (211) | 50 | all 1 |
| 6 | 142,506 | 3 (19,500), 4 (87,750), 5 (35,256) | 576 | all 1 |

* The span is often far from full (the maximum is `n − 1`). Then the system is always
  inconsistent, through an odd dependency among short relations. Solutions appear only at
  rank `n − 1`, and at rank `n − 2` for `n = 5` (two singleton solutions).
* A consistent set need not be "binary plus one point". For `n = 6`, only 36 of the 576 solutions
  have `C \ {b}` an affine binary set. An example is `C = {0, 1, 2, 5, 7, 15}` mod 31 with
  `b = 0`. Short relations therefore force the colouring, not the set. Rigidity of `C` needs
  longer relations.

**The case `|O| = 2` for valid lifts (all relations, not only short ones).** Let `O = {u, v}`,
`R = E` and `w = (u + v)/2` (`M` odd). Consider the multisets
`m(S, α, β) = 1_S + α·δ_u + β·δ_v` with `S ⊆ R` and `α + β = n − |S|`. All of them have the
same parity `Σ_O m ≡ n − |S|`. The difference of two of them is a `Δ`-relation, up to sign, unless
the anchor differences cross by `≥ 2` in opposite directions. Inside one size layer this allows
only two splits per `S` (`α − β ∈ {δ, δ + 2}`), so each parity class gets at most `2^(n−2)`
points. That is half of what pigeonhole needs. The clique search confirms the cap: `n = 6` with
4 + 2 colours gives 26 against 32, the same as 3 + 3. For `n = 5`, 3 + 2 reaches 16 only because
of extra exclusions (distinctness, odd multipliers). So `|O| = 2` is not easier for packing.

**What a proof must do.** Pigeonhole guarantees one anchored collision per anchor (`M + 1`
points in `M` residues). In a balanced valid lift each such collision is parity-odd. A
contradiction needs **two** collisions whose difference is a short parity-even vector. That is a
lattice-closure step (`r₁ − r₂ ∈ L`), the same kind as the three-relation obstruction of §6.22.
So the natural next tool is a relation-level branch-and-cut for the balanced statement at
`n = 6, 7`, of the kind in §6.25. Its certificates may show which two-collision patterns always
occur.

### 6.30 One-level adaptive packing: balanced exclusion for `n = 6, 7` up to near-full-sum relations (2026-12-06)

Programs: `experiments/mersenne_rigidity/adaptive_clique.py` and `adaptive_clique.c` (same
algorithm, C for `n = 7`), `fullsum_sets.c`. Outputs: `experiments/mersenne_rigidity/adaptive_out/`.

**Idea.** Static packing (§6.27, §6.29) uses one family `X ⊂ H` for every set and stops at 26 < 32
for `n = 6`. A proof must depend on the set. The cheapest set-dependent input is free: for any
anchor `a`, the anchored cube has `2^(n−1) = M + 1` points, so it has a collision
`r = 1_S − 1_T − k·e_a ∈ L` (`S ∩ T = ∅`, `a ∉ S ∪ T`, `k = |S| − |T| ≥ 0` after a sign change).
Every anchored difference lies in `±Δ`, so in a balanced valid lift `r` is **parity-odd**. Branch on
the shape of `r` up to the colour-class symmetry, `(es, et, os, ot)` = numbers of even / odd
elements in `S` and `T`. For each shape, `X` is a clique if every difference `d` has some
`j ∈ [−J, J]` with `d + j·r` forbidden. Forbidden means `d + j·r = 2^i·k'·w` with `k'` odd and
coprime to `M`, `w ∈ ±Δ`, and `w` parity-even or `w = e_p − e_q`. If `d ∈ L`, then every `d + j·r` is in
`L`, so a clique of size `M + 1` rules the shape out. Box `R = 2`, `J = 2`, `M = 2^(n−1) − 1`.

> **[Withdrawn, §6.36.]** The programs also counted `d + j·r = 0` as forbidden. A pair with
> `d = −j·r` collides legitimately, so the cliques below are not valid packings and the results
> table is not a proof. Balanced exclusion for `n = 6, 7` rests on §6.32 instead.

**Results.**

| `n` | colourings (even + odd, anchor even) | shapes | cliques of size `M + 1` | failures |
|---|---|---|---|---|
| 5 | 2+3 | 7 | all (sizes 23–45 against 16) | none |
| 6 | 3+3, 2+4, 4+2 | 16 + 7 + 8 | all but one | `r = (−5, 1, 1, 1, 1, 1)` (3+3): the **full sum** `ΣC = n·a` |
| 7 | 2+5, 3+4, 4+3, 5+2 | 16 + 16 + 28 + 13 | all but six | only `T = ∅` with `|S| ∈ {n − 2, n − 1}` (`k = 5, 6`) |

Anchors in the odd class are covered by the swapped colouring. Every failing shape is a **full**
or **near-full** sum: `Σ_{c ∈ C \ {a}} (c − a) = 0`, or the same with one element `b` left out. Its
large anchor entry cannot be cancelled by small `j`, and the failing clique sizes (26 at `n = 6`;
32–34 at `n = 7`) equal the static ones.

**Escaping through another anchor.** The anchor is ours to choose. A counterexample must
therefore have, at **every** anchor `c`, only full or near-full collisions. In particular
`σ ≡ n·c` or `σ ≡ (n − 1)·c + b` for some `b ∈ C \ {c}` (`σ = ΣC`). Both say that the affine map
  `φ(x) = σ − (n − 1)·x`
sends `c` into `C`. So **a counterexample is `φ`-closed**, `φ(C) ⊆ C`, in the same way that the
binary set is closed under doubling. Exhaustive count with `0 ∈ C` (`fullsum_sets.c`):
* `n = 6`, `M = 31`: 30 of 142,506 sets are `φ`-closed. Here `φ` is a bijection
  (`gcd(5, 31) = 1`). For `n = 6` only the full sum fails, which would give `6(c − c') ≡ 0`, so
  in fact no set survives.
* `n = 7`, `M = 63`: 407 of 61,474,519 sets are `φ`-closed (`gcd(6, 63) = 3`, so `φ` is not
  injective).

These few sets have short killers for every balanced colouring (§6.28), so for `n ≤ 7` the
exclusion follows from one adaptive level plus a small residual family. For `n = 6` it is a
complete computer proof that needs no search over sets.

**Route to all `n`.** Two statements would prove the balanced exclusion, and with it even
rigidity ⇐ Mersenne rigidity:
* **(A)** For every anchored collision shape other than the (near-)full sums, there is a family of
  `2^(n−1)` points in `H` that is a clique modulo `r`. This needs an explicit construction
  parametrised by `(es, et, os, ot)`. The cliques found have plenty of slack: 23–45 against 16 at
  `n = 5`.
* **(B)** `φ`-closed sets (`φ(x) = σ − (n − 1)x`) have no balanced valid lift. This is an
  algebraic family. When `gcd(n, M) = 1`, translating the centroid `σ/n` to 0 makes `C` invariant
  under multiplication by `λ = 1 − n`. So `C` is a union of `λ`-orbits, and each full orbit sums
  to 0. That gives many relations.

(B) looks tractable. (A) is the real work, but it is now a construction problem with explicit
targets for each shape, not a search over sets.

### 6.31 Statement (B) proved: for `n ≥ 5` some anchor always has a short collision (2026-12-06)

Programs: `experiments/mersenne_rigidity/onlyfull.c`, `residual.c`, `classify.c`.

Notation: `m = n − 1`, `M = 2^m − 1`, `C ⊂ Z/M` with `|C| = n`. At an anchor `c ∈ C`, the
**anchored cube** is the list of the `2^m` sums `Σ_{x ∈ U} (x − c)`, `U ⊆ C \ {c}`. A collision
reduces to disjoint `(S, T)`. It is **short** unless `T = ∅` and `|S| ≥ m − 1` (up to sign).
§6.30 claimed (invalidly, see §6.36) that, in a balanced valid lift at `n = 6, 7`, every collision
shape except the (near-)full ones is ruled out by a clique. The next theorem shows the (near-)full shapes cannot
occur alone. It is proved for all `n`, and it does not use colourings.

**Theorem B.** For `n ≥ 5` and every `n`-set `C ⊂ Z/(2^(n−1) − 1)`, some anchor has a short
collision.

> **[Superseded, §6.36.]** The next paragraph relied on the §6.30 cliques, which are invalid.
> Balanced exclusion for `n = 6, 7` is now proved by Rule 1 and `intersect.c` (§6.32). Theorem B
> stands on its own.

~~Together with §6.30 this gives: for `n = 6` and `n = 7` there is no balanced half-turn-free
valid set mod `2^n − 2`. The `n = 7` case rests on the 73 clique certificates (`ad7_*.txt`) plus
Theorem B. The 407 `φ`-closed sets need no separate argument.~~

**Proof.**

*Step 1: collision types.* Fix `c` and write `Y = (C − c) \ {0}` (`m` nonzero residues). Suppose
`c` has no short collision. A pair `(P, U)` with equal sums whose reduction is (near-)full is
`(Y, ∅)` or `(Y \ {y}, ∅)` / `(Y, {y})`. The condition `Σ_{Y \ {y}} = 0` is shared by the last two
pairs. Two different such conditions cannot both hold, since `Y` has distinct nonzero entries.
Because `2^m > M` some collision exists, so exactly one of the following holds:
* **F**: `ΣY = 0`. This is the only collision, so the `2^m − 1` proper subset sums are distinct
  and cover `Z/M`.
* **N(y)**: `Σ_{Y \ {y}} = 0` for one `y ∈ Y`. There are exactly two collisions, `∅ ~ Y \ {y}` and
  `{y} ~ Y`.

*Step 2: a domino lemma.* Suppose `A ⊂ Z/M` satisfies `A ⊔ (A + g) = Z/M \ {t}` (a disjoint union).
Then `g` is a unit and `A = {t + k·g : k odd, 1 ≤ k ≤ M − 2}`.
Proof: membership in `A` must alternate along every cycle of `x ↦ x + g`. Every cycle has odd
length `M / gcd(g, M)`. So there is only one cycle, and it is broken at `t`. ∎

*Step 3: type N.* Let `D = Y \ {y}` and let `A` be the set of proper subset sums of `D`
(`|A| = 2^(m−1) − 1`). The subset sums of `Y` are `A`, `A + y` and two doubled values. Summing
them gives `t = y/2` for the one missed residue, so `A ⊔ (A + y) = Z/M \ {y/2}`. By Step 2, `y` is
a unit and `A = y·{(2k + 1)/2 : k odd}`. Computing mod `M = 4K − 1` (`K = 2^(m−2)`) gives
  `E := D / (2y)` has its proper subset sums **exactly the interval** `I = [−(K − 1), K − 1]`,
  each sum once, and `ΣE = 0`.

*Lift to the integers.* Represent each `e ∈ E` by its integer in `I` (singletons are proper
subsets). Add the positive elements one at a time. A partial sum that first exceeds `K − 1` lies
in `[K, 2K − 2]`, which is not in `I` mod `M`. So the sum of the positive elements is at most
`K − 1`, the sum of the negative elements is at least `−(K − 1)`, and every integer subset sum
lies in `I`. It follows that the integer total is `0`, and that `E` has both signs (an all-positive
`E` would have a total in `(0, 2K − 2]` that is `≡ 0`). Hence, as Laurent polynomials,
  `Π_{e ∈ E} (1 + z^e) = 1 + Σ_{|j| ≤ K−1} z^j`, and so
  `Π_{e ∈ E} (1 + z^{|e|}) = z^{K−1} + (1 + z + … + z^{2K−2}) = (1 + z^{K−1}) · Π_{i=0}^{m−3} (1 + z^{2^i})`.

*Cyclotomic factorisation.* `1 + z^a = Π Φ_d` over `d | 2a`, `d ∤ a`. On the right-hand side,
`Φ_{2^j}` for `j ≥ 2` appears once. `Φ_2` appears twice. `Φ_{2d}` for every `d | K − 1`, `d > 1`
appears once. Matching factors forces the multiset `{|e|}` to be
`{1, 2, …, 2^(m−3), K − 1}`. From `ΣE = 0` all powers of two then share one sign. So
  `E = ±{1, 2, 4, …, 2^(m−3), −(2^(m−2) − 1)}`, and
  `C = c + y·({0, 1} ∪ ±{2, 4, …, 2^(m−2), −(2^(m−1) − 2)})`.

*Step 4: type F.* Pick any `y₁ ∈ Y` and let `D = Y \ {y₁}`. The proper subset sums of `Y` are the
sums of `D` (`2^(m−1)` of them, one of which is `s_D = −y₁`) and the proper sums of `D` plus
`y₁`. So `A' ⊔ (A' + y₁) = Z/M \ {−y₁}`. Step 2 gives `y₁` a unit, and the subset sums of
`D / (2y₁)` are exactly `[0, 2^(m−1) − 1]`. This is an interval of length `2^(m−1) = (M + 1)/2`.
For each `e`, the sums split as `J = A_e ⊔ (A_e + e)`. The length bound lets us lift this to an
integer tiling of an interval by `{0, ê}`, which forces `2|ê|` to divide `2^(m−1)`. The `|ê|`
are distinct (`e, −e ∈ E` would collide with `∅`), so they are `1, 2, …, 2^(m−2)`. The interval
starts at `0`, so all signs are `+`. Hence
  `C = c + y₁·{0, 1, 2, 4, …, 2^(m−1)}`.

*Step 5: conclusion.* Suppose every anchor of `C` had no short collision. Classify `C` at any one
anchor. Each of the three normal forms contains a 3-term progression `b − u, b, b + u` (`u ≠ 0`):
* `{0, y, 2y}` in F and in N with sign `+`;
* `{0, −2y, −4y}` in N with sign `−`, which needs `m ≥ 4`.

At the anchor `b` the pair `{b − u, b + u} ~ ∅` is a collision with `|S| = 2 < m − 1` once
`m ≥ 4`, that is `n ≥ 5`. This collision is short. ∎

**Computer checks (exhaustive, `0 ∈ C`).**
* `onlyfull.c`: at `n = 5, 6`, no set has more than **one** anchor without short collisions
  (`n = 5`: 911 sets have none, 90 have one; `n = 6`: 142,110 have none, 396 have one).
* `residual.c`: sets with no short collision at any anchor. `n = 4`: 8, the translates and
  multiples of `{0, 1, 2, 4}` mod 7, which is why the theorem needs `n ≥ 5`. `n = 5, 6, 7`: none.
* `classify.c`: anchors without short collisions, sorted by normal form. Predicted counts are
  `φ(M)/m` (F) and `2·φ(M)` (N, two signs; at `n = 4` the two signs coincide). Observed:
  * `n = 4`: 2 + 6;
  * `n = 5`: 2 + 16;
  * `n = 6`: 6 + 60;
  * `n = 7`: 6 + 72.

  These match the predictions, with no other sets.

**Where this leaves the route of §6.30.** (§6.30's cliques are withdrawn, §6.36; Theorem B itself
is unaffected.) Statement (B) is now unconditional. The only open
input for "balanced exclusion for all `n`" is **(A)**: a clique of size `2^(n−1)` modulo every
**short** parity-odd anchored collision shape. This is the case computed for `n ≤ 7`
(`J = 2`, `R = 2`). Theorem B also shows the near-full shapes never need a clique.

### 6.32 Disjoint negative supports: a colour-free test that leaves only the binary sets (2026-12-06)

Programs: `experiments/mersenne_rigidity/apstar.c`, `intersect.c`. The 3-AP observations below
were suggested by Codex in reply to `BRIEF_balanced_exclusion.md`. The numbers are reproduced here.

**Rule 1.** In a valid lift every nonzero `r ∈ L ∩ Δ` is parity-odd. Take two such relations
`r, r'` with `r' ≠ −r`. Their sum `r + r'` is a nonzero parity-even element of `L`. It lies in `Δ`
exactly when the **negative supports** `{i : r_i = −1}` and `{i : r'_i = −1}` are disjoint. So,
if `C` has a valid lift with any colouring, balanced or not, **the negative supports of all
nonzero relations in `L ∩ Δ` pairwise intersect** (antipodal pairs `±r` excepted).

Three cheap families of relations in `L ∩ Δ`:
* **AP**: `2e_y − e_x − e_z` when `x + z = 2y`. The negative support is `{x, z}`. Validity makes
  `x` and `z` differently coloured.
* **QUAD**: `±(e_x + e_y − e_z − e_w)` when `x + y = z + w`. Both signs are in `Δ`.
* **CUBE**: a collision of the anchored cube at `a`, written `1_T + k·e_a − 1_S` with
  `k = |S| − |T| ≥ 0`. Both signs are in `Δ` when `k = 0`.

**Consequences for the AP graph** (Codex). Join `x` and `z` whenever their midpoint is in `C`.
By Rule 1 the edges pairwise intersect. So the graph is empty or a star; a triangle cannot be
2-coloured on every edge. In a star the centre has one colour and every leaf the other.

Combined with the normal forms of §6.31:
* **F** `c + u{0, 1, 2, …, 2^(m−1)}`: the star centred at `c` covers all of `C`. The edge `{c, c + u}`
  comes from `2·2^(m−1) ≡ 1`. So the centre is alone in its colour, and the set is unbalanced.
* **N+** (normalised, `L = 2^(n−3)`, `M = 4L − 1`): the disjoint edges `{0, 4}` (midpoint 2) and
  `{1, 2}` (midpoint `2L + 1`) mean there is no valid lift.
* **N−**: the disjoint edges `{0, −L}` (midpoint `−L/2`) and `{1, 2L − 2}` (midpoint `−L`) mean
  there is no valid lift.

Hence, strengthening Theorem B: **in a balanced valid counterexample (`n ≥ 5`), every anchor has a
short collision.** So (A) may be attacked at an anchor of our choice.

Codex's star test: anchor at the star centre. Every CUBE relation there must have `k > 0` and
`S ⊇` all leaves. Otherwise Rule 1 applies with an AP edge. Reproduced exactly:

| `n` | sets (`0 ∈ C`) | AP-free | have AP and pass | excluded |
|---|---|---|---|---|
| 5 | 1,001 | 0 | 140 | 861 |
| 6 | 142,506 | 10,980 | 720 | 130,806 |

**Rule 1 on all three families together (`intersect.c`, exhaustive, no colouring used):**

| `n` | `M` | sets | killed by Rule 1 | survivors | survivors with a balanced colouring (F₂ check) |
|---|---|---|---|---|---|
| 5 | 15 | 1,001 | 851 | 150 (10 binary) | 0 |
| 6 | 31 | 142,506 | 142,470 | **36 = all affine binary images** | 0 |
| 7 | 63 | 61,474,519 | 61,474,477 | **42 = all affine binary images** | 0 |

The pair that kills a set:
* `n = 6`: AP-only 65,286; needs QUAD 58,537; needs CUBE 18,647.
* `n = 7`: AP-only 22.6M; needs QUAD 29.7M; needs CUBE 9.2M.

At `n = 6` the 10,980 AP-free sets are all killed. 10,920 of them have a QUAD; the other 60 are
killed by CUBE pairs. At `n = 7` the run took 8.6 CPU-minutes. Its 42 survivors were checked
separately to be exactly the affine images of `{0, 1, 2, 4, …, 32}` that contain 0.

**Conjecture S (colour-free).** For `n ≥ 6` and `M = 2^(n−1) − 1`, every `n`-set `C ⊂ Z/M` that is
not an affine image of `{0, 1, 2, 4, …, 2^(n−2)}` has two AP / QUAD / CUBE relations, not
negatives of each other, with disjoint negative supports.

Conjecture S would imply the following. Every half-turn-free valid `n`-set mod `2^n − 2` reduces
mod `M` to a binary set. Its colouring is then forced to be the star (centre alone). So
**balanced exclusion holds, and the residues are pinned without using Mersenne rigidity**. The
threshold `n ≥ 6` is the same as in even rigidity (`m ≥ 5`). At `n = 5` there are 140 non-binary
survivors, none balanced.

Status:
* `n = 6, 7`: an independent computer proof of balanced exclusion, much shorter than the cliques
  of §6.30.
* General `n`: Conjecture S is now the cleanest single target. It is a statement about short
  relations of one set mod `2^(n−1) − 1`, with no colouring and no lattice packing.

### 6.33 Toward Conjecture S: small-excess anchors, the AP triangle, and the AP-free branch (2026-12-06)

Programs: `experiments/mersenne_rigidity/excess.c`, `local.c`, `killstat.c`, `minsupp.c`, `s8.c`.
Parts (b), (c) and (e) are from a second Codex reply. They were checked here (proof read,
example recomputed, (e) re-run).

Notation as in §6.31: `Y = (C − a) \ {0}` (`m` elements). The **excess** of the anchor is
`e_a = 2^m − |image of the anchored cube|`. Since `2^m = M + 1`, the cube misses `e_a − 1`
residues.

**(a) Excess 1 ⇒ signed binary.** Assume `e_a = 1`, so the cube covers `Z/M` with one value
doubled. Then the colliding pair `(P, U)` has `P ⊔ U = Y`: an unused coordinate would give a second
pair. Take any `y₁ ∈ Y` and let `A` be the set of subset sums of `Y \ {y₁}`. It has `2^(m−1)`
distinct values, because `y₁` separates the pair. Moreover `A ∪ (A + y₁) = Z/M` with
`|A ∩ (A + y₁)| = 1`.
* Along a cycle of `x ↦ x + y₁`, the 0/1 membership in `A` has no `00` and exactly one `11`
  overall. Odd cycles force a single cycle, so `y₁` is a unit.
* The sequence is then `1 0 1 0 … 1 1`, so `A = v + 2y₁·{0, 1, …, 2^(m−1) − 1}`, an arithmetic
  progression.
* Lemma G (§6.31, Step 4) gives `Y \ {y₁} = 2y₁·{±1, ±2, …, ±2^(m−2)}`.

Hence `C = a + u·{0, ±1, ±2, …, ±2^(m−1)}` (any signs). Conversely, every signed binary set has
excess exactly 1.

**(b) Excess 2 (Codex).** Complementation `U ↦ Y \ U` maps the fibre of `v` to the fibre of `ΣY − v`.
* A single triple fibre would be closed under complementation, so it would have even size. That
  is impossible.
* A self-complementary pair needs `2v = ΣY`, which happens for one value only.

So the two doubled values are complements of each other and come from **one** relation with
support `m − 1`. Flipping the sign of the generators on the `T` side turns it into a `T = ∅`
relation and translates the cube. Theorem B then gives normal form F or N for the sign-flipped set.

**Consequence (AP-free branch).** Every set from (a) or (b) contains `0` and `±u, ±2u, ±4u` (this
needs `m ≥ 3` for (a) and F, and `m ≥ 5` for N). Any choice of signs gives a 3-AP:
* two adjacent equal signs give `0, u, 2u`;
* alternating signs give `−2u + 4u = 2u`.

Also, distinctness after sign flips is guaranteed by AP-freeness, since `y = −y'` makes `a` a
midpoint. Hence: **if `C` has no 3-AP and `n ≥ 6`, every anchor has excess ≥ 3**, i.e. misses at
least two residues.

**(c) AP triangle (Codex).** Let `x, y, z` be a triangle in the AP graph with midpoints
`p = (x+y)/2`, `q = (x+z)/2`, `r = (y+z)/2`.
* Two midpoints inside the triangle force `3(x − y) = 0`. So if `3 ∤ M`, two edges sharing a vertex
  `x` have midpoints `p, q` outside the triangle.
* Then `p + q = x + r` is an AP relation (`x = r`) or a QUAD. Its negative support `{p, q}` is
  disjoint from the edge `{x, y}`. This gives an S-witness directly, without colourings.
* `3 | M` exactly when `n` is odd, so **for even `n` the triangle case is done**.

For odd `n` the triangle may be a coset of the subgroup of order 3. Codex reduces this case to the
quotient `Z/(M/3)`: a set of size `n − 2` whose anchored cubes are all injective. It reports none
for `n = 7` (`Z/21`) and `n = 9` (`Z/85`). Not reproduced here.

**(d) One anchor is not enough.**
* Many anchors have pairwise-intersecting negative supports among their own cube relations even
  with AP/QUAD added: 41,076 of 855,036 at `n = 6`, 41,040 of which still have a short collision.
* Self-killing anchors appear from excess 3 on, but anchors of excess up to 15 can survive alone
  (`excess.c`).
* The best killing pair always has small supports at `n = 6` (`killstat.c`; max support of the
  pair: 3 for 68,250 sets, 4 for 71,280, 5 for 2,940). For large `n`, however, short relations
  become rare, so a general proof has to use cube collisions.

**(e) Cross-anchor step in the AP-free branch (Codex's proposal, verified).** **Some** CUBE relation
`r` whose negative support `N(r)` has minimum size has an anchor `b ∈ N(r)` with a cube relation
`r'` such that `N(r') ∩ N(r) = ∅`. (Existential in `r`: the "every minimum `r`" form is false, §6.36.)
* Codex's example: `C = {0, 1, 3, 8, 12, 18}` mod 31. It uses `3·0 = 1 + 12 + 18` and
  `2·12 + 18 = 0 + 3 + 8`.
* `minsupp.c` checks the statement on every AP-free and QUAD-free set:
  * `n = 6`: 60 sets, all one affine class, all pass;
  * `n = 7`: **204,960 sets, all pass**.

**(f) Conjecture S at `n = 8` (`s8.c`).** `M = 127` is prime, so every 8-set has an affine image
containing `{0, 1}`. A DFS prunes by AP/QUAD Rule-1 pairs as the set grows, which is valid since
relations persist in supersets. It finishes with all anchored-cube collisions.
* **Result:** 889,162,352 leaves survive AP/QUAD pruning. Exactly **8 survivors**, and they are the
  8 affine images of `{0, 1, 2, 4, …, 64}` that contain `{0, 1}`. Run time: 15.8 CPU-minutes.
* So **Conjecture S holds for `n = 6, 7, 8`**.

**What the `n = 8` result gives.**
* Every half-turn-free valid 8-set mod `254 = 2(2^7 − 1)` reduces mod 127 to an affine binary set.
* Its colouring is the star: the binary set's AP graph is a star centred at the image of 0 that
  covers `C`, so the centre is alone in its colour.
* The lift is then unique by CRT.

This is even rigidity at `m = 7`, for `n = 6, 7, 8` (`m = 5, 6, 7`) with Rule 1 as the only
ingredient. The proof is by computer (exhaustive C search, not yet Lean-checked) and does not
use Mersenne rigidity.

**Remaining for all `n`.**
1. *AP case, star.* The AP graph is a star with centre `a`. Every relation must meet each edge
   `{a, v}`, so every anchored collision at `a` has `S ⊇` leaves and `k ≥ 1`. Show that this forces
   binary.
2. *AP case, triangle, odd `n`.* The order-3 coset reduction in (c).
3. *AP-free.* Prove the minimum-support cross-anchor statement (e), using excess ≥ 3 at every
   anchor from (b).

### 6.34 Piece 3, first attack on the star case: what one anchor and the minimum-support rule can and cannot do (2026-12-06)

Programs: `experiments/mersenne_rigidity/star.c`, `msall2.c`, `msheavy.c`.

**Lemma (no triple fibres).** In a Rule-1-free set, every anchored cube has fibres of size at
most 2.

Proof. Write `p_U = 1_U − |U|·e_a`. If `p_V − p_U ∈ L`, then `p_V − p_U ∈ Δ` whenever
`|U| ≥ |V|`. Take three subsets with one sum, ordered `|U₁| ≥ |U₂| ≥ |U₃|`. Then
`(p_{U₂} − p_{U₁}) + (p_{U₃} − p_{U₂}) = p_{U₃} − p_{U₁}` is a nonzero element of `L ∩ Δ`. It is the
sum of two `Δ`-relations, so it is parity-even. ∎

Consequences. The excess `e_a` equals the number of doubled values, and `e_a − 1` residues are
missed. Complementation pairs the doubled values. Only one of them can be self-complementary,
namely `2v = ΣY`, coming from a relation of full support.

**The star case is not small at its centre.** Count pairs (set, centre) at `n = 6` that pass
Codex's centre test (every collision at the centre has `k ≥ 1` and `S ⊇` the leaves). There
are 4,176:
* single edge (`l = 1`): excess 4–9;
* `l = 2`: excess 3;
* `l = 5`: the binary sets, excess 1.

So, as in the AP-free branch, the work is cross-anchor.

**Minimum-support rule, all sets at `n = 6`.** Rule: take a relation `r` with minimum `|N(r)|`
and look for an anchor `b ∈ N(r)` with a CUBE relation `r'` such that `N(r') ∩ N(r) = ∅`.
* It works for 142,110 of 142,506 sets.
* The 396 failures are the 36 binary sets plus 360 non-binary sets. These 360 have no anchor
  without short collisions, so Theorem B does not cover them.
* In those failures the minimum relation is a QUAD (both signs). Example: in
  `{0, 1, 3, 7, 10, 18}` mod 31 the minimum relation is `0 + 10 = 3 + 7`, and **no** killing pair
  involves it. The killing pairs are heavy relations with `|N| = 3`, e.g.
  `3·0 = 3 + 10 + 18` at anchor 0 against `3 + 2·18 = 0 + 1 + 7` at anchor 18 (`b = 18 ∈ N(r)`).
* Restricting `r` to **heavy** relations (some coefficient `≥ 2`) fixes these, but 570 sets
  still fail (`msheavy.c`). Their minimum heavy relation is an AP edge (the star case), or they
  are AP-free with QUADs (210 sets).

Codex's form is AP-free, QUAD-free, `r` **some** CUBE with minimum `N` (existential; §6.36). It held for all 204,960 such
sets at `n = 7`, but it does not extend unchanged.

**Working picture for piece 3.** Three regimes, each needing its own cross-anchor witness:
* **(i)** AP present: an AP edge `{a, v}` forces every relation to meet `{a, v}`.
* **(ii)** AP-free with a QUAD: every relation's `N` meets both sides of the QUAD.
* **(iii)** AP-free and QUAD-free: the minimum-`N` heavy CUBE with `b ∈ N(r)`, verified at
  `n = 7`.

Regimes (i) and (ii) give each other relation a strong "hitting" constraint. The next step is to
use it as in Theorem B: a constraint "every collision at `b` hits the set `H`" makes the cube of
`C \ H` at `b` injective, as with the leaf `v` in the centre test. Then a counting or domino
argument has to show that this injectivity is impossible.

### 6.35 Three new S-witness lemmas (Codex, round 4) and the equality case of the order-3 bound (dot) (2026-12-06)

Programs: `experiments/mersenne_rigidity/sixpt.c`, `experiments/abelian_typeA/order3_equality.c`.
All proofs below were checked by hand here. All counts were re-run.

**Lemma Q2 (two QUADs; Codex).** If `C` has two different QUADs, it has an S-witness.

Proof. Both sides of each QUAD are negative supports. If every side of the second QUAD met
both sides of the first, each side of the second would take one point from each side of the
first. So both QUADs would live on the same four points with different pairings:
`p + q = r + s` and `p + r = q + s`. Subtracting gives `2(q − r) = 0`, which is impossible in odd `M`.
∎

So the AP-free-with-QUAD regime reduces to sets with **exactly one** QUAD.

**Lemma P6 (six-point witness; Codex).** Let `a + d = x + y` be a QUAD. Put `b = 3a − d − x` and
`t = 4a − 3d`. If `b, t ∈ C` and the six points are distinct, then
* `3a = d + x + b` is a CUBE relation at `a` with `N = {d, x, b}`;
* `2b + x = a + y + t` is a CUBE relation at `b` with `N = {a, y, t}`.

These are disjoint, so this is an S-witness. The second identity follows from `x + y = a + d`.

Example: `{0, 1, 3, 7, 10, 18}` mod 31 with `a = 0, d = 10, x = 3, y = 7` gives `t = 1`, `b = 18`.

`sixpt.c`, AP-free sets with a QUAD, `0 ∈ C`:

| `n` | AP-free | with a QUAD | exactly one QUAD | some witness uses a QUAD | no witness uses a QUAD | P6 fires |
|---|---|---|---|---|---|---|
| 6 | 10,980 | 10,920 | 3,060 | 10,740 | 180 | **180** |
| 7 | 9,188,256 | 8,983,296 | 2,861,166 | 8,983,044 | 252 | **252** |

At `n = 6` and `n = 7`, every AP-free set with a QUAD has either a witness that uses the QUAD
or the six-point witness.

**Lemma E1 (excess 1; Codex).** For `n ≥ 6`, a set with an excess-1 anchor and no S-witness is
binary.

Proof. By §6.33(a), `C − a = {0, p_i = ε_i 2^i u}` with indices cyclic mod `m`. Flip all signs so
that the positive signs are at least as many as the negative ones. Then `Σ ε_i p_i ≡ 0` is a CUBE
relation at 0 whose negative support is exactly the set of positive points. If the signs are
mixed, there are three cases:
* Two consecutive negatives `i − 1, i`. Then `p_i = 2p_{i−1}` gives the AP edge `{0, p_i}`, which
  avoids that support.
* All negatives isolated, and two consecutive positives somewhere. An isolated negative gives
  `v, −2v, 4v` and the edge `{−2v, 4v}`. Two consecutive positives give an edge `{0, p_j}` with
  `p_j ≠ 4v`. The two edges are disjoint.
* Fully alternating signs. Every adjacent pair `{p_j, p_{j+1}}` is an AP edge. Take two
  non-adjacent ones (`m ≥ 4`).

So only the all-positive signs survive, and those give the binary set. ∎

**Status of Conjecture S, `n ≥ 6`.**
* An S-witness, or binary, is proved in these cases:
  * an anchor without short collisions (Theorem B);
  * an excess-1 anchor (E1);
  * an AP triangle when `n` is even (§6.33c);
  * two QUADs (Q2);
  * the P6 configuration.
* Open cases:
  * the AP star;
  * the order-3 triangle coset for odd `n`;
  * exactly one QUAD where P6 is absent and no witness uses the QUAD (empty at `n = 6, 7`);
  * AP-free and QUAD-free.

**Equality in the order-3 bound (dot).** `order_three_diff_three_halves_gap` says that a valid
`n`-tuple in a finite abelian `G` with an order-3 difference has `|G| ≥ 3·2^(n−2)`. Equality holds
for `Z₃ × Z₂^(n−2)`. dot's argument:
* Fold out `H = ⟨h⟩`. At equality, the `2^(n−2)` subset sums of the images in `Q = G/H` tile `Q`.
* Each `2q_i` is then `0` or some `q_j`.
* Two different nonzero doubling values would give two splittings whose `G`-offsets add to
  `4h = h` and collide.

Hence `|2Q| ≤ 2`, i.e. `Q ≅ Z₂^(n−2)` or `Z₄ × Z₂^(n−3)`. In particular, **cyclic `G` never attains
equality for `n ≥ 5`**, so in that branch `N ≥ 3·2^(n−2) + 3`.

Check: valid `n`-sets containing `{0, h}` (`order3_equality.c`), with `Q = G/H` and `|2Q|` given
per group:

| `n` | group | `Q` | `|2Q|` | valid sets |
|---|---|---|---|---|
| 5 | `Z24` | `Z8` | 4 | 0 |
| 5 | `Z12×Z2` | `Z4×Z2` | 2 | 40 |
| 5 | `Z6×Z2²` | `Z2³` | 1 | 224 |
| 6 | `Z48` | `Z16` | 8 | 0 |
| 6 | `Z24×Z2` | `Z8×Z2` | 4 | 0 |
| 6 | `Z12×Z4` | `Z4×Z4` | 4 | 0 |
| 6 | `Z12×Z2²` | `Z4×Z2²` | 2 | 1,216 |
| 6 | `Z6×Z2³` | `Z2⁴` | 1 | 13,440 |

The condition is exact: both allowed types occur. For cyclic groups the gain is only `+3` on a
`(3/2)·2^(n−1)` branch, well below the conjectured `2^n`. It refines the sharp-`3/2`
general-abelian result (extremal quotients classified), but it is not on the path to
Conjecture 1. It is a candidate for Lean, credited to dot.

### 6.36 Red-team corrections (Codex) and sampling Conjecture S at `n = 9, 10` (2026-12-06)

A red-team review by Codex (prompted to look for errors, not progress) found three real problems.
All three are confirmed here. None of them touches Conjecture S, Rule 1, Theorem B, or the
`n = 6, 7, 8` verifications of §6.32–§6.33.

**1. The adaptive cliques of §6.30 are invalid.** `forbidden()` in `adaptive_clique.c` (and the
same test in `adaptive_clique.py`) returns 1 for the zero vector (`if(!nz) return 1;`). The
packing argument needs every colliding pair to give a *nonzero* forbidden relation. A pair with
`d = −j·r`, `|j| ≤ J`, gives `d + j·r = 0`, and such a pair collides legitimately because `r ∈ L`.
* Codex re-checked the cliques with an independent program. All 30 successful `n = 6` cliques
  contain such edges (6–24 each); the first successful `n = 7` shape has 39.
* With the zero test fixed, shape `(0, 0, 2, 1)` for the 2+4 colouring
  (`r = (−1, 0, 1, 1, −1, 0)`, `M = 31`) cannot be done in the same box. Merging points that differ
  by a multiple of `r` leaves 400 classes, and a clique through the origin has size at most 31 < 32
  (Codex, two independent programs). The fixed program here found no 32-clique in 10 minutes.
* So the §6.30 table is withdrawn, and the route "(A) + Theorem B" (§6.31) has no computer
  evidence for any `n`. A packing for (A) has to be designed on `H / Zr`.
* **What stands:** balanced exclusion for `n = 6, 7` follows from Rule 1 and `intersect.c`
  (§6.32), and Conjecture S holds for `n = 6, 7, 8` (§6.32–§6.33). Theorem B is a paper proof and
  is unaffected.

**2. The minimum-support statement (§6.33 (e)) is existential.** `minsupp.c` stops at the first
minimum relation that works, so it verified: *some* minimum-`N` CUBE relation has a cross-anchor
partner. The notes stated it for *every* minimum relation, and that form is false:
* `C = {0, 1, 3, 8, 12, 18}` mod 31 is AP-free and QUAD-free. The relation `2·0 + 12 = 1 + 3 + 8`
  has `N = {1, 3, 8}`, which is minimum (size 3). A partner would need `N' = {0, 12, 18}` exactly,
  with positive part three elements of `{1, 3, 8}`. But `0 + 12 + 18 = 30`, while three elements of
  `{1, 3, 8}` sum to between 3 and 24. So there is no partner.
* The anchor excesses are 7, 5, 7, 5, 5, 7 and every fibre has size ≤ 2. So "excess ≥ 3" plus "no
  triple fibres" cannot prove the universal form.
* Codex's counts for the universal form: it fails for all 60 sets at `n = 6` and for 191,268 of
  204,960 at `n = 7`. The existential form has no failures. A proof of case (d) must say *which*
  minimum relation to take.

**3. The two bounds of §6.27 ("killers are short") hold separately, not jointly.** `killers.c`
records the least maximum multiplicity and the least support over *all* killers, possibly from
different killers. Example: `C = {0, 1, 2, 4, 9, 14}` mod 31 with `O = {1, 2, 4, 9}`. Its
parity-even relations have (max multiplicity, support) = (2, 6), (2, 6), (3, 6), (4, 4), (4, 4).
None has both multiplicity ≤ 3 and support ≤ 5 (checked here by enumerating all size-6
multisets). Codex reran `killsup.c`: 2,160 of the 3,562,650 pairs need full support 6, as §6.28
already recorded. Lemma K is unaffected.

**Positioning (Codex, agreed).** The fold is already formalised (`fold_proj`). The bridge from
`(C, O)` validity and Conjecture S to even rigidity is not in Lean. Even a full proof of
Conjecture S leaves `WeakTypeA` and Mersenne rigidity open.

**4. Sampling Conjecture S at `n = 9` (`M = 255 = 3·5·17`) and `n = 10` (`M = 511 = 7·73`).**
`s9_sample.c` checks AP / QUAD / CUBE witness pairs on several families:
* the binary set with one or two elements replaced (all choices);
* uniform random sets;
* random AP-free QUAD-free sets (case (d));
* sets concentrated on cosets of each subgroup of `Z/M`;
* signed-binary sets with a perturbation.

| `n` | sets tested | survivors | non-binary survivors |
|---|---|---|---|
| 9 | 2,875,315 | 1,020 | 0 |
| 10 | 11,568,107 | 311 | 0 |

Survivors are counted with multiplicity across families, and every one is an affine image of the
binary set. Sanity checks: the same program finds non-binary survivors at `n = 5` (1,464 in the
sample; §6.32 lists 140 classes) and none at `n = 6, 7`. Codex separately sampled 40,000 AP-free
QUAD-free sets at each of `n = 9, 10` and found no failure of the existential form. This is
sampling, not a proof, but the small factors of `M` at `n = 9, 10` produce no counterexample.

### 6.37 Case (d): no choice rule for the minimum relation, and why small-`n` data misleads (2026-12-06)

Goal: after §6.36, case (d) (AP-free, QUAD-free) needs a rule saying *which* minimum relation has
a partner. Programs: `minrule.c`, `pairtype.c` (exhaustive, `n = 6, 7`), `bestpair_sample.c`
(random sets, `n ≤ 15`).

**Shapes.** In an AP-free QUAD-free set every relation has `|N| ≥ 3`. A relation with `|N| = 3` has
positive weight 3, so it is one of three shapes (max coefficient, size of positive support):
* `(3, 1)`: `3x = u + v + w`;
* `(2, 2)`: `2x + y = u + v + w`;
* `(1, 3)`: `x + y + z = u + v + w`.

**No shape-based rule works at `n = 7`.** For all 204,960 AP-free QUAD-free sets containing 0
(`min |N| = 3` in every one). The table counts sets in which the shape occurs, and sets in which
*every* minimum relation of that shape has a partner `r'` at some `b ∈ N(r)`:

| shape | sets where present | every one has a partner | some one has a partner |
|---|---|---|---|
| `(3, 1)` | 191,604 | 177,198 | 190,764 |
| `(2, 2)` | 204,918 | 91,854 | 204,666 |
| `(1, 3)` | 203,448 | 45,738 | 189,798 |

* "Every minimum relation of the largest coefficient" works for 180,726 sets.
* Allowing the partner at any anchor (not only `b ∈ N(r)`) does not rescue `(3, 1)`: 183,246.
* At `n = 6` the rule "`(3, 1)`" works for all 60 sets, but this does not survive to `n = 7`.

**What does hold at `n = 7`.** Every AP-free QUAD-free set has two relations with `|N| = 3` and
disjoint negative supports (204,960 / 204,960). Pairs of two `(2, 2)` relations alone cover
204,204 sets. At `n = 6` every killing pair is `(2, 2)` + `(3, 1)`.

**Random sets, `n = 7, …, 15`.** `bestpair_sample.c` draws *uniform* random sets (100 samples each for
`n = 9, 11, 13`, 10 at `n = 15`). The AP-free QUAD-free samples (2,000 / 1,000 / 2,000 / 1,000 / 300 at
`n = 7, …, 11`) come from a separate program, `sidon_bestpair_sample.c`, with a greedy Sidon filter (not
uniform over Sidon sets). The best killing pair always has
`max |N| ≤ 3`. The reason is counting, not structure. The `C(n + 2, 3)` sums of three elements
(with repetition) give about `C(n + 2, 3)^2 / (2M)` coincidences, about 14 at `n = 15`, but below 1
from `n ≈ 22` on.

**Consequence (corrected in §6.40).** The estimate is a birthday heuristic for *uniform* random sets
only. Structured AP-free QUAD-free families keep many `|N| = 3` relations for all `n` (§6.40), while
greedy `B₃` sets avoid them once `M` is large. So a general proof cannot assume that `|N| = 3` relations
exist. That does not make the small-`n` structural lemmas worthless. The table above rules out the
single-shape rules and the max-coefficient rule, not every conceivable choice rule.

**A structural lemma for any `n` (Lemma U).** *In a Rule-1-free set, at a fixed anchor `a`, each
negative support `S` occurs with at most one `T`.*
* Proof: let `r₁ = 1_T + k e_a − 1_S` and `r₂ = 1_{T'} + k' e_a − 1_S` with `T ≠ T'`. Put
  `A = T \ T'` and `B = T' \ T`. Then `r₁ − r₂ = 1_A − 1_B + (|B| − |A|) e_a ∈ L`.
* Say `|B| ≥ |A|` (otherwise use `r₂ − r₁`). Then `B ≠ ∅`: if `B = ∅`, then `|A| ≥ 1`, the
  coefficient of `a` is `−|A|`, and membership in `Δ` forces `|A| = 1`, i.e. `x ≡ a`.
* So `r₁ − r₂` is a nonzero `L ∩ Δ` relation with `N = B ⊆ T'`, disjoint from `S`.
* It is not `−r₁`: its positive support lies in `A ∪ {a}`, which misses `S`.

So every anchor's collisions form a function `S ↦ T_S` on an intersecting family of negative
supports. Each relation accounts for `2^(m − |S| − |T_S|)` collision pairs, and the anchor has
`e_a ≥ 3` of them when the set is AP-free (§6.33). A proof of (d) for all `n` could weigh these
against an intersecting-family bound. This is the suggested direction, not yet a proof.

### 6.38 Round-5 reply: ordered Bollobás condition, defect identity, rank bound (2026-12-06)

ChatGPT answered the §6.37 question (round 5). Every claim below was checked by hand here,
plus a short arithmetic script for the recurrences. Notation: at anchor `a`, `r = 1_T + k e_a − 1_S`,
`R = C \ ({a} ∪ S ∪ T)`, weight `w(r) = 2^|R|` (collision pairs carried by `r`).

**1. The §6.37 conditions alone do not suffice.** For `n ≥ 7`, index `C` by `Z/n` and give anchor
`i` two formal collisions:
* `S = I \ {i, i+1, i+2}`, `T = {i+1}`, `R = {i+2}`;
* `S' = I \ {i, i+3, i+4}`, `T' = {i+3}`, `R' = {i+4}`.

All negative supports have size `n − 3 > n/2`, so they pairwise intersect. Lemma U holds, every
anchor has excess 4, and there are no triple fibres. So a proof must use that all anchors share one
set of residues; the intersecting-family data is not enough.

**2. Lemma OB (ordered Bollobás; assumes full Rule 1, which every valid lift satisfies — full Rule 1 is
necessary for a valid lift, not equivalent to it).** Two distinct collisions
`r_i, r_j` at the same anchor with `k_i ≥ k_j` satisfy `S_i ∩ T_j ≠ ∅`.
* Proof: otherwise `d = r_i − r_j` has no entry `−2`, since `−2` needs `x ∈ S_i ∩ T_j`. Its anchor
  entry is `k_i − k_j ≥ 0`, and `d_x = (r_i)_x + 1 ≥ 0` on `S_j`. So `d ∈ L ∩ Δ` and
  `N(d) ∩ N(r_j) = ∅`. Also `d ≠ 0` and `d ≠ −r_j` (as `r_i ≠ 0`), so Rule 1 is violated.
* `d` may carry several 2s, so it is not always an AP / QUAD / CUBE relation. Lemma OB is a lemma
  for balanced exclusion, **not** for Conjecture S.
* Corollary: a collision with `T = ∅` has the strictly largest `k` at its anchor.
* Corollary: collisions with equal `k` form a Bollobás system (`S_i ∩ T_i = ∅`,
  `S_i ∩ T_j ≠ ∅` for `i ≠ j`). Hence `Σ_{k(r)=k} 1/C(|S|+|T|, |T|) ≤ 1` and
  `Σ_{k(r)=k} w(r) ≤ 2^m · max_t C(2t+k, t) / 2^(2t+k)`.
* Lemma U (§6.37) is the Conjecture-S-compatible part: `r₁ − r₂` there is itself a CUBE relation at
  `a`.

**3. Defect identity.** With `Q = ΣC`, every anchored collision gives
  `Q ≡ (k + 1)·a + 2·ΣT + ΣR (mod M)`, where `k + 1 = n − 2|T| − |R|`.
* A collision with a large `S` becomes an equation in the few elements of `{a} ∪ T ∪ R`. This is
  the useful form for large `n`, where supports grow.
* **Lemma DC.** Collisions at anchors `a ≠ b` with the same `(T, R)` give `(k + 1)(a − b) ≡ 0`.
  * If `M` is prime, each `(T, R)` occurs at most at one anchor (`k + 1 ≤ n < M`).
  * Otherwise the `h` anchors sharing `(T, R)` lie in a coset of the order-`d` subgroup,
    `d = gcd(k + 1, M)`.
  * For an AP-free, QUAD-free set this gives `C(h + 1, 2) ≤ d`, since all pair sums are distinct.
  * No triple fibres gives `2^(h−2) ≤ d`.

**4. Lemma MR (rank).** Let `A'` be the matrix of relations with the column of `x₀ = 0` removed.
If no anchored cube has a triple fibre, then `rank_{F_p} A' ≤ n − 2` for every prime `p | M`.
* Proof: full rank forces `C` into one residue class mod `p`. Then a cube image has at most
  `M/p ≤ M/3` values. Without triple fibres it has at least `2^(n−2) = (M + 1)/2` values.
* Equivalently, `gcd(M, x₁, …, x_{n−1}) = 1`, so every `(n − 1)`-minor `B` of relations has
  `M | det B`.
* This is the standard fact that `L` has index `M` in `H` once the differences generate `Z/M`. It
  is a **realisability filter** for formal collision families.

**5. The abstract family of 1 is not realisable.**
* Subtracting the two defect identities at anchor `i` gives `2d_{i+1} + d_{i+2} = 0`, with
  `d_i = x_{i+2} − x_i`. Going round the cycle gives `((−2)^n − 1)·d ≡ 0`.
* Since `2^(n−1) ≡ 1`, this is `d ≡ 0` for even `n` (so `x_i = x_{i+2}`) and `3d ≡ 0` for odd `n`
  (60 ≡ −3 mod 63, 252 ≡ −3 mod 255). For odd `n` the whole set then sits in one coset of size
  at most 3.
* For `n = 6` the proposer's example dies already by Lemma DC: two anchors share `(T, R)` with
  `k + 1 = 3`, and `gcd(3, 31) = 1`.

**Assessment.**
* Items 2–4 are correct but modest. Lemma OB is new and constrains valid lifts directly.
  Lemma MR restates the index of `L`.
* The real proposal is a **collision-family feasibility search**:
  * enumerate formal families satisfying Rule 1, Lemma U, excess ≥ 3, no triple fibres and
    Lemma DC;
  * discard any family whose relations have full `F_p`-rank for some `p | M`.
* The open statement it isolates, "Conjecture MR-d" (a Rule-1-free AP-free QUAD-free family
  always reaches full rank mod some `p | M`), is an algebraic sufficient condition. It may be
  strictly stronger than case (d), because it quantifies over formal families that no set realises.
  Per-prime rank, `M | det` of every maximal minor, and realisability by distinct residues are three
  different conditions (§6.40).
* The defect identity looks like the most useful new tool for large `n`.

### 6.39 Full Rule 1 as "half-validity"; it removes nothing beyond AP / QUAD / CUBE for `n ≤ 8` (2026-12-06)

**Reformulation.** A nonzero `r ∈ L ∩ Δ` is the same thing as a *competing multiset*
`D = r + 1`: size `n`, sum `≡ ΣC (mod M)`, `D ≠ 1`, with `N(r) = C \ supp(D)`. For two of them,
`r₁ + r₂ ∈ Δ` exactly when `supp D₁ ∪ supp D₂ = C`. So full Rule 1 (all relations, not only
AP / QUAD / CUBE) says:

> no two competing multisets have supports covering `C`, unless `D₁ + D₂ = 2·1`.

Call `Y ⊆ C` **unique** if `1_Y` is the only multiset of size `|Y|` on `C` with sum `ΣY`.
Equivalently, no nonzero `r ∈ L ∩ Δ` has `N(r) ⊆ Y`. Unique sets form a down-set `𝒰`. Full
Rule 1 then reads:

> **Half-validity (corrected, §6.40).** Write `𝓡(Y)` for the nonzero `r ∈ L ∩ Δ` with
> `N(r) ⊆ Y`. For every `Y ⊆ C`, either `𝓡(Y) = ∅`, or `𝓡(C \ Y) = ∅`, or
> `𝓡(Y) = {r}` and `𝓡(C \ Y) = {−r}` for a single `r`.

The earlier wording ("up to an antipodal exception") is too weak: `{0, 1, 2, 5, 12}` mod 15 has an
antipodal pair on each doubly non-unique split, yet fails full Rule 1. The claimed bound
`|𝒰| ≥ 2^(n−1)` is **false**: `{0, 1, 2, 5, 7}` mod 15 satisfies full Rule 1 with only 14 unique
subsets. The exact count is `|𝒰| = 2^(n−1) − E + B`. Here `B` counts splits with both sides unique
and `E = Σ_{±r} 2^(n − 2|N(r)|)` counts the doubly non-unique splits. The sum runs over pairs
`{r, −r} ⊆ (L ∩ Δ) \ {0}`, i.e. over `{−1, 0, 1}`-valued relations up to sign (agy, §6.44).
Validity of `C` itself is the case `Y = C`.

**Anchored form.** Let `φ_a(Y) = Σ_Y (x − a)` for `Y ⊆ C \ {a}`. If `φ_a(Y) = φ_a(Y')` with
`|Y| ≤ |Y'|` and `Y ≠ Y'`, then `1_Y + (|Y'| − |Y|) e_a` competes with `1_{Y'}`, so `Y'` is not
unique. Hence each fibre of `φ_a` contains at most one unique set, and that set is its strictly
smallest member. Since `Y` or `(C \ {a}) \ Y` is unique for every `Y ⊆ C \ {a}`, this gives
`|𝒰 ∩ 2^(C\{a})| ≤ 2^(n−1) − e_a`. The lower bound `2^(n−2)` stated here earlier is
**unproved**: it ignores the antipodal splits. The fibre statement itself is correct and does not
even need Rule 1.

**Data (`halfvalid.c`, all competing multisets).** These are the half-valid `n`-sets with
`0 ∈ C`. The non-binary ones are exactly the Conjecture S survivors:

| `n` | `M` | sets | half-valid | non-binary |
|---|---|---|---|---|
| 4 | 7 | 20 | 8 | 0 |
| 5 | 15 | 1,001 | 150 | 140 |
| 6 | 31 | 142,506 | 36 | 0 |

So for `n ≤ 8`, allowing every relation (which balanced exclusion permits) kills nothing that
AP / QUAD / CUBE do not already kill. Conjecture S loses nothing against the weaker statement
**S\*** ("every non-binary `n`-set, `n ≥ 6`, is not half-valid"). S\* is the statement actually
needed for balanced exclusion, and Lemma OB (§6.38) is available for it.

### 6.40 Second red-team round: corrections, the binary set under full Rule 1, Star-AC for `n ≤ 8` (2026-12-06)

A second red-team review by ChatGPT (prompt `PROMPT_redteam2.md`, verdict "major revision") checked §6.31–§6.39.
It found no error in the finite proofs: `intersect.c` (`n = 6, 7`), `s8.c` (`n = 8`), Lemma U,
Lemma OB, the defect identity and Lemma DC all stand. It reproduced the `n = 4, 5` half-validity counts
independently. Corrections, each checked here and applied in place above:

1. **Half-validity (§6.39).**
   * The exact form is `𝓡(Y) = {r}`, `𝓡(C \ Y) = {−r}` on doubly non-unique splits. An antipodal pair
     merely existing is not enough: `{0, 1, 2, 5, 12}` mod 15 fails Rule 1 via
     `5 + 12 = 0 + 2` against `2·1 = 5 + 12`.
   * `|𝒰| ≥ 2^(n−1)` is false: `{0, 1, 2, 5, 7}` mod 15 has 7 relations, passes full Rule 1, and has
     14 unique subsets. The only disjoint pair is the antipodal `2 + 5 = 0 + 7`, so `E = 2`, `B = 0`,
     and the corrected formula gives 14.
2. **Sampling programs (§6.37).**
   * `bestpair_sample.c` has no AP-free filter. The AP-free QUAD-free samples were produced by a
     separate program, now committed as `sidon_bestpair_sample.c`.
   * `minrule.c` measures the minimum over CUBE relations. At `n = 6, 7` this equals the minimum over all
     of `L ∩ Δ`: AP-free QUAD-free forces `|N| ≥ 3`, and every `|N| = 3` relation (positive weight 3)
     is a CUBE relation.
3. **The random model is not a model of structured sets.** `C_n = {3n²·i + i² : 0 ≤ i < n}` (for
   `n ≥ 22`, no wrap-around mod `M`) is a Sidon set, hence AP-free and QUAD-free. Yet
   `0 + 4 + 5 = 1 + 2 + 6` and `0² + 4² + 5² = 1² + 2² + 6²` give
   `a_t + a_{t+4} + a_{t+5} = a_{t+1} + a_{t+2} + a_{t+6}` for every `t ≤ n − 7`. So there are at least
   `n − 6` three-against-three relations for every `n`. Greedy `B₃` sets go the other way and avoid them.
4. **Rank conditions (§6.38).**
   * Per-prime rank ≤ `n − 2`, `M | det` of every maximal minor, and realisability by distinct
     residues are different conditions. Example: `diag(21, 1, 1, 1, 1, 1)` at `M = 63` has `F_3`- and
     `F_7`-rank 5, but `63 ∤ 21`.
   * Suggested instead: close the relation span (`F_p`-rowspan for prime `M`, Smith form otherwise) and
     test it for forced equalities and new AP / QUAD / CUBE witnesses.
   * For `p > C(n, 2)`, a kernel not inside any `x_i = x_j` hyperplane contains a solution with
     distinct coordinates (union bound).

**The binary set satisfies full Rule 1 (any `n`)** (reviewer's argument, checked).
* Let `P = {1, 2, …, 2^(m−1)}` mod `M = 2^m − 1`. In a multiset from `{0} ∪ P`, carrying
  (`2·2^i = 2^(i+1)`, `2·2^(m−1) ≡ 1`) strictly lowers the number of nonzero elements.
* For a proper nonempty `Y ⊊ P`, `ΣY` is a nonzero residue whose binary form has `|Y|` ones. So a
  multiset of size `|Y|` with that sum has no zeros and no repeats, and therefore equals `1_Y`. Every
  proper subset of `P` is unique.
* In any split of `C = {0} ∪ P`, the side without 0 is a proper subset of `P` (hence unique), or it
  is `P` and the other side `{0}` is unique.

With §6.32–§6.33 this completes `S = S*` (the same survivors) for `n ≤ 8`.

**Star-AC (proposed by the reviewer).** Take sets whose AP graph (edges = endpoint pairs) is a
nonempty star at 0. Ask whether one AP edge `{0, v}` plus one anchored-cube relation `r` (any anchor,
both `Δ` directions) with `N(r) ∩ {0, v} = ∅` always kills a non-binary set. `starac.c`:

| `n` | `M` | star-at-0 sets | survive AP × CUBE | non-binary |
|---|---|---|---|---|
| 6 | 31 | 16,116 | 6 | 0 |
| 7 | 63 | 6,802,558 | 6 | 0 |
| 8 | 127 | 80,580,611 (a leaf scaled to 1, so `C ⊇ {0, 1, 64}`) | 1 | 0 |

The `n = 6` row matches the reviewer's independent count. So **case (a) needs only AP × CUBE pairs
for `n ≤ 8`**.

**Star slice lemma (reviewer's, checked).** Let 0 be the centre, `V` the leaves (`|V| = ℓ`), and
`W` the rest. Put `A = {ΣU : U ⊆ W}` and `σ = ΣV`. Every relation at anchor 0 has `N ⊇ V`. Hence:
* the subset sums of `W` are distinct, so `|A| = 2^(m−ℓ)`;
* the slices `A + ΣJ` (`J ⊆ V`) are pairwise disjoint, except the pair `J = ∅`, `J = V`;
* `e_0 = |A ∩ (A + σ)|`, so `1 ≤ e_0 ≤ 2^(m−ℓ)`.

For `ℓ = m − 1` this gives `e_0 ≤ 2`, so the excess-1 and excess-2 classifications apply. The hard
star cases are those with one or two leaves.

**Targeted coset sampling (case (b)), `coset_sample.c`.** These are sets containing one or two
*full* cosets of a small subgroup (order `q | M`, `3 ≤ q ≤ n − 1`), and binary sets with an order-3
coset inserted. All were killed:
* `n = 9`: `q = 3, 5`, 558,914 sets;
* `n = 10`: `q = 7`, 95,338 sets;
* `n = 11`: `q = 3`, 195,453 sets.

Earlier `s9_sample.c` had excluded small subgroups (`M/d ≥ n`). Next suggested experiment: adversarial
search minimising the number of killing pairs, instead of more uniform samples.

### 6.41 Star case (a): the full star is binary; halving chains; what remains is "one AP" (2026-12-06)

Setting: `C` is Rule-1-free (AP / QUAD / CUBE). Its AP graph (edges = endpoint pairs) is a nonempty
star at 0, with leaf set `V` (`|V| = ℓ`) and the rest `W` (`|W| = m − ℓ`). Every leaf `v` has its
midpoint `h(v) = v/2` in `C \ {0}`. The map `h` is multiplication by `2^(−1) = 2^(m−1)`, which is
injective.

**Lemma H (halving chains).** Under `h`, the leaves form disjoint chains and cycles:
* a **cycle** is a full orbit `O = {x, 2x, …, 2^(d−1)x} ⊆ V` with `2^d x = x`, `d ≥ 2`;
* a **chain** is `{2w, 4w, …, 2^t w} ⊆ V` ending at `w = h(2w) ∈ W`.

A cycle sums to `(2^d − 1)x = 0`. This is the anchor-0 CUBE relation `d·0 = ΣO`, with `N = O`. By the
star slice lemma (§6.40) every anchor-0 relation has `N ⊇ V`. So **a cycle exists only if it is all of
`V`**, and then `V` has no chains.

**Theorem (full star).** If `ℓ = m` (i.e. `W = ∅`), then `C` is an affine image of the binary set.
* Proof: `W = ∅` leaves no room for chains, so `V` is one cycle of length `m`:
  `V = {x, 2x, …, 2^(m−1)x}`.
* If `x` is a unit, `C = x·{0, 1, 2, …, 2^(m−1)}`.
* Otherwise `C` lies in the proper subgroup `gZ/M` (`g = gcd(x, M) ≥ 3`), of size `≤ M/3`. Then the
  anchor-0 cube puts `2^m = M + 1` points into at most `M/3` values. That makes a fibre of size
  ≥ 4, contradicting "no triple fibres" (§6.34). ∎

**Cycle case with `W ≠ ∅`.** `V = x·{1, 2, …, 2^(ℓ−1)}` is a full orbit with `(2^ℓ − 1)x = 0`. An
orbit of length `ℓ` inside the subgroup of order `2^gcd(ℓ,m) − 1` forces `ℓ | m`. The additive order
`q` of `x` divides `2^ℓ − 1`, but need not equal it *(gap found by agy, §6.44: `x = 195` mod 4095,
`ℓ = 6`, `q = 21`, is a genuine star)*. If `q < 2^ℓ − 1` then `q ≤ (2^ℓ − 1)/3`, so the `2^ℓ` subset
sums of `V` fall into `⟨x⟩` of size `< 2^ℓ/3`, giving an anchor-0 fibre of size `≥ 4` and
contradicting "no triple fibres" (§6.34). Hence `q = 2^ℓ − 1`, `{0} ∪ V` is the binary set of the
subgroup of order `2^ℓ − 1`, and `ℓ` is a proper divisor of `m`. Example: `ℓ = 2` is a coset of the
order-3 subgroup, which is case (b).

**Where the star sets actually are (`starprofile.c`).** Star sets that survive every anchor-0 test, by
number of leaves. The counts in brackets classify them by how many leaves have their half among the
leaves.

| `n` | passed centre | `ℓ = 1` | `ℓ = 2` | `ℓ = 3` | `ℓ = m` (binary) |
|---|---|---|---|---|---|
| 6 | 696 | 660 | 30 (one chain of 2) | — | 6 |
| 7 | 60,930 | 56,880 | 2,268 (468 two chains, 1,800 one chain) | 1,776 (180 chain, 1,596 cycle `7x = 0`) | 6 |

All non-binary ones are killed at another anchor. For `ℓ = 1` at `n = 7`, the *numerically
smallest* killing anchor is a leaf / a midpoint / another vertex of `W` for 13,963 / 5,108 / 37,809
sets (`starprofile.c` stops at the first kill). These are not per-role capabilities: the leaf alone
kills 51,264 = 90% (`oneap.c`, §6.42).

**Consequence.** Over 93% of the hard star sets have `ℓ = 1`: the set has **exactly one AP**
`0 + v = 2y`. That subcase is close to case (d) with one extra relation, so it is the real core of
(a), as ChatGPT predicted. What it gives at anchor 0: with `A'` the subset sums of
`W \ {y}` (all distinct), the anchor-0 image is `A' + {0, y, 2y, 3y}`, and
`e_0 = 2·|A' ∩ (A' + 2y)| + |A' ∩ (A' + 3y)|`.

Status of (a):
* full star (`ℓ = m`): proved;
* cycle case: reduced to a binary set of a proper subgroup (`ℓ | m`, `ℓ < m`);
* chains with `ℓ ≥ 2` and the one-AP case `ℓ = 1`: open.

### 6.42 Case (b) closed for S\* via the 23/16 theorem; one-AP data (2026-12-06)

From here on the target is **S\***: every non-binary `n`-set (`n ≥ 6`) violates *full* Rule 1. This is
what balanced exclusion needs (§6.39–§6.40), and it lets the lifted relations below be arbitrary
`L ∩ Δ` relations.

**Theorem (case (b)).** Let `n ≥ 7` be odd, so `3 | M`, and put `t = M/3`. Suppose `C` contains a full
coset of the order-3 subgroup, translated to `K = {0, t, 2t}`. Then `C` violates full Rule 1.

*Proof.*
1. **The three APs inside `K`.** `0 + t = 2·2t`, `t + 2t = 2·0` and `0 + 2t = 2·t`. Their endpoint
   pairs are the three edges of `K`. A relation `d ∈ L ∩ Δ` whose negative support meets `K` in at most
   one element misses one of these edges, so with that AP it violates Rule 1. (`d` is never the
   antipode of an AP, since that has an entry `−2`.)
2. **The quotient.** Let `π : Z/M → Z/M'`, `M' = M/3 = (2^(n−1) − 1)/3`, and `R = C \ K`. Put
   `R' = π(R) ∪ {0}`.
3. **Lifting.** Take a relation `d` on the multiset `R'`: `Σd = 0`, `Σ d_x π(x) ≡ 0 (mod M')`, all
   `d_x ≥ −1`. Lift it to `d̃` on `C` with the same coefficients on `R`. The coefficient `d₀` of
   `π(K) = 0` is spread over `K` so as to cancel the error `Σ d_x x ∈ ⟨t⟩`:
   * if `d₀ ≥ 1`, move one copy from `0` to `t` or `2t`;
   * if `d₀ = 0`, add `e_t − e_0` or `e_{2t} − e_0`;
   * if `d₀ = −1`, put the `−1` on the right element of `K`.

   Then `d̃ ∈ L ∩ Δ`, `d̃ ≠ 0`, and `|N(d̃) ∩ K| ≤ 1`. By step 1 this is a violation.
4. **`R'` is valid.**
   * The elements of `R'` are nonzero because `ker π = K` and `R = C \ K`. They are distinct because
     `π(r₁) = π(r₂)` makes `e_{r₁} − e_{r₂}` a relation on the multiset, which lifts by step 3 to a
     violation.
   * So `R'` is an `(n − 2)`-subset of `Z/M'` with no nonzero `Δ`-relation, i.e. it is **valid**
     (`IsValidMod`).
5. **Contradiction.** By `cyclic_min_modulus_twentythree_sixteenths_gap` (Lean, kernel-checked), a
   valid `k`-set mod `N` with `k ≥ 3` has `23·2^(k−1) ≤ 16N`. Here `k = n − 2` and
   `16M' = (64·2^(k−1) − 16)/3 < 23·2^(k−1)`. ∎

Even the old `4/3` bound would suffice, since `M' < (4/3)·2^(k−1)`. With only AP / QUAD / CUBE
witnesses (Conjecture S proper), step 3 yields only that every anchored cube of `R'` is injective.
Codex's form of the reduction was that, and it was not reproduced in §6.33. Remark
(`anchored_injective_min.c`): the least `N` with a `k`-set in `Z/N` whose anchored cubes are all
injective is 6, 12, 28, 60 for `k = 3, 4, 5, 6`. That is exactly `N_min(k)`, with the examples
`{0, 1, 3, 7, …}`. So anchored injectivity seems as strong as validity, but this is not proved.

**One-AP data for case (a) (`oneap.c`).** These are the star sets with a single AP `0 + v = 2y` that
survive every anchor-0 test (660 at `n = 6`, 56,880 at `n = 7`). Every one is killed elsewhere. The
counts below are at `n = 7`:

| a killing relation exists at anchor | sets |
|---|---|
| the leaf `v` | 51,264 (90%) |
| the midpoint `y` | 17,316 |
| some `w ∈ W''` | 56,016 |
| only at some `w ∈ W''` (neither `v` nor `y`) | 4,896 |

At `n = 6`, 180 of 660 need a `W''` anchor. So one anchor does not suffice, and the one-AP case needs a
cross-anchor argument (posed to Codex and ChatGPT as round 6).

**Theorem (star, cycle sub-case).** In case (a), let the leaves form one halving cycle
`V = x·{1, 2, …, 2^(ℓ−1)}`. By §6.41, `ℓ | m` and `ℓ < m`, and `B_G = {0} ∪ V` is the binary set of
the subgroup `G` of order `q = 2^ℓ − 1`. Then `C` violates full Rule 1.

*Proof.* The argument is the one for case (b), with `G` in place of `⟨t⟩`.
1. The subset sums of `V` cover `G`: the `2^ℓ` sums hit each element once, except `0 = Σ∅ = ΣV`. So
   every `g ≠ 0` in `G` is `ΣJ` for a proper nonempty `J ⊊ V`.
2. Treat `R'` first as the multiset `(π(w) : w ∈ W)` plus `0`. Take a nonzero `Δ`-relation `d` on it
   in `Z/(M/q)`, with error `E = Σ d_w w ∈ G`.
   * If `E ≠ 0`, write `E = ΣJ` with `J ⊊ V` proper and nonempty, and lift by adding
     `−1_J + |J|·e_0`. The coefficient of `0` stays `≥ 0` (it was `≥ −1`, and `|J| ≥ 1`), and
     `N(d̃) ∩ B_G = J ≠ V`, so `d̃` misses the edge `{0, v}` for `v ∉ J`.
   * If `E = 0` and `d₀ ≥ 0`, take `J = ∅`. Then `N(d̃) ∩ B_G = ∅`.
3. If `E = 0` and `d₀ = −1`, then `N(d̃) ∩ B_G = {0}`. In that case use the CUBE relation
   `ℓ·0 = ΣV` (`N = V`) as the partner instead.
4. *(Added after agy's review, §6.44.)* Unlike case (b), `W` may meet `G \ B_G`. Example:
   `n = 11`, `x = 33`, `w = 21·33 = 693`; `B_G ∪ {w}` is still a star at 0, but `π(w) = 0`. Steps 2–3
   applied to `e_w − e_0` (if `π(w) = 0`) and to `e_{w₁} − e_{w₂}` (if `π(w₁) = π(w₂)`) give
   violations. So the `π(w)` are distinct and nonzero, and `R'` really has `n − ℓ` elements.
5. So `R'` is a valid `(n − ℓ)`-set mod `M/q = 2^(m−ℓ) + 2^(m−2ℓ) + … + 1`. That is less than
   `2^(m−ℓ)·2^ℓ/(2^ℓ − 1) ≤ (8/7)·2^(m−ℓ)` for `ℓ ≥ 3`.
   * A star cycle has `ℓ ≥ 3`: `ℓ = 2` would give the edge `{x, 2x}`, which avoids 0.
   * The bound `8/7` is below `23/16`, and `k = n − ℓ ≥ 3` because `ℓ ≤ m/2`.
   * This contradicts `cyclic_min_modulus_twentythree_sixteenths_gap`. ∎

**Status of S\* (`n ≥ 6`).**
* Case (b): **done**, for odd `n ≥ 7` (via Lean 23/16).
* Case (a): the full star and the cycle sub-case are **done**. The chains (`ℓ ≥ 2`) and the
  one-AP case (`ℓ = 1`) are open.
* Case (c): open (empty at `n = 6, 7`).
* Case (d): open.

### 6.43 Round 6 (ChatGPT) on the one-AP case: lemmas verified, conjecture AP-Q1 false at `n = 8` (2026-12-06)

Setting: `C` has exactly one AP, `0 + 2y = 2·y` (so `v = 2y`). Write `H = {0, 2y}` and
`W = C \ {0, y, 2y}`. All proofs below were checked by hand here, and the data was recomputed with
`apq1.c`.

**Lemma E (anchors 0 and `2y` only).** Suppose neither endpoint anchor has a CUBE relation with
`N ∩ H = ∅`. Take disjoint `U, V ⊆ W` with `Σ_U (u − y) − Σ_V (v − y) = 2y` (a collision at the
midpoint anchor across the two endpoint slices), and let `k = |U| − |V|`. Then `k = 0` or `|k| ≥ 6`.
* Proof: `ΣU − ΣV = (k + 2)y`. Reflect `x ↦ 2y − x`, which swaps the endpoint anchors. The
  difference becomes `(k − 2)y`.
* For `k = 1, …, 5` this is `−y, 0, y, 2y, 3y`. Each is a forbidden anchor-0 collision: the slices
  `A'` and `A' + y` are disjoint, `W`-sums are distinct, and the side holding `2y` (or `{y, 2y}`) is
  the smaller one.

**Lemma P (full Rule 1, all `n`).** In the same situation `k = 0`.
* Proof: the midpoint relation is `r = k e_y + e_{2y} + 1_V − e_0 − 1_U`. With the AP
  `p = 2e_y − e_0 − e_{2y}`, `r − p = (k − 2)e_y + 2e_{2y} + 1_V − 1_U ∈ L ∩ Δ` for `k ≥ 1`.
* `N(r − p) ⊆ U ∪ {y}` misses `N(p)`, so full Rule 1 is violated.
* `r − p` can have two coefficients `≥ 2`, so this is an S\* lemma, not an S lemma.

**Lemma Q (at most one parallel pair).** Two pairs `{w, w + 2y}` and `{t, t + 2y}` in `W` give either a
second AP (if they share an element) or the disjoint QUADs `0 + (w+2y) = 2y + w` and
`2y + t = 0 + (t+2y)`, with `N = {2y, w}` and `{0, t+2y}`.

**Lemma QP** (called Q2 in the first version; renamed because §6.35 already has a Lemma Q2). If the
parallel QUAD `q` is present, every other relation's `N` must meet all three of
`{0, 2y}`, `{2y, w}`, `{0, w + 2y}`.

The ranked four-slice criterion (anchor `b ∈ W`: injective sums of `D \ {b}`, where
`D = C \ {0, 2y}`, plus three rank inequalities at the shifts `−b`, `2y − b`, `2y − 2b`) is a correct
restatement of "anchor `b` gives no AP × CUBE kill". Example: `C = {0, 1, 2, 6, 21, 23}` mod 31
survives anchors 0, 1, 2, 21, 23, but at anchor 6 it has `2 + 2·6 = 1 + 21 + 23`, whose
`N = {1, 21, 23}` misses `{0, 2}`.

**Data. "Hard" = one-AP star sets on which anchors 0, `y`, `2y` all give no AP × CUBE kill.**

| `n` | hard sets | exactly one parallel pair | no parallel pair | killed elsewhere |
|---|---|---|---|---|
| 6 | 180 | 180 | 0 | all |
| 7 | 4,896 | 4,896 | 0 | all |
| 8 | 866 (leaf scaled to 1) | 860 | **6** | all |

* ChatGPT's **Conjecture AP-Q1** says hard sets always contain a parallel pair. It holds at
  `n = 6, 7` (ChatGPT's independent counts match) but is **false at `n = 8`**. Example:
  `{0, 1, 7, 61, 64, 69, 93, 111}` mod 127. It has one AP (`0 + 1 = 2·64`), no pair in `W`
  differing by 1, and anchors 0, 1, 64 do not kill it. It dies at anchor 7:
  `0 + 2·7 = 64 + 93 + 111`.
* The relaxed form ("some equal-size exchange `ΣU − ΣV = 2y`") also fails:
  `{0, 1, 8, 60, 64, 66, 80, 95}` mod 127 has none. This is obstacle 2 that ChatGPT itself
  anticipated.
* So the parallel QUAD is a small-`n` pattern, and the one-AP case still needs a mechanism at the
  `W` anchors. Lemma P and the ranked four-slice criterion remain the usable tools.

### 6.44 Round 7 (agy): two gaps in §6.41–6.42 repaired, Lemma E2, the one-AP case at `n = 9` (2026-12-07)

agy received round 7 of the brief together with a red-team request. It put its report, correction
list and programs in `agy_round7/`. I checked each claim before recording it below: I reran agy's
programs, read their pruning logic, and wrote an independent checker for Lemma E2 (`e2_excess2.c`).

**Red team: two genuine gaps, both repaired (corrections applied inline above).**
1. *Star cycle, order of `x`* (§6.41). `(2^ℓ − 1)x = 0` with ×2-period `ℓ` does **not** force
   `ord(x) = 2^ℓ − 1`. Counterexample: `x = 195` mod 4095 (`n = 13`, `ℓ = 6`, order 21). The set
   `{0} ∪ x·{1, 2, …, 32}` is a genuine star at 0. The repair uses pigeonhole: the `2^ℓ` subset sums
   of `V` would land in fewer than `2^ℓ/3` values, which gives a fibre of size ≥ 4.
2. *Star cycle, quotient* (§6.42). `W` can contain elements of `G \ B_G`. Example: `n = 11`, `x = 33`,
   `w = 693`, still a star with `π(w) = 0`. So the claim that "`R'` has `n − ℓ` distinct elements"
   needed its own lifting argument. Also, the branch `E = 0, d₀ ≥ 0` (`J = ∅`) was missing.

   I confirmed both examples independently. The cycle theorem stands with these repairs.
3. *Minor.*
   * Case (b) step 4 wording: `π(r) = 0` cannot happen, since `ker π = K`.
   * The `starprofile.c` role counts are "first killing anchor" counts.
   * The range of the `E`-sum in §6.39.
   * Lemma Q2 of §6.43 is renamed QP.
   * Lemma P needs no endpoint-anchor hypothesis. Its `k < 0` half follows by the reflection
     `(U, V) ↦ (2y − V, 2y − U)`.
4. *Checked and found correct:*
   * the case (b) lifting, in all nine `(d₀, error)` sub-cases;
   * the Lean 23/16 contradiction for `n = 5, 7, 9, 11, 13`
     (e.g. `n = 9`: `23·2^6 = 1472 > 16·85 = 1360`);
   * the scope of Lemmas E (S and S\*), P (S\* only for `|k| ≥ 4`), Q and QP (S and S\*).

**Lemma E2 (excess 2; agy).** For `n ≥ 6`, a set with an anchor of excess 2 and no triple fibres
has an S-witness.
* Proof (agy): By §6.33(b), the set is a sign-flipped type-N normal form
  `C = u·{0, ε₀·1, ε₁·2, …, ε_{m−2}·2^(m−2), z*}` with `z* = 2^(m−1) − 2` (`2z* ≡ −3`). A
  case analysis on the first signs `(ε₀, ε₁)` either finds two disjoint AP edges or ends in the
  star `{0, −1, 2, 4, …, 2^(m−3), −2^(m−2), z*}`. That star has the CUBE
  `2·(−2^(m−2)) + 0 = z* + (−1) + 2`, whose `N` misses the edge `{0, 4}`. One sporadic set at
  `m = 5` is handled separately.
* **Independent machine check** (`experiments/mersenne_rigidity/e2_excess2.c`, mine): all `2^m` sign vectors for `n = 6, …, 14` were
  tested against every AP / QUAD / CUBE pair. Every one has an S-witness. At `n = 5` four sign
  vectors have none, which is consistent with the 140 exceptions at `n = 5`.
* **Consequence (with Lemma E1):** every non-binary set without an S-witness has
  **excess ≥ 3 at every anchor**. Before this, that was known only for AP-free sets (§6.33).

**Validity of `C \ N(p)` (agy's B1-1, B3-1).**
* For any relation `p ∈ L ∩ Δ` with `−p ∉ Δ` (an AP), full Rule 1 makes `D = C \ N(p)` a valid
  `(n − 2)`-set in `Z/M`. For a QUAD this holds for both sides.
* This is the special case `Y = N(p)` of half-validity (§6.39).
* Its useful weak form also holds under S: every anchored cube of `D` is injective, because a
  collision inside `D` is a CUBE whose `N ⊆ D` misses `N(p)`.
* Applied to the one-AP case `0 + 2y = 2·y` at `n = 8`:
  * Of the 866 hard sets, only 48 have `D = C \ {0, 2y}` anchored-injective (44 have `D` valid).
  * All 48 contain a parallel pair.
  * The two counterexamples of §6.43 die inside `D`:
    `2·111 + 69 = 7 + 64 + 93` and `3·95 + 60 = 8 + 64 + 66 + 80`.
* **Conjecture AP-Q1\* (agy).** AP-Q1 holds once `D` is anchored-injective.
  * No exception at `n = 6, 7, 8, 9`.
  * At `n = 9` this covers 55,442 orbit representatives.

**One-AP case at `n = 9`, exhaustive (`agy_round7/r7_b1_n9_exhaustive.c`).**
* *Normalisation.* The endpoints are `{0, v}`, with `v` running over unit-orbit representatives
  `{1, 3, 5, 15, 17, 51}` of `Z/255`. The value `v = 85` is the order-3 triangle, i.e. case (b).
* *Pruning.* Exactly one AP; no AP × CUBE kill at the anchors `0`, `v`, `y`; `D` anchored-injective.
  The pruning is monotone in prefixes.
* *Final test.* No AP × CUBE kill at any `W`-anchor.
* I read the pruning logic and confirmed that each test removes only sets that already have an
  S-witness. I reran the program:
  `surv_all = 0` for every orbit. Anchored-injective `D` counts are 118, 236, 0, 240, 7,616, 47,232
  (about 13 min in total). In 2 sets, all at `v = 1`, Lemma P has `|k| = 6`, the first time it does real work.
* **So Conjecture S holds for every `n = 9` set with exactly one AP.**
* I also ran the remaining `n = 7` orbits (`v = 3, 7, 9`): no survivors.

**Star chains (`r7_b2_starchains.c`, rerun).**
* All star sets with `ℓ ≥ 2` leaves that survive the centre: 5,429 sets at `n = 6, 7, 8`, and
  57,587 at `n = 9` with a chain of length ≥ 2 at root 1. Every one is killed at a **leaf** anchor.
* `max ℓ = n − 4` and `max(ℓ + c) = n − 3` throughout.
* agy proves `ℓ ≠ m − 1` cleanly. Its argument for `ℓ ≠ m − 2` needs work: the `e_0 = 3` sub-case
  (where `A = {0, w₁, u, w₁ + u}` is a 4-term AP) is only sketched. So treat `ℓ ≤ n − 4` as a
  conjecture with data for `n ≤ 9`.

**Case (c) at `n = 8`, exhaustive (`r7_b3_case_c_d_global.c`, rerun, 80 s).** All 56,056,096
AP-free sets with exactly one QUAD (normalised to `a = 0`, `x = 1`) are killed by a QUAD × CUBE pair.
The six-point witness is needed only at `n = 6` (180 sets) and `n = 7` (252). Samples at `n = 9`
(1,914) and `n = 10` (973) behave the same way.

**Case (d): single-anchor Lemma OB (S\* only).**
* At `n = 7`, all 204,960 Sidon sets are killed at one anchor by Lemma OB. A CUBE × CUBE pair at
  one anchor kills only 163,800.
* At `n = 6`, the 60 Sidon sets (one class, `{0, 1, 3, 8, 12, 18}` mod 31) need cross-anchor
  arguments.
* Samples at `n = 8–11`, and nine greedy `B₃` sets at `n = 13` with no `|N| = 3` relation, are all
  killed at a single anchor.
* **Conjecture OB-d (agy).** For `n ≥ 7`, case (d) dies at a single anchor under full Rule 1.

**Two smaller facts.**
* *Parseval.* With no triple fibres at anchor `a`,
  `Σ_{χ≠1} Π_{x≠a} |1 + χ(x − a)|² = 2M·e_a − (M + 1)`. This is immediate from
  `Σ m_a(g)² = M + 1 + 2e_a`.
* *Anchored injectivity is weaker than validity away from the minimal modulus.* This answers the
  question left in §6.42: `D = {8, 50, 51, 64, 110, 112}` mod 127 has every anchored cube injective,
  yet `3·64 + 3·110 ≡ ΣD` (I checked this).

**Status of S\* (`n ≥ 6`) after round 7.**
* New general fact: every anchor has excess ≥ 3 (Lemmas E1 + E2).
* Case (a), full star and cycle: done (cycle repaired). Chains: open; data to `n = 9`. One-AP:
  open in general; verified for `n ≤ 9`.
* Case (b): done.
* Case (c): open; at `n = 8` a single QUAD × CUBE pair always suffices.
* Case (d): open; at `n = 7` a single anchor suffices under full Rule 1.

### 6.45 Round 8 (ChatGPT): relative uniqueness, the rank-gap lemma, and Theorem Q5 (2026-12-07)

ChatGPT took question 1 of round 8 (the one-AP case). Write `C = {0, y, 2y} ⊔ W`, `D = {y} ⊔ W`,
`w = |W| = n − 3`, and `s(U) = Σ_{x∈U}(x − y)` for `U ⊆ W`. I checked every proof below line by
line. The machine checks are in `experiments/mersenne_rigidity/rl_q5_check.py`.

**(DU).** Under full Rule 1, no nonzero `r ∈ L ∩ Δ` has `N(r) ⊆ D`. This is half-validity (§6.39)
for `Y = N(p)`, `p = 2e_y − e_0 − e_{2y}`; it is stronger than "`D` valid".

**Lemma RL (relative uniqueness).** Let `G = {−y, y} ∪ {x − y : x ∈ W}`, the elements of `C \ {y}`
centred at `y`. Then (DU) holds iff, for every `U ⊆ W`, the only multiset over `G` of length
`≤ |U| + 1` with sum `s(U)` is `U` itself.
* Forward direction: a rival `V` of length `ℓ` gives `r = m_V − 1_U + (|U| − ℓ)e_y`. This lies in
  `L ∩ Δ` (the `y`-coefficient is `≥ −1`), and `N(r) ⊆ D`.
* Backward direction: take `U = N(r) ∩ W` and let `V` be the positive part of `r` off `y`. Then
  `|V| = |U| − r_y ≤ |U| + 1`.
* Checked. The `+1` in the length is what catches both §6.43 counterexamples.
* ChatGPT's DP checker reproduces 15, 15 and 17 failing subsets on the three round-8 test sets, and
  none on the binary set.
* It also found shorter witnesses:
  * `0 + 2·66 = 8 + 60 + 64` in `{0, 1, 8, 60, 64, 66, 80, 95}`;
  * `0 + 2·112 = 50 + 64 + 110` in `{0, 1, 8, 50, 51, 64, 110, 112}`.

  Both are anchored CUBEs whose `N` misses `{0, 1}`, i.e. plain S-witnesses.

**Rank-gap lemma.** If `U ≠ V ⊆ W` and `s(U) − s(V) = t·y` for some integer `t`, then
`|t| ≥ 2 + ||U| − |V||`.
* Proof: otherwise, padding the smaller side with `|t|` copies of `±y` gives a rival of length
  `≤ |U| + 1`.
* Checked. Special cases:
  * `t = 0`: `s` is injective.
  * difference `y`: never.
  * difference `2y`: only between equal sizes. This is Lemma P.
* *Endpoint excesses (for `y` a unit, scaled to 1).* Sort `B = s(2^W)` cyclically. Let `g_i` be the
  gaps and `d_i` the size jumps. Then `g_i ≥ 2 + |d_i|`. The anchors `0` and `2y` see the same cyclic
  order, with gaps `g_i ± d_i`. So
  `e_0 = 2#{g_i + d_i = 2} + #{g_i + d_i = 3}`, `e_{2y} = 2#{g_i − d_i = 2} + #{g_i − d_i = 3}`, and
  `Σ|d_i| ≤ M − 2^(w+1) = 2^(w+1) − 1`.
* Checked against the round-6 formula `e_0 = 2|A'∩(A'+2y)| + |A'∩(A'+3y)|`. Gaps `≥ 2` force those
  differences to be between neighbours.

**Theorem Q5 (ChatGPT).** If (DU) holds and `ord(y) = 5`, then `W` contains a parallel pair
`{x, x + 2y}`. This needs `5 | M`, i.e. `n ≡ 1 (mod 4)`.
1. Inside a coset of `⟨y⟩` (a 5-cycle under `+y`), `B` contains no two neighbours, by the rank gap
   with `t = ±1`. So each coset holds at most 2 points of `B`. Two points in one coset differ by
   `±2y` and come from an equal-size exchange.
2. With `b = 2^w`, `M = 4b − 1`, the number of doubly occupied cosets is
   `T ≥ b − M/5 = (b + 1)/5`.
3. Reduce each exchange to a disjoint pair `(U_i, V_i)`, with `|U_i| = |V_i| = k_i` and
   `s(U_i) − s(V_i) = 2y`. Then `T = Σ 2^(w − 2k_i)`. (Each coset holds at most one pair, so this
   is exact.)
4. For `i ≠ j`, all four of `U_i ∩ V_j`, `V_i ∩ U_j`, `U_i ∩ U_j`, `V_i ∩ V_j` are nonempty.
   * The first two follow because `1_{V_i} + 1_{U_j} − 1_{U_i} − 1_{V_j}` is a nonzero `Δ`-relation
     with `N ⊆ W`.
   * The last two use `4y = −y`. For example, `s(U_i ∪ U_j) = s(V_i) + s(V_j) − y` is a rival of
     length `|U_i ∪ U_j| + 1`, which Lemma RL forbids.
5. So `{(U_i, V_i), (V_i, U_i)}` is a Bollobás set-pair system. I checked all four
   cross-conditions, including each pair against its own reverse. Hence
   `Σ 1/C(2k_i, k_i) ≤ 1/2`.
6. If every `k_i ≥ 2`, then `T/b = Σ 4^(−k_i) ≤ (3/8)·Σ 1/C(2k_i, k_i) ≤ 3/16 < (b + 1)/(5b)`.
   This is a contradiction, so some `k_i = 1`, which is a parallel pair. ∎

**Checks of Theorem Q5.**
* *Proof.* I checked every step. The only inputs are (DU) and `ord(y) = 5`; it is not limited to
  small `n`, and it does not use `|N| = 3`.
* *`n = 5` (`M = 15`), my brute force.*
  * For each of the four `y` of order 5, exactly 10 sets satisfy (DU).
  * All of them contain a parallel pair.
* *`n = 9`.* Here `v = 2y = 51` is exactly this sub-case (`y = 153`, order 5). agy's exhaustive run
  (§6.44) found all 47,232 anchored-injective sets in that orbit to have a parallel pair. This is
  consistent, since (DU) implies anchored injectivity.

**Corollaries (checked).**
* *Exactly one reduced exchange.* With `ord(y) = 5`, the parallel pair `U_1 = {x + 2y}`,
  `V_1 = {x}` is the only reduced exchange: any other would need `x + 2y ∈ U_j ∩ V_j`.
* *Quotient.* Put `π : Z/M → Z/(M/5)`, `W' = W \ {x, x + 2y}` and `h = π(x − y)`. The
  `3·2^(w−2) = (3/4)b` sums `jh + Σ_{z∈U} π(z − y)` (`j ∈ {0, 1, 2}`, `U ⊆ W'`) are pairwise
  distinct in `Z/(M/5)`.
  * They miss exactly `(b − 4)/20` residues, so they cover more than 93.75%.
  * In group-ring form: `(1 + z^h + z^(2h))·Π_{u∈W'}(1 + z^(π(u − y))) = J − H` with
    `|H| = (b − 4)/20`.
* *General order `q = ord(y) ≥ 5`.* Same-direction exchange supports have matching number at most
  `(q − 3)/2`: `(q − 1)/2` disjoint ones would sum to `(q − 1)y = −y` and produce a length-`+1`
  rival. This gives nothing when `y` is a unit (`q = M`), which is the main obstacle.

**What this does and does not do.**
* Theorem Q5 is the first argument in which a Bollobás-type weighted bound clashes quantitatively
  with the modulus. It confirms that the intersecting-family idea of §6.38 can work once the group
  supplies extra intersection conditions.
* But it only forces the parallel pair, and only for `ord(y) = 5`. The one-AP case is still open
  even there: the parallel pair still has to be killed. The near-tiling of `Z/(M/5)` above is the
  natural next target.
* ChatGPT's `n = 10` adversarial sampling found no counterexample. ChatGPT itself rates this as weak
  evidence, since its generator rarely completes even when parallel pairs are allowed.

### 6.46 Round 9 (Codex): the order-5 branch is closed for S\*; star chains have `ℓ ≤ n − 4` (2026-12-07)

Codex answered all four questions of round 9. Its files are in `codex_round9/` (`Q5.md`,
`unit-star.md`, `q5_check.py`, `unit_check.py`). I checked every step of both proofs below and
reran both scripts.

**Correction to the round-9 brief (Codex).** Full Rule 1 ⇒ (DU) ⇔ RL, and the first arrow is not
reversible. `{0, 1, 2, 4, 6}` mod 15 satisfies (DU) for the AP `0 + 2 = 2·1` but violates full Rule 1
through the two APs `0 + 4 = 2·2` and `2 + 6 = 2·4`. I confirmed this. §6.45 already states the
one-way version, so Theorem Q5 is unaffected.

**Theorem Q5-kill (Codex).** Let `n ≥ 9` and `M = 2^(n−1) − 1`. If `C` contains a 3-AP whose
difference has additive order 5, then `C` violates full Rule 1. Other APs may be present. (`5 | M`
forces `n ≡ 1 mod 4`.)

*Proof outline, each step checked.*
1. **Core.** Centre the midpoint at 0. By Q5 and its corollary,
   `C = {0, ±y, p, p + 2y} ⊔ R` with a unique reduced exchange. Let `H = ⟨y⟩`,
   `π : Z/M → G = (Z/M)/H`, `h = π(p)`, `a = 2^|R| = 2^(n−5)` and `|G| = N = (16a − 1)/5`. The
   `3a` values `A(S) + jh` (`S ⊆ R`, `j = 0, 1, 2`) are distinct.
2. **Lifting table.** The core carries three relations, with negative supports `{−y, y}` (the AP),
   and `{y, p}` and `{−y, p + 2y}` (the QUAD `−y + (p + 2y) = y + p` and its reverse). Take a quotient
   equation `A(T) = A(S) + c·h` with `T ⊆ R` a set, `S` a multiset, nonzero formal difference, and
   `d = |T| − |S|`. It lifts to a relation whose `N` misses one of those three pairs in each case:
   * `c = 0`, `d ≥ −1`;
   * `c ≥ 1`, `d ≥ c − 1`;
   * `c = −1`, `d ≥ −1`.

   I verified the three constructions. In each, the core offsets `{0, ±2} + {−1, 0, 1}` cover
   `Z/5`, and the core's negative part avoids one known pair. Extra positive length is padded with
   the centre 0. The QUAD makes this an S\* argument.
3. **Gaps along `h`, case `3h ≠ 0`.** The `a` blocks `{A(S), A(S) + h, A(S) + 2h}` are disjoint.
   The successor of a block along `+h` is `3 + L` steps away, so `L̄ ≤ (a − 1)/(5a) < 1/5`. Row 2
   gives `d ≤ L + 1`. Put `D = 1 + L − d ≥ 0`; then `D̄ = 1 + L̄`.
4. **Triangle Bollobás.**
   * Arrows in the cells `P_j = {(0,j), (0,j+1), (1,j+1)}` or `Q_j = {(0,j), (1,j), (1,j+1)}` of the
     `(L, D)` grid form cross-intersecting families. For same `L`, use row 1; across `L = 0, 1`, use
     rows 2 and 3, since `d₁ − d₀ ∈ {0, 1}` in exactly these triangles.
   * A reduced pair covers at most `2^(−k)` of the starts. So each triangle gives
     `Σ_cells x_cell / λ_d ≤ 1`, where `1/λ_d` is 2 for `d = 0`, 2 for `|d| = 1` (or 8/3 with no
     singleton), and 4 for `|d| = 2`.
5. **The three branches.**
   * *No `±3h` singleton.* The combination `4P₀ + 2P₁ + P₂ + 2Q₀` (I recomputed the coefficients
     16, 12, 8, 4, 8, 12) gives `9 ≥ 12 − 12L̄`, so `L̄ ≥ 1/4`.
   * *A `−3h` singleton `z`.* Starts containing `z` (half of them) step to `S \ z` with `L = 0`. Every
     other `L = 0` arrow has `d = 1` and its target contains `z`. Removing `z` gives equal-rank
     exchanges of difference `6h`, which cover at most a quarter of the starts. So `L̄ ≥ 1/4`.
   * *A `+3h` singleton `z`.* Merge pairs of blocks into 6-blocks (`L̄ < 2/5`). Put `2z` into the
     rival, which gives `D = L − d ≥ 0`. Then `P₀ + Q₀` gives `L̄ ≥ 1/2`.

   All three contradict step 3.
6. **Case `3h = 0`.** Here `K = ⟨y, p⟩` has order 15.
   * The complements of the three core negative supports have sums `2u, u, u` (`u = p + y`).
     Together with two core points on the positive side, they reach every element of `K`.
   * So `{0} ∪ π_K(R)` is a valid `(n − 4)`-set mod `M/15`. But
     `M/15 = (16a − 1)/15 < (23/16)·2^(n−5)`, which contradicts
     `cyclic_min_modulus_twentythree_sixteenths_gap` for `n ≥ 9`.
   * At `n = 5`, `R = ∅` and the quotient set is a single point. That is why
     `{0, 1, 3, 6, 7}` mod 15 survives. ∎

*Machine checks (`q5_check.py`, rerun).*
* `n = 5` (DU)/parallel counts: 10 for each `y`.
* Order-15 coverage: holds for every `p`.
* Both triangle certificates: checked for `k ≤ 100`.
* The (DU)-but-not-Rule-1 example.

At `n = 9` the sub-case is agy's exhaustive orbit `v = 51` (§6.44), which has no survivors. This is
consistent.

**Star chains: `ℓ ≤ n − 4` (Codex).** This fills the gap in agy's `ℓ = m − 2` argument (§6.44). It
uses only S-witness tools (E1, E2 and the star slice lemma).
* With `W = {w, u}`, we have `A = {0, w, u, w + u}` and `e₀ = |A ∩ (A + σ)| ≥ 3`. Also `σ ≠ 0`,
  since otherwise a half-chain sum vanishes.
* `e₀ = 4` is impossible: a nonzero shift has odd order, which cannot divide 4.
* For `e₀ = 3`, the arrows form either a 4-path or a 3-cycle plus an isolated point. The reflection
  `x ↦ w + u − x` rules out the second (it would have two fixed points in an odd modulus). So `A` is
  a 4-AP, which forces `u = ±2w` or `w = ±2u`.
* Three of these four options contradict the leaf and star definitions. The last, `w = −2u` with one
  chain, gives `σ = (2^(ℓ+1) − 2)w = 3u`, but also `σ = ±u`.

I checked each step. Together with `ℓ ≠ m − 1` (agy) and the full-star theorem, every pure-chain
star has `ℓ ≤ n − 4`. Excluding chains in general remains open. The stronger `ℓ + c ≤ n − 3` is
also unproved.

**Unit difference: multi-anchor tools (Codex), not a proof.**
* Normalise to `C = {−1, 0, 1} ⊔ W`. Define `G₀(t) = min_U(|U| + ρ(t, s(U)))` and
  `G_{j+1}(t) = min(G_j(t), 1 + min_x G_j(t − x))`.
* (DU) implies `G_j(t) + G_j(σ − t) ≥ w + 2·1_{t∉B}`. This gives a global budget `L_j ≤ K`, and an
  exact (DU) criterion `D(s(U) − x) ≥ |U| + 1`.
* The three `n = 8` test sets, and two constructed `n = 9, 10` sets, all exceed the budget. Binary
  controls give 0. (`unit_check.py`, rerun.)
* Still missing: a proof that every one-AP set exceeds it.

**Status of S\* (`n ≥ 6`) after round 9.**
* Every anchor has excess ≥ 3.
* Case (a), the star:
  * full star and cycle: done;
  * chains: `ℓ ≤ n − 4` proved, exclusion open;
  * one-AP: the order-5 difference branch is **done** for `n ≥ 9`; the unit-difference case and
    other orders are open; verified for `n ≤ 9`.
* Case (b): done.
* Cases (c) and (d): open.

### 6.47 (DU) alone forces a second AP (computer data, `n ≤ 9`); Conjecture DU-2 (2026-12-07)

Setting: `C = {−y, 0, y} ⊔ W`, `|W| = n − 3`, with the AP `p : (−y) + y = 2·0`. (DU) for `p` says that
no nonzero `r ∈ L ∩ Δ` has `N(r) ⊆ C \ {−y, y}`. Full Rule 1 implies (DU) (§6.45, one-way).

I enumerated every `W` that satisfies (DU) and nothing else.
* `du_y.c` uses Codex's exact criterion (§6.46): `D(s(U) − x) ≥ |U| + 1` for every `U ⊆ W` and every
  `x ∈ {±y} ∪ (W \ U)`.
  * Here `D(t)` is the least number of terms from `{±y} ∪ W`, with repetition, that sum to `t`.
  * The criterion is monotone in `W`, so it prunes at every level.
* `du_direct.c` is independent. It works from the definition: it lists every `N ⊆ C \ {±y}` and runs a
  multiset DP over the positive part. It gives the same counts for every row with `n ≤ 7`.

| `n` | `M` | ord `y` | `W` with (DU) | non-binary | non-binary with one AP |
|---|---|---|---:|---:|---:|
| 5 | 15 | 15 | 10 | 8 | **2** (`{−1, 0, 1, 4, 6}` and its mirror) |
| 6 | 31 | 31 | 34 | 32 | 0 |
| 7 | 63 | 63 | 80 | 78 | 0 |
| 7 | 63 | 7 | 264 | 264 | 0 |
| 7 | 63 | 9 | 0 | 0 | 0 |
| 7 | 63 | 21 | 78 | 78 | 0 |
| 8 | 127 | 127 | 120 | 118 | 0 |
| 9 | 255 | 255 | 108 | 106 | 0 |
| 9 | 255 | 85 | 8 | 8 | 0 |
| 9 | 255 | 51 | 16 | 16 | 0 |
| 9 | 255 | 17 | 0 | 0 | 0 |
| 9 | 255 | 15 | 0 | 0 | 0 |
| 9 | 255 | 5 | 0 | 0 | 0 |

* `classify.py` collects every anchored collision at every anchor (APs, QUADs and CUBEs). It then
  counts the 3-APs of `C` and looks for a violating pair.
* `apshape2.py` records which core points the extra APs use.

**Observation.**
* For `6 ≤ n ≤ 9`, every non-binary set that satisfies (DU) contains a second 3-AP (at `n = 9`, at least 5 APs). In every
  case one of these APs has the form `εy + w′ = 2w` with `w ∈ W`, `w′ ∈ W ∪ {0}` and `ε = ±1`. For
  `n ≥ 7` the data always allow `w′ ∈ W`; at `n = 6`, four sets only have `w′ = 0`.
* Every such set violates S, checked for `n ≤ 9`.
* `n = 5` is a true exception: `{−1, 0, 1, 4, 6}` mod 15 has one AP and satisfies (DU).

**Conjecture DU-2.** Let `n ≥ 6`, `C = {−y, 0, y} ⊔ W` mod `M = 2^(n−1) − 1` with `3y ≠ 0`. If (DU) holds
for `p`, then there exist `w ∈ W`, `w′ ∈ W ∪ {0}` and `ε = ±1` with `εy + w′ = 2w`. In particular `C` has a
second AP.

DU-2 would close the one-AP case of S\* for every order of `y` at once. A one-AP set satisfies (DU)
under full Rule 1, so DU-2 would give it a second AP, a contradiction. The conjecture involves only
one AP and the set `W`. No pairwise comparison of relations is needed.

**`|U| = 1` part of the criterion (proved).** `D(t) ≤ 1` iff `t ∈ {0, ±y} ∪ W`. So (DU) gives:
* no two points of `W` differ by `±y`;
* `±2y ∉ W`;
* `u ≠ w + w″` for `u ≠ w` in `W` and `w″ ∈ W`, with `w″ = w` allowed (no AP `0 + u = 2w`).

Programs: `experiments/mersenne_rigidity/du_y.c`, `du_direct.c`, `du_classify.py`, `du_apshape.py`.
The `n = 9` rows took about 1.5 CPU-hours each (55–60 million search nodes). Order 5 is covered by
Theorem Q5-kill only under full Rule 1; its (DU)-only run is still going. Order 3 is case (b). ChatGPT's random search at `n = 9, 10` (§6.48) found no counterexample.

This conjecture was sent out as round 10 of the brief.

### 6.48 Round 10 (ChatGPT): Lemma EX, the EX-Gap lemma and the order-15 core (2026-12-07)

ChatGPT answered round 10 (identified by its `utm_source=chatgpt.com` links). DU-2 is still open. I
checked every proof below and reran every computation. Scripts:
`experiments/mersenne_rigidity/r10_ex_check.py`, `r10_order15_check.py`, `r10_n8_stats.py`.

**Red team of Q5-kill, `+3h` singleton branch: no problem.**
* Put `S′ = S + {z, z}`, so `d′ = d − 2`.
* If `d ≥ L + 1`:
  * `L = 0` gives `d′ ≥ −1`, so row 1 of the lifting table applies;
  * `L ≥ 1` gives `d′ ≥ L − 1`, so row 2 applies with `c = L`.
* The formal difference is nonzero, because `z` has coefficient 2 on one side only. So `D = L − d ≥ 0`
  in every cell. Also `6h ≠ 0`, since `|G|` is odd and `3h ≠ 0`.

**Independent reproduction of the §6.47 table.** ChatGPT used a third method: a bitset DP that tracks
which `t` have at least one and at least two multiset representations of length `≤ j`. Every count
agrees with §6.47, including the strong form of DU-2 for `6 ≤ n ≤ 8`.

**Lemma EX (exact extension criterion) [proved; I checked it].** Let `W` satisfy (DU), and let
`x ∉ W ∪ {0, ±y}`. Put `P_j = {t : D_W(t) ≤ j}`, with `D_W` the shortest length over `{±y} ∪ W`. Define
* `F₀ = ∪_{U ⊆ W} (P_{|U|+2} − s(U))`;
* `F_k = ∪_{U ⊆ W, |U|+1 ≥ k} (s(U) − P_{|U|+1−k})` for `1 ≤ k ≤ |W| + 1`.

Then `W ∪ {x}` satisfies (DU) iff `x ∉ F₀` and `kx ∉ F_k` for all `k ≥ 1`.

*Proof.* Take a new competitor for a target `U′`. There are three cases.
1. `x ∉ U′` and the competitor has `k ≥ 1` copies of `x`. This is `kx ∈ F_k`.
2. `x ∈ U′` and the competitor has no `x`. This is `x ∈ F₀`.
3. `x ∈ U′` and the competitor has `j ≥ 1` copies. Cancel one copy.
   * If `j = 1`, we get an old competitor, which (DU) for `W` forbids.
   * If `j ≥ 2`, we are back in case 1 with `k = j − 1`.

Each membership also gives a competitor back. The competitor differs from the target because exactly
one side contains `x`. ∎

`r10_ex_check.py` compares EX with the direct (DU) test on random (DU)-prefixes mod 31 and 63
(`y = 1, 9, 3`): 12,091 extensions, 0 mismatches.

**EX-Gap [proved; I checked it].** Let `A, B′ ⊆ W` be disjoint, `d = |A| − |B′|`, and
`x = s(A) − s(B′) + ty`. If `|t| ≤ 1 + |d − 1|`, then `W ∪ {x}` violates (DU).
* With target `B′ ∪ {x}` and competitor `A + |t|·(±y)`, a violation needs `|t| ≤ 2 − d`.
* With target `A` and competitor `B′ + x + |t|·(∓y)`, a violation needs `|t| ≤ d`.

In particular, every legal extension satisfies `x ∉ B − B + {0, ±y}`.

**Order-15 core [proved; the table recomputed].** Take `C₀ = {−y, 0, y, 4y, 6y}` with `ord(y) = 15`.
This is the `n = 5` exception.
* Let `c(t) = min(|V| − |U|)` over `U ⊆ {4y, 6y}` and multisets `V` over `{±y, 4y, 6y}` with
  `s(U) − s(V) = t`. Then `c(t) ≤ 1` on `⟨y⟩`, and `c(t) ≤ 0` except at `t = ±y`.
* The full table, in units of `y` mod 15: `c = −2` at 10; `−1` at 4, 6, 9, 11; `1` at ±1; 0 elsewhere.
* The search is exhaustive, since `c ≤ 0` forces `|V| ≤ 2`.
* *Quotient lemma.* Suppose `C = C₀ ⊔ R` satisfies (DU). Then `π(R)` in `Z/(M/15)` has a strong
  property: every subset sum has no other multiset representation of equal or smaller length.
  * Lift such a quotient collision. The error lies in `⟨y⟩`, and compensating it with cost `≤ 1`
    violates (DU).
  * Coverage is `2^(n−5)/(M/15) > 15/16`.
* *Doubling corollary.* `π(v) = 2π(u)` forces `2u = v ± y`, which is exactly the DU-2 shape. Here
  `|S| = 2 > |T| = 1`, so cost `≤ 0` is needed, and that fails only at `±y`.
* *`n = 9` [computer].* Mod 17, 32 of the 1,820 four-sets have distinct subset sums, and none has the
  multiset property. So `C₀` cannot sit inside any (DU) 9-set, other APs allowed. Recomputed.

**(DU) survivors are not small perturbations of the binary set [computer; recomputed].**
* Comparison: `n = 8`, `y = 1`, all 120 survivors against all 2,286 binary affine images mod 127.
* Number of points that must be replaced to reach a binary image:

  | replaced | 0 | 1 | 2 | 3 | 4 |
  |---|---:|---:|---:|---:|---:|
  | sets | 2 | 14 | 14 | 42 | 48 |

* Example: `{0, 1, 3, 5, 11, 76, 102, 126}` shares at most 4 points with any binary image.
* Structure counts:
  * 84 contain `±3y`;
  * 34 of the other 36 contain a parallel pair `{w, w + 2y}`;
  * the remaining two are mirror images, e.g. `W = {4, 7, 15, 31, 63}`, a signed doubling chain
    `w′ = 2w ± y`.
* Every survivor has at least 2 signed-doubling edges `w → 2w ± y ∈ W ∪ {0}`. Distribution: 2 edges
  in 6 sets, 3 in 72, 4 in 38, 5 in 4.

**Random search at `n = 9, 10` [computer, ChatGPT; not rerun].**
* Method: greedy random extension with (DU) and "no second AP" enforced on every prefix, 10,000 runs
  per orbit.
* Result:
  * `n = 9`: 12,824 complete 8-point prefixes over six orders, with no counterexample;
  * `n = 10`: 58 prefixes, with no counterexample.
* This is not uniform sampling.

**Reformulation (conjecture).** For a (DU)-prefix `W₀` with `|W₀| = n − 4` and only one AP, every legal
extension in `E(W₀)` creates a second AP. This is equivalent to the weak DU-2 by monotonicity.
* Example: `M = 31`, `W₀ = {4, 6}`. The legal extensions are exactly `13, 15, 16` (recomputed). Each
  gives a signed-doubling AP:
  * `2·6 = 13 − 1`;
  * `2·15 = −1 + 0`;
  * `2·16 = 1 + 0`.

**Status.**
* DU-2 is open. If proved, it closes the one-AP case of S\* for every order of `y`.
* EX turns DU-2 into a covering problem for forbidden extension values.
* The order-15 core shows that relative uniqueness survives quotients, so it can reduce dimension.

### 6.49 The last layer is empty at `n = 8, 9`: Conjecture DU-E (computer data, 2026-12-07)

This follows ChatGPT's reformulation in §6.48.

**Setting.**
* Take a prefix `C₀ = {−y, 0, y} ⊔ W₀` with `|W₀| = n − 4`.
* Assume `C₀` has exactly one 3-AP and satisfies (DU).
* A legal extension is an `x` with `W₀ ∪ {x}` satisfying (DU), via Lemma EX.

`experiments/mersenne_rigidity/lastlayer.c` lists every such prefix. It skips `x` already forbidden by
the weighted EX-Gap set, which is proved, and tests the rest with the exact criterion. Its output
with and without this filter is identical at `n = 7, 8`.

| `n` | ord `y` | one-AP (DU) prefixes | legal extensions | extension with no second AP |
|---|---|---:|---:|---:|
| 6 | 31 | 104 | 18 | 0 |
| 7 | 63 | 3,568 | 22 | 0 |
| 7 | 7 | 4,902 | 0 | 0 |
| 7 | 21 | 4,254 | 132 | 0 |
| 8 | 127 | 160,346 | **0** | 0 |
| 9 | 255 | 4,607,988 | **0** | 0 |
| 9 | 85 | 6,016,774 | **0** | 0 |
| 9 | 51 | 4,585,912 | **0** | 0 |

* **`n = 6, 7`.** Every legal extension creates a new AP through `x`, of one of two shapes:
  * `2x = ±y + t` with `t ∈ W₀ ∪ {0}`;
  * `±y + x = 2w` with `w ∈ W₀`.
* **`n = 8`.** No one-AP prefix can be extended at all: the forbidden sets of Lemma EX cover
  `Z/127`.
* **Coverage at `n = 8`.**
  * The unweighted set `B − B + {0, ±y}` covers `Z/M` for 34,936 prefixes (22%).
  * The weighted EX-Gap set covers it for 154,310 prefixes (96.2%).
  * Each of the other 6,036 prefixes misses between 1 and 10 positions. Full EX covers all of them,
    almost always through `F₀`.
  * Only 18 missed positions avoid `F₀`, and 4 of these need `F₂` alone (`r11_whichF.py`).

**Conjecture DU-E.** Let `n ≥ 8`. If `{−y, 0, y} ⊔ W₀` with `|W₀| = n − 4` has exactly one AP and
satisfies (DU), then `E(W₀) = ∅`. With the exhaustive data for `n = 6, 7`, DU-E implies DU-2, and so
it closes the one-AP case of S\*.

**Counting heuristic.** Sum the EX-Gap interval lengths `2(1 + |d − 1|) + 1` over all disjoint pairs
`(A, B′)`, and divide by `M`.

| `n` | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|
| total length / `M` | 3.85 | 6.00 | 9.34 | 14.49 |

The ratio grows like `(3/2)^(n−4)`. An overlap of two intervals is a short relation on `W₀ ∪ {±y}`,
which is exactly what (DU) restricts. A proof could take the form: total length minus overlaps ≥ `M`.

**`n = 9` (about 70 CPU-minutes per order).** No prefix has a legal last point for orders 255, 85
and 51: about 15.2 million prefixes in all. The weighted EX-Gap set alone covers `Z/255` for 99.3%,
99.7% and 99.7% of them; each remaining prefix misses at most 12 positions. So DU-E holds at `n = 8, 9`
for every order tested, and the share left to `F₀` shrinks as `n` grows.

Round 11 of the brief asks for a proof.

### 6.50 Round 11 (ChatGPT): the Single Ball lemma; DU-E reduces to a covering-radius question (2026-12-07)

ChatGPT answered round 11 (identified by its `utm_source=chatgpt.com` links). DU-E is still open. I
checked every proof below and reran every computation. Scripts in `experiments/mersenne_rigidity/`:
`r11_sb_check.py`, `r11_examples.py`, `r11_p2_check.py`, `r11_rh.py`. The last two read the output of
`DUMPALL=1 ./lastlayer n y`.

**Setting.**
* `W₀` is a (DU) prefix with `r = |W₀|`, `σ = s(W₀)`, and generators `{±y} ∪ W₀`.
* `P_j` is the ball of radius `j`: the residues with a multiset representation of length `≤ j`.
* `H_j = (Z/M) \ P_j`.

**Plain inclusion–exclusion cannot work [proved; I checked it].**
* Let `T` be the total EX-Gap interval length, `a = T/M`, and `P₂ = Σ_x C(m(x), 2)`.
* Cauchy–Schwarz gives `(T − P₂)/M ≤ (3a − a²)/2`, which is `< 1` once `a > 2`. Already at `n = 8`,
  `a = 3.85`.
* The exact loss is `Ω = Σ_x (m(x) − 1)₊`, and `|∪ intervals| = T − Ω`. So §6.49's heuristic needs
  fibre counts, not pair counts.

**Overlap types [proved; checked].** An overlap `s_α + ty = s_β + uy` is a relation `Σ δ_i w_i = τ y`
with `δ = α − β ∈ {−2, …, 2}^r`. Let `p` and `q` be the positive and negative masses of `δ`.

| type | coefficients | condition from (DU) |
|---|---|---|
| I | no `±2` | `\|τ\| ≥ 2 + \|p − q\|` (rank gap) |
| II | `+2` only | `\|τ\| ≥ q − p + 2` |
| III | `−2` only | `\|τ\| ≥ p − q + 2` |
| IV | both `+2` and `−2` | none |

Type IV occurs. Take `W₀ = {30, 70, 119, 121}` mod 127, which is a one-AP (DU) prefix. Then
`70 + 2·119 ≡ 2·30 + 121 ≡ 54`, and two radius-2 intervals coincide.

**Lemma FB (fibre Bollobás) [proved; checked].** Fix `x`, `d` and `t`. For distinct `α, β` with
`s_α + ty = x` and `d_α = d_β = d`, (DU) forces `P_α ∩ N_β ≠ ∅` and `N_α ∩ P_β ≠ ∅`.
* If, say, `P_α ∩ N_β = ∅`, then `δ` has no `+2`. Its positive side is a set, and its negative side is
  a multiset of the same length. That violates (DU).
* So `Σ C(|P_α| + |N_α|, |P_α|)^(−1) ≤ 1` over each fibre.
* The same holds when `|Δd| + |Δt| ≤ 1`.
* This bounds a fibre by roughly `C(r, r/2)`, which is too weak for covering.

**Lemma SB (Single Ball) [proved; checked].** `F₀ = P_{r+2} − σ` and `F_k = σ − P_{r+1−k}`.
* Proof: add the complement `W₀ \ U` to the competitor. Taking `U = W₀` gives the converse.
* So `x` is a legal extension iff `D(σ + x) ≥ r + 3` and `D(σ − kx) ≥ r + 2 − k` for
  `1 ≤ k ≤ r + 1`. One BFS decides every `x`.
* In the same way, **(DU) ⇔ `σ` has no multiset representation of length `≤ r + 1` other than `W₀`.**
* `r11_sb_check.py` compares SB, the `σ`-uniqueness criterion and DB below with the direct (DU)
  definition on random prefixes mod 31 and 63: 7,930 extensions, 0 mismatches.

**Lemma DB (dual balls) [proved; checked].** For `j + k ≤ r + 1`,
`P_j ∩ (σ − P_k) = ∪_{i=r−k}^{j} B_i`, where `B_i` is the set of `i`-subset sums.
* Proof: adding the two representations gives a representation of `σ` of length `≤ r + 1`, which
  must be `W₀`.
* Hence `|P_j ∩ (σ − P_k)| = Σ_{i=r−k}^{j} C(r, i)`. 0 mismatches in the same test.

**Formula P2 [proved; checked on every prefix].** For a one-AP (DU) prefix,
`|P₂| = r + 2 + C(r + 3, 2) − p₂`, where `p₂` is the number of parallel pairs `{w, w + 2y} ⊆ W₀`.
* `r11_p2_check.py` tested it on all 172,970 one-AP (DU) prefixes:
  * `n = 7`: orders 63, 7, 21;
  * `n = 8`: order 127.
* There are no failures. In every case `p₂ ≤ 1`.

**Examples, all recomputed (`r11_examples.py`).** Each is a one-AP (DU) prefix with no legal
extension, but the weighted EX-Gap set misses exactly one residue.

| `M` | `W₀` | residue missed by EX-Gap | why it is still forbidden |
|---|---|---|---|
| 127 | `{8, 12, 14, 62}` | 16 | `12 + 16 = 2·14`, a second AP, caught by `F₀` |
| 127 | `{30, 70, 119, 121}` | 117 | caught by full EX |
| 255 | `{7, 52, 71, 110, 112}` | 108 | caught by full EX |

* For `{8, 12, 14, 62}`: `T = 489`, `Ω = 363`, `P₂ = 897`.
* Ball sizes of `{8, 12, 14, 62}`: 1, 7, 26, 59, 96, 120, 127.

**Reflected gaps (ChatGPT's proposed computation, done here for every prefix).**
* `x` avoids `F₀ ∪ F₁` iff `z = σ + x` lies in `RH = H_{r+2} ∩ (2σ − H_r)`.
* `r11_rh.py` reports, for each prefix, how many residues each test leaves:

| `n`, ord `y` | prefixes | `P_{r+2}` covers everything (`H_{r+2} = ∅`) | `RH = ∅` | legal extensions |
|---|---:|---:|---:|---:|
| 7, 63 | 3,568 | 3,420 | 3,518 | 22 |
| 7, 7 | 4,902 | 4,902 | 4,902 | 0 |
| 7, 21 | 4,254 | 3,786 | 4,110 | 132 |
| 8, 127 | 160,346 | **160,214 (99.92%)** | 160,342 | 0 |

* For all 4,607,988 prefixes with `n = 9`, `y = 1`, see §6.51.
* At `n = 8` the ball of radius `r + 2` alone is the whole group for all but 132 prefixes.
* `F₁` then leaves 4 prefixes, each with one residue, and `F₂` kills all 4.

**Sharper target (conjecture, from this data).** For `n ≥ 8` and a one-AP (DU) prefix, the Cayley
graph of `Z/M` with generators `{±y} ∪ W₀` has diameter at most `r + 2`. The rare exceptions are
handled by `F₁` and `F₂`. Together with Lemma SB, this would give DU-E. DB says the two balls meet
exactly on subset sums just below the critical length `r + 1`. The question is whether they must
then fill the group by length `r + 2`.

**Red-team items.** ChatGPT re-read `lastlayer.c` and found the EX-Gap radius and the pruning
correct. It also confirmed case 3 of Lemma EX.

### 6.51 DU-E data at n = 9 (complete) and n = 10 to 15 (sampled); the binary near-miss family (2026-12-07)

Programs in `experiments/mersenne_rigidity/`:
* `r12_rh.c`: a C version of `r11_rh.py`. It also reports `p₂` and, with `EXC=1`, lists every prefix whose ball `P_{r+2}` misses something.
* `r12_diam.c`: diameter of the Cayley graph `Cay(Z/M, {±y} ∪ W₀)`.
* `r12_rnd.c`: random one-AP (DU) prefixes for large `n`.
  * It grows `W₀` one point at a time. Each new point must pass the exact Lemma SB test and must not create a second AP.
  * It then counts every legal last point.
* `r12_chk.c`: checks (DU) and "one AP" for a given list.
* `r12_walk.c`, `r12_dfs.c`: random walk on the last layer, and randomized backtracking.
* `r12_hr.py`: statistics of the shells `H_r`.

`r12_rh.c` reproduces every row of the §6.50 table exactly.

**Reflected gaps at `n = 9` [computer].** Input: every one-AP (DU) prefix for `y = 1` from `DUMPALL=1 ./lastlayer 9 1`.

| `n`, ord `y` | prefixes | `H_{r+2} = ∅` | `RH = ∅` | legal extensions |
|---|---:|---:|---:|---:|
| 9, 255 | 4,607,988 | 4,607,928 | 4,607,986 | 0 |

* Only 60 prefixes have a hole in the radius-`(r + 2)` ball, and each has exactly one hole.
* `F₁` leaves 2 of them, and `F₂` kills both. Orders 85 and 51: see §6.52.

**Diameter [computer].** Diameter of `Cay(Z/M, {±y} ∪ W₀)` over all one-AP (DU) prefixes:

| `n` | `r` | prefixes | diameter `r + 1` | `r + 2` | `r + 3` |
|---|---|---:|---:|---:|---:|
| 7 (ord 63) | 3 | 3,568 | 44 | 3,376 | 148 |
| 8 | 4 | 160,346 | 84,442 | 75,772 | 132 |
| 9 | 5 | 4,607,988 | **4,181,626 (90.7%)** | 426,302 | 60 |

In the random walks below (`n = 10` to `15`), about 97% of the visited prefixes have diameter `r + 1`.

* At `n = 9`, most prefixes already have diameter `r + 1`.
* Diameter `r + 3` is rare: 132 prefixes at `n = 8`, 60 at `n = 9`.

**Lemma (outer shell) [proved].** For every (DU) prefix and `0 ≤ k ≤ r + 1`,
`|H_{r+1−k}| ≥ |P_k| − C(r + 1, k)`. In particular `|H_r| ≥ 2`, so the diameter is at least `r + 1`.
* Proof: Lemma DB with `j = r + 1 − k` gives `|P_j ∩ (σ − P_k)| = C(r, r − k) + C(r, r + 1 − k) = C(r + 1, k)`.
* `σ − P_k` has `|P_k|` elements, and all but `C(r + 1, k)` of them lie outside `P_j`.
* For `k = 1`: `|P₁| = r + 3`, since `0, ±y` and `W₀` are distinct. So `|H_r| ≥ 2`.

**Who are the exceptions?**

| `n` | prefixes with `H_{r+2} ≠ ∅` | with a parallel pair (`p₂ = 1`) | with `p₂ = 0` |
|---|---:|---:|---:|
| 8 | 132 | 128 | 4 |
| 9 | 60 | 58 | 2 |

* At `n = 8` the four prefixes with `p₂ = 0` are `{6, 14, 30, 62}` and `{14, 31, 65, 69}`, together with their mirrors `−W₀`.
* At `n = 9` the only prefixes with `p₂ = 0` are `{6, 14, 30, 62, 126}` and its mirror.
* So, apart from one family, a hole in the radius-`(r + 2)` ball needs a parallel pair `{w, w + 2y} ⊆ W₀`. This is consistent with formula P2: a parallel pair is the only coincidence among sums of length 2.
* Every hole with `p₂ = 1` is already caught by `F₁` (`RH = ∅`).

**Proposition (binary near-miss) [proved].** Let `y = 1`, `N = n − 1 ≥ 7`, `M = 2^N − 1`, and
`W₀ = {2^k − 2 : 3 ≤ k ≤ N − 1}`, so `r = N − 3 = n − 4`. Then `σ ≡ −(2N + 1)`, and:
1. `D(σ + 3) = r + 3`, so `σ + 3 ∈ H_{r+2}`;
2. `D(σ − 3) ≥ r + 2`;
3. `σ − 6 = s(W₀ \ {6})` has length `r − 1`.

So `x = 3` avoids `F₀` and `F₁`, and only `F₂` kills it. Indeed `0 + 6 = 2·3` is a second AP.
`r12_chk.c` confirms that `W₀` is a one-AP (DU) prefix for `8 ≤ n ≤ 14`.
`r12_rh.c` shows `H_{r+2} = RH = {σ + 3}` exactly for `8 ≤ n ≤ 15`.

*Proof of 1 and 2.*
* **Weight fact.** A sum of `a ≥ 1` powers of 2 that is `≡ c (mod M)` has `a ≥ wt(c̄)`.
  * Here `c̄ ∈ [1, M]` is the representative of `c`, and `wt` is its binary weight.
  * Reduce each `2^k` to `2^(k mod N)` and merge equal powers, each merge lowering the count by one. The result is the binary expansion of `c̄`.
  * If `a = wt(c̄)`, no merge happened, so the powers used are exactly the bits of `c̄`.
* Write a representation as `Σ a_k (2^k − 2) + t` with `a = Σ a_k`, at cost `a + |t|`. Then `V = Σ a_k 2^k ≡ −m`.
* **Part 1.** Here `m = 2N − 2 + t − 2a`. Suppose the cost is `≤ N − 1`.
  * If `a = 0`, then `m ≡ 0`, which is impossible because `0 < m < M`. So `a ≥ 1`.
  * Then `m ≥ t + 2|t| ≥ 0`.
  * The weight fact gives `a ≥ N − w`, where `w = wt(m)`. Hence `w ≥ |t| + 1` and `m ≤ t + 2w − 2`.
  * Then `2^w − 1 ≤ m ≤ 3w − 3`, which forces `w = 2`, `t = 1`, `m = 3` and `a = N − 2 = N − w`.
  * So the powers are the bits of `M − 3`, which include `2²`. But `2²` is not available, a contradiction.
* **Part 2.** Here `m = 2N + 4 + t − 2a`. Suppose the cost is `≤ N − 2`.
  * Then `w ≥ |t| + 2`, `8 + t + 2|t| ≤ m ≤ t + 2w + 4`, and `2^w ≤ 3w + 3`, so `w ≤ 3`.
  * The only consistent case is `w = 3`, `t = 1`, `m = 11`, `a = N − 3`.
  * The bits of `M − 11` include `2²`, a contradiction. ∎

*Consequence.* Any proof of DU-E must use `F₂` or a stronger test. `F₀ ∪ F₁` alone is not enough, at any `n`. The diameter conjecture of §6.50 must allow this family; it is not a rare small-`n` accident.

**Random check of DU-E for `n = 10` to `14` [computer].** `r12_rnd.c` (seed 7) counts the legal last points of random one-AP (DU) prefixes:

*Greedy samples* (`r12_rnd.c`; each new point is uniform among admissible ones):

| `n` | ord `y` | prefixes reaching size `n − 4` | with a legal last point |
|---|---|---:|---:|
| 10 | 511 / 73 / 7 | 3,000 / 1,000 / 1,000 | 0 |
| 11 | 1023 / 341 / 93 / 33 / 31 / 11 | 42 / 21 / 12 / 11 / 26 / 36 | 0 |
| 12–14 | several | 0 | — |

From `n = 12` on, greedy growth never reached the last layer in 80,000 to 600,000 attempts per run; it always stopped at size `n − 5` or `n − 6`.

*Random walks on the last layer* (`r12_walk.c`, `y = 1`):
* The walk starts at the binary family below.
* Each step deletes a random point and adds a random admissible point, keeping one AP and (DU).
* It therefore explores the swap-connected component of the binary family.

| `n` | steps per seed | distinct prefixes visited (seed 1 / seed 2) | with a legal last point |
|---|---:|---:|---:|
| 10 | 300,000 | 64,769 / 62,535 | 0 |
| 11 | 300,000 | 32,854 / 31,021 | 0 |
| 12 | 200,000 | 27,449 / 21,618 | 0 |
| 13 | 100,000 | 16,144 / 9,111 | 0 |
| 14 | 50,000 | 4,780 / 4,847 | 0 |
| 15 | 30,000 | 5,725 / 6,360 | 0 |

* No sampled prefix has a legal last point, in either method.
* Greedy attempts usually stop one or two points early, and in almost all of them no legal point exists at all. For example, at `n = 12` all 146,062 attempts that stopped at size `n − 5` had no legal point.
* So at large `n` the obstruction usually appears before the last layer. Last-layer prefixes are rare, but the binary family shows they exist for every `n`.

**Order 5 at `n = 9`.** The exhaustive (DU)-only run for `y = 51` (order 5) finished: 82,481,525 nodes and 0 survivors. Order 5 was already closed by Q5-kill (§6.46).

### 6.52 Round 12 (ChatGPT): the binary near-miss family in full; Lemma CG; the double-pair recursion (2026-12-07)

ChatGPT answered round 12 (identified by its `utm_source=chatgpt.com` links). The corrected diameter
conjecture is still open. I checked every proof below by hand, and I reran every number it reports.
* `r13_v12.py`: the binary family for `8 ≤ n ≤ 16`, and the integer induction for `k = 4, …, 12`.
* `r13_twopair.c`: Lemmas CG and DP and the bound GB2 on every prefix, plus the two conjectures below.

**Theorem BN (binary near-miss) [proved; checked].** Let `N = n − 1 ≥ 7`, `y = 1`, `W_N = {2^k − 2 : 3 ≤ k ≤ N − 1}`. Then:
1. `{−1, 0, 1} ⊔ W_N` satisfies (DU) and has exactly one AP;
2. `H_{r+2} = RH = {σ + 3}` and `D(σ + 3) = r + 3`;
3. `{k : 3 ∈ F_k} = {2}`.

§6.51 had proved `D(σ ± 3)` and checked the rest for `n ≤ 15`. The new parts of the proof:
* **(DU).** Use the σ-uniqueness form of Lemma SB and the weight fact of §6.51.
  * A second representation of `σ` with length `≤ N − 2` gives `m = 2N + 1 + t − 2a ≥ 5`, `w = wt(m) ≥ 2 + |t|` and `m ≤ 3w − 1`.
  * So `w ∈ {2, 3}`.
  * If `w = 2`: `m = 5`, and `M − 5` has the bit `2¹`, which is not available.
  * If `w = 3`: `m = 7`, parity forces `t = 0`, and the equality case of the weight fact makes the representation `W_N` itself.
* **One AP.**
  * Every element of `W_N` is even and lies in `[6, 2^(N−1) − 2]`. So `2w ≠ ±1 + w′` for `w′ ∈ W ∪ {0}`: compare parities, and note that `M − 1 > 2w`.
  * An AP inside `{0} ∪ W_N` gives a second short representation of `σ`.
  * The midpoints `±1` and `±1/2` are excluded directly.
* **Exactly one hole, by an integer induction.**
  * Let `Q_k` be the integers that are sums of at most `k` terms from `{±1} ∪ {2^j − 2 : 3 ≤ j ≤ k}`.
  * Claim: `Q_k ⊇ [0, 2^(k+1) − 2] \ {h_k}`, where `h_k = 2^(k+1) − 1 − 2k`.
  * Base case `k = 4`: the only gap in `[0, 30]` is 23. I enumerated it.
  * Step:
    * the spare term fills the old hole `h_{k−1}`;
    * adding `b_k = 2^k − 2` covers `[b_k, 2b_k] \ {b_k + h_{k−1}}`, and `b_k + h_{k−1} = h_k`;
    * the last two integers are `2b_k + 1` and `2b_k + 2`.
  * Take `k = N − 1` and reduce mod `M`. The only possible hole is `M − 2N + 2 ≡ σ + 3`.
* **`F_k` for `k ≥ 3`.** Here `m = 2N + 1 + 3k + t − 2a`. Then `w ≥ k + 2 + |t| ≥ 5` and `m ≤ 5w − 5`, but `2^w − 1 > 5w − 5` for `w ≥ 5`.

So any proof of DU-E must use `F₂`, even if it uses every other `F_k`.

**Lemma CG (cyclic gaps) [proved; checked].** Let `y = 1` and list the `2^r` subset sums in cyclic order
`b_1, …, b_q`, with `h_i = |U_i|` and gaps `g_i = b_{i+1} − b_i`. The rank gap gives `g_i ≥ 2 + |h_{i+1} − h_i|`.
* Let `S_L` be the residues of the form `s(U) + t` with `|U| + |t| ≤ L`, for `L ≥ r`. Every element of `W` is used at most once.
* The left and right ends of the intervals `[b_i − (L − h_i), b_i + (L − h_i)]` both move forward by at least 2 at each step. Hence
  `|Z/M \ S_L| = Σ_i (g_i − 2L + h_i + h_{i+1} − 1)₊`.
* `r13_twopair.c` compares this with a direct count at `L = r` and `L = r + 2` on every one-AP (DU) prefix:
  * `n = 7` (order 63);
  * `n = 8` (order 127);
  * `n = 9` (order 255).
  * There are 0 mismatches.

**Lemma DP / HK (double pairs) [proved].** Write each multiplicity as `ε + 2b`. Let `S_L^{(d)}` allow at most
`d` duplicated pairs `2w`. Then:
* `S_L^{(d)} = S_L^{(d−1)} ∪ ⋃_w (2w + S_{L−2}^{(d−1)})`;
* `S_L^{(d)} = P_L` once `d ≥ ⌊L/2⌋`;
* for the complements, `K_L^{(d)} = K_L^{(d−1)} ∩ ⋂_w (2w + K_{L−2}^{(d−1)})`.

**Bound GB2 [proved; checked].** Assume `y = 1` and `p₂ = 0`. Let `T₂ = |B ∩ (B + 2)|`, the number of cyclic gaps equal to 2. Then `T₂ ≤ (3/8)·2^r`.
* Proof outline:
  * By the rank gap, a difference of 2 between two subset sums needs `|U| = |V|`.
  * The reduced exchanges `(A_i, B_i)` are cross-intersecting: a disjoint `A_i, B_j` would give a second short representation of `σ`.
  * Bollobás then gives `Σ C(2k_i, k_i)^{−1} ≤ 1`.
  * `p₂ = 0` forces `k_i ≥ 2`, and `C(4, 2)/16 = 3/8`.
* Consequence: `|B + {−1, 0, 1}| ≥ (21/8)·2^r`.
* The largest observed ratio is `T₂/2^r = 0.0625` at `n = 8` and `0.1875` at `n = 9`.

**Hole capacity (HCj) [proved].** If `z ∈ H_{r+2}`, then `z − P_j ⊆ Z/M \ S_{r+2−j}`. With Lemma CG and formula P2 this gives a necessary inequality (HC2) for a hole. This is only a necessary condition.

**Examples, all recomputed.** Each is a one-AP (DU) prefix. The columns count holes at radius `r + 2` with at most `d` duplicated pairs.

| `M` | `W₀` | `p₂` | `d = 0` | `d = 1` | `d = 2` | `d = 3` |
|---|---|---|---:|---:|---:|---:|
| 511 | `{60, 115, 123, 127, 192, 346}` | 0 | 84 | 0 | 0 | 0 |
| 127 | `{17, 41, 80, 91}` | 0 | 29 | 1 | 0 | 0 |
| 255 | `{22, 46, 136, 194, 213}` | 0 | 40 | 2 | 0 | 0 |
| 511 | `{23, 154, 204, 257, 260, 265}` | 0 | 128 | 5 | 0 | 0 |
| 127 | `{38, 40, 44, 65}` | 1 | 39 | 2 | 1 | 0 |
| 127, 255, 511, 1023 | binary family | 0 | 12, 18, 27, 40 | 2 | 1 | 1 |

* Subset intervals alone (`d = 0`) never cover the group, on any prefix.

**Red team: a real bug in `r12_rnd.c` (and in `r12_walk.c`, `r12_dfs.c`, `r12_chk.c`, which share its BFS).**
* The BFS used 999 as the "not visited" marker. Once `M > 1000`, 999 can be a real distance.
* Fixed: the marker is now `UNSEEN = 1000000`.
* No earlier conclusion changes:
  * the extension test only compares distances with thresholds `≤ r + 3`;
  * rerunning the walks and the greedy samples with the fixed programs gives the same output (see below).

**ChatGPT's red-team point on my round-12 task 3.** A midpoint with an endpoint `±1` does not give a short enough representation for `F₂`. So the right target is:

**Conjecture RH-D (ChatGPT).** For `n ≥ 8` and `z ∈ RH`, `x = z − σ` satisfies `2x = a + b` for distinct `a, b ∈ {0} ∪ W₀`. This implies `RH ⊆ σ + F₂` and hence DU-E.
* Every `RH` point satisfies it:
  * `n = 8`: 4 of 4;
  * `n = 9`, order 255: 2 of 2;
  * `n = 9`, order 85: there are no `RH` points, since `F₁` already kills every hole;
  * the walks below.
* It fails at `n = 7`: 12 of 54 RH points. That is expected, because `n = 7` has legal extensions.

**Two-Pair Cover is false; three pairs suffice in all data.** ChatGPT conjectured `S_{r+2}^{(2)} = P_{r+2}` when `p₂ = 0`.
The complete data refute it.

| `n` | prefixes | `K^{(2)} ≠ H` with `p₂ = 0` | with `p₂ ≥ 1` | `K^{(3)} ≠ H` (any `p₂`) |
|---|---:|---:|---:|---:|
| 7 (ord 63) | 3,568 | 0 | 0 | 0 |
| 8 | 160,346 | 2 | 128 | **0** |
| 9 (ord 255) | 4,607,988 | 6 | 176 | **0** |

* The `p₂ = 0` failures are `{4, 14, 30, 62}` and its mirror at `n = 8`. At `n = 9` they are:
  * `{4, 14, 30, 62, 126}`, `{30, 58, 114, 129, 193}` and `{30, 62, 126, 141, 197}`;
  * their mirrors.
* Each has `H_{r+2} = ∅` but one residue that needs three duplicated pairs.
* Note the binary family with 6 replaced by 4.

*Correction (ChatGPT, round 13).* The `K^{(3)}` column is automatic for `n ≤ 9`. A word of length `≤ r + 2 = n − 2`
contains at most `⌊(n − 2)/2⌋ ≤ 3` duplicated pairs, so `S^{(3)}_{r+2} = P_{r+2}` holds by definition when `n ≤ 9`.
The `n = 8, 9` data refute two pairs but say nothing about three. Only the walks with `n ≥ 10` are real evidence for TP3.

**Conjecture TP3 (three pairs).** For a one-AP (DU) prefix with `y = 1` and `n ≥ 8`, `S_{r+2}^{(3)} = P_{r+2}`.
Equivalently, in `K^{(d)}_{r+2}` the intersection over duplicated pairs stabilises at `d = 3`.

*Walks.* I reran the random walks of §6.51 (`y = 1`, two seeds, the same steps) with the fixed `r12_walk.c`.
* The first output line is identical to the old run for every `n`.
* The walk now also tests `K^{(d)}` and RH-D at every step.
* Counts are over steps, so revisits count again.

| `n` | steps | `K^{(2)} ≠ H`, `p₂ = 0` | `K^{(2)} ≠ H`, `p₂ ≥ 1` | `K^{(3)} ≠ H` | RH points in midpoint form |
|---|---:|---:|---:|---:|---:|
| 10 | 600,000 | 0 | 6 | **0** | 2 of 2 |
| 11 | 600,000 | 0 | 3 | **0** | 2 of 2 |
| 12 | 400,000 | 1 | 40 | **0** | 3 of 3 |
| 13 | 200,000 | 0 | 62 | **0** | 4 of 4 |
| 14 | 100,000 | 0 | 132 | **0** | 3 of 3 |
| 15 | 60,000 | 0 | 45 | **0** | 2 of 2 |

The greedy `n = 10` run (`r12_rnd.c`, seed 7) also gives identical output with the fixed BFS.

**Orders 85 and 51 at `n = 9`.** I ran `r12_rh.c` on every one-AP (DU) prefix.

| ord `y` (`y`) | prefixes | `H_{r+2} ≠ ∅` | of these with a parallel pair | `RH ≠ ∅` | legal extensions |
|---|---:|---:|---:|---:|---:|
| 85 (`y = 3`) | 6,016,774 | 628 | 628 | 0 | 0 |
| 51 (`y = 5`) | 4,585,912 | 16 | 16 | 0 | 0 |

* For these orders `F₀ ∪ F₁` alone gives DU-E.
* Every hole comes with a parallel pair. Across all three orders at `n = 9`, all 702 holes with `p₂ ≥ 1` are killed by `F₁`.

### 6.53 Round 13 (ChatGPT): RH-D splits into two distance bounds; Theorem BN4; the pigeonhole filter (2026-12-07)

ChatGPT answered round 13 (identified by its `utm_source=chatgpt.com` links). RH-D and TP3 are still open. I checked
the proofs below and reran every number it reports. Scripts:
* `r14_v13.py`: BN4 and its case lists;
* `r14_shell.c`: shells, the MD table, BS3 and the pigeonhole filter;
* `r14_pig.c`: which split makes the pigeonhole bound work;
* `r14_coll.c`: collisions among short sums.

**TP3 is automatic for `n ≤ 9`.** ChatGPT's correction is recorded in §6.52.

**Lemma MD (midpoints) [proved; checked].**
* Lemma DB with `j = 2`, `k = r − 1` gives `P₂ ∩ (σ − P_{r−1}) = B₁ ∪ B₂`.
* So `2x = a + b` with distinct `a, b ∈ {0} ∪ W` iff `D(2x) ≤ 2` and `D(σ − 2x) ≤ r − 1`, and the second condition is `x ∈ F₂`.
* RH-D therefore splits into two statements about `x ∈ X = RH − σ`:
  * **RH-Short:** `D(2x) ≤ 2`;
  * **RH-F2:** `D(σ − 2x) ≤ r − 1`. RH-F2 alone gives DU-E.
* More generally, `P_k ∩ (σ − P_{r+1−k}) = B_{k−1} ∪ B_k` (MD-k).

**The two halves are independent at `n = 7` [computer; checked].** Over the 54 RH points of order 63:

| | `x ∈ F₂` | `x ∉ F₂` |
|---|---:|---:|
| `D(2x) ≤ 2` | 12 | 18 |
| `D(2x) > 2` | 12 | 12 |

* At `n = 8, 9` all 6 RH points are in the first cell.

**Lemma TU (truncated uniqueness) [proved; checked].** Let `x ∈ X`, `W⁺ = W ⊔ {x}` and `τ = σ + x`.
* `τ` has no representation of length `≤ r + 2` with at most two copies of `x` other than `W⁺`. The three cases are:
  * 0 copies: this contradicts `D(σ + x) ≥ r + 3`;
  * 1 copy: (DU) for `W`;
  * 2 copies: this contradicts `D(σ − x) ≥ r + 1`.
* Consequences:
  * the subset sums of `W⁺` are distinct and satisfy the rank gap;
  * the truncated dual-ball identity (TDB) holds: `P̃_j ∩ (τ − P̃_k) = ⋃_{i=r+1−k}^{j} B⁺_i` for `j + k ≤ r + 2`, where `P̃_j` allows `x` once.
* So a failure of (DU) for `W⁺` needs at least two copies of `x` on the competing side.

**Lemma BS (bilateral shadows) [proved; checked].** Let `z₊ = σ + x ∈ H_{r+2}` and `z₋ = σ − x ∈ H_r`. For `1 ≤ k ≤ r + 1`:
* `A_k ∪ (z₊ − P_{k+1}) ∪ (z₋ − P_{k−1}) ⊆ H_{r+1−k}`, where `A_k = (σ − P_k) \ P_{r+1−k}` and `|A_k| = |P_k| − C(r + 1, k)`.
* For `k = 1`, `A₁ = {σ ± 1}`. This gives (BS1): `|H_r| ≥ |P₂| + [2x ∉ P₂] + Σ_{ε=±1} [x − ε ∉ P₂]`.

**Theorem BN4 (near-binary family) [proved; checked].** Let `N = n − 1 ≥ 7`, `y = 1`, and
`V_N = {4} ∪ {2^k − 2 : 4 ≤ k ≤ N − 1}` (the binary family with 6 replaced by 4). Then `σ = M − (2N + 3)` and:
1. `{−1, 0, 1} ⊔ V_N` satisfies (DU) and has exactly one AP;
2. `K^{(2)}_{r+2} = {σ + 6}` and `K^{(3)}_{r+2} = ∅`;
3. `H_{r+2} = RH = ∅`.

*What I checked by hand:*
* The (DU) case list. A brute-force enumeration also returns exactly `(w, b, t, e, m) = (3,0,0,1,7), (3,1,0,0,13), (4,1,0,0,15)`.
* The integer induction for `Q_k^{(2)}`. Its base case `[0, 62] \ {54}` I enumerated.
* The proof that `σ + 6` needs three pairs. The cases are:
  * `m > 0`: weight bound `m ≤ 17`, then `j + m ≡ 0 (mod 16)` and the `m = 15` subcase;
  * `m = 0`;
  * `m = −1`: `V = 2^N`, with at most 4 extra copies.
* The explicit three-pair word: `σ + 6 = 4·14 + 2·30 + Σ_{j=7}^{N−1}(2^j − 2)`.

`r14_v13.py` confirms all of BN4 for `8 ≤ n ≤ 16`, with (DU) checked for `n ≤ 12`. So two pairs fail for every `n ≥ 8`, and if TP3 holds, 3 is optimal.

**Red team of my programs (ChatGPT).**
* The `D_d` recursion in `r13_twopair.c` is right.
* The truncated `D₀` in `r12_walk.c` is safe, because every extra cost is `+2 ≥ 0`.
* `r12_walk.c` hard-codes `y = 1`. It now refuses other `y`.
* `r13_twopair.c` is limited to `M < 1100`.

**Follow-up computation (mine): outer shells.** Let `Δ₂ = |H_r| − |P₂|`, computed on every one-AP (DU) prefix with `y = 1`.

| `n` | all prefixes: range of `Δ₂` (typical) | prefixes with `H_{r+2} ≠ ∅` | prefixes with `RH ≠ ∅` |
|---|---|---|---|
| 8 | −23 … 13 (around −12) | 1 … 13 | 1, 2 |
| 9 | −33 … 15 (around −28) | 0 … 10 | 2 |

* At the RH points of `n = 8, 9`, the three shadow sets of BS3 for `k = 1` leave exactly one position of `H_r` uncovered. ChatGPT's "near saturation" holds there.

**Lemma PH (pigeonhole) [proved].** If `|P_j| + |P_{r+2−j}| > M` for some `j`, then `P_{r+2} = Z/M`.
* For any `z`, the sets `P_j` and `z − P_{r+2−j}` must meet.
* This is the contrapositive of (HCj): `z ∈ H_{r+2}` gives `z − P_j ⊆ H_{r+2−j}`. Here it is used with full balls, which is stronger than ChatGPT's version with subset-only sets `S`.

**The pigeonhole filter is almost complete [computer].** On every one-AP (DU) prefix with `y = 1`:

| `n` | prefixes | some `j` works | no `j` works | of those, with a real hole | best `j` |
|---|---:|---:|---:|---:|---|
| 7 | 3,568 | 3,100 | 468 | 148 | 1 |
| 8 | 160,346 | 159,826 | 520 | 132 | 2 (83%) |
| 9 | 4,607,988 | 4,607,866 | **122** | 60 | 3 (90%) |

* The working split moves to the middle, `j ≈ (r + 2)/2`.
* The typical margin grows: `|P_j| + |P_{r+2−j}| − M` is about 40 at `n = 9`.
* So for almost every prefix, "no hole in the radius-`(r + 2)` ball" is a pure counting fact about two middle balls.
* **Who fails the filter?** Almost always a prefix with a parallel pair:
  * `n = 8`: 516 of the 520 failures have `p₂ = 1`;
  * `n = 9`: 120 of the 122 have `p₂ = 1`.
* The `p₂ = 0` failures are exactly the prefixes with a real hole:
  * `n = 8`: `{6, 14, 30, 62}` and `{14, 31, 65, 69}`, with their mirrors;
  * `n = 9`: the binary family and its mirror.
* So when `p₂ = 0`, the filter decides the hole question exactly on all data.

**Conjecture PH0.** Let `n ≥ 8`, `y = 1`, and let `W₀` be a one-AP (DU) prefix with `p₂ = 0`. Then `|P_j| + |P_{r+2−j}| > M` for some
`j`, unless `W₀` is the binary family, its mirror, or (only at `n = 8`) `±{14, 31, 65, 69}`.
* PH0 plus Theorem BN would settle the `F₀` part of DU-E for `p₂ = 0` by counting alone.
* The parallel-pair case would remain; there all holes are caught by `F₁` (§6.52).

*Walk check of PH0.* `PIG=1 ./r12_walk n 1 steps seed` prints every visited prefix that fails the filter. I ran `y = 1`, seeds 3 and 4:

| `n` | steps per seed | distinct prefixes failing the filter |
|---|---:|---|
| 10 | 200,000 | only the binary family |
| 11 | 150,000 | only the binary family |
| 12 | 80,000 | only the binary family |
| 13 | 40,000 | only the binary family |

* Here the filter succeeds even on every visited prefix with a parallel pair. At `n = 8, 9` most failures had `p₂ = 1`.
* A proof would need a lower bound for `|P_j|` with `j ≈ r/2`.

*Collisions among short sums.* Let `N_j = Σ_a C(r + a − 1, a)(2(j − a) + 1)` be the number of reduced words of length `≤ j`.

| `n` | `N₂ − \|P₂\|` | `N₃ − \|P₃\|` (min / mean / max) | `N₄ − \|P₄\|` (mean) |
|---|---|---|---:|
| 8 | `p₂ ∈ {0, 1}` (formula P2) | 3 / 10.0 / 21 | 71.5 |
| 9 | `p₂ ∈ {0, 1}` | 4 / 12.8 / 29 | 103.7 |

* Length-3 sums are never collision-free, so a Sidon-type argument alone will not give the lower bound.
* The DB upper bound `|P_j| + |P_{r+1−j}| ≤ M + C(r + 1, j)` is never attained for `2 ≤ j ≤ r − 1` at `n = 8, 9`. So there is no "exact tiling" to exploit at radius `r + 1`.

### 6.54 Round 14 (ChatGPT): exact identities for the pigeonhole margins; the binary-tail theorem (2026-12-07)

ChatGPT answered round 14 (identified by its `utm_source=chatgpt.com` links). PH0 is still open. I checked the identities and
the numbers below by computer on every prefix, and the arguments by hand. Scripts:
* `r15_ps.c`: the four identities and the classification of margins, on every one-AP (DU) prefix with `y = 1`;
* `r15_fam.py`: the BN4 core coverage, and the families BN, BN4 and `W′`.

Notation: `L = r + 2`, `m_j = |P_j| + |P_{L−j}| − M` for `1 ≤ j ≤ L − 1` (the pigeonhole margins), `d_L = min(D, L)`, `q = 2^r`.
`D₀(z)` is the "subset plus `±1`" distance: the least `|U| + |t|` with `s(U) + t ≡ z`, each element of `W` used at most once.

**Four exact identities [proved; checked].**
* **PM:** `Σ_j m_j = (L + 1)M − 2 Σ_z d_L(z) − 2`. This is just `Σ_j |P_j| = Σ_z (L − d_L(z))`, counted twice.
* **PE:** `Σ_j m_j = 10q − 3 − E`, where `E = Σ_{z ∉ B} (d_L(z) + d_L(σ − z) − (r + 2))` is the dual-distance excess. Lemma DB gives
  `d(z) + d(σ − z) ≥ r + 2` off the subset sums, so `E ≥ 0`.
* **GS (gap sums):** inside a cyclic gap of the subset sums of length `g`, with end ranks differing by `Δh`, a point at offset `u` has
  `D₀(z) + D₀(σ − z) = r + min(2u, 2(g − u), η)` with `η = g − |Δh|`. Summed over the gaps:
  **GS2:** `2 Σ_z D₀(z) = rM + Ξ` with `Ξ = Σ_gaps (gη − ⌈η²/2⌉)`.
* **PS:** `Σ_j m_j = 3M − 2 − Ξ + 2Δ`, where `Δ = Σ_z (D₀(z) − d_L(z)) ≥ 0` is the total saving from repeated letters.

`r15_ps.c` checks PM, PE, GS2 and PS on every prefix, with 0 failures:
* `n = 7` (3,568 prefixes);
* `n = 8` (160,346);
* `n = 9` (4,607,988).
It also confirms `η ≥ 2` in every gap (the rank gap). I checked GS2 only in summed form, not point by point.

So the average margin is controlled by two numbers: the gap energy `Ξ` (subset sums only) and the saving `Δ` (from duplicated letters).

**Lower bounds on balls [proved].**
* **RZ (cross-intersection):** two reduced words of the same length that collide give cross-intersecting exchange pairs, as in GB2.
* **BW:** `|P_j| ≥ Σ_{s ≤ j} C(r, s)`, since distinct subsets have distinct sums. This is too weak by a factor of about 8: `|P_j| + |P_{L−j}|` would then
  be about `2^r`, while `M ≈ 8 · 2^r`.
* **CE** is an energy bound that turns GB2-type collision counts into a lower bound on `|P_2|`, `|P_3|`.

**The average criterion is stronger than PH.**
* `Σ_j m_j > 0` implies `max_j m_j > 0`, which gives Lemma PH.
* The converse fails. ChatGPT's example is `{5, 8, 129, 193, 225}` mod 255, with margins `(2, −1, −11, −11, −1, 2)`.
* Red-team point (ChatGPT): PH0 must range over `1 ≤ j ≤ r + 1`. My programs already do.

Classification of every one-AP (DU) prefix, `y = 1` [computer]:

| `n` | prefixes | max > 0, sum > 0 | max > 0, sum ≤ 0 | max ≤ 0 (filter fails) | with `p₂ = 0`: max > 0, sum ≤ 0 | with `p₂ = 0`: max ≤ 0 |
|---|---:|---:|---:|---:|---:|---:|
| 7 | 3,568 | 2,432 | 668 | 468 | 256 | 78 |
| 8 | 160,346 | 157,740 | 2,086 | 520 | 24 | 4 |
| 9 | 4,607,988 | 4,606,646 | 1,220 | 122 | **6** | 2 |

* "max ≤ 0, sum > 0" never occurs, as it must not.
* For `p₂ = 0` the gap between the two criteria shrinks fast.
* At `n = 9` it consists of three prefixes and their mirrors:
  * `{5, 8, 18, 129, 191}` (sum −6);
  * `{5, 8, 129, 191, 224}` (−10);
  * `{5, 8, 129, 193, 225}` (−20).
  All three have max margin 2.

**Theorem BT (binary tail) [proved; numeric base checked].**
* Take a fixed core `C` and append the tail `{2^k − 2 : K ≤ k ≤ N − 1}`.
* Suppose that in the integers, sums of at most `ℓ` terms from `{±1} ∪ C` cover `[0, 2^(K+1) − 2]` except for `e_K` points.
* Then the coverage persists under the binary-tail induction of Theorem BN, the number of exceptions stays `≤ e_K`, and
  `m_1 ≥ n − 1 − e_K`.

For BN4 (core `{4, 14, 30, 62}`, `K = 6`):
* sums of at most 5 terms miss exactly `{54, 112, 113, 115, 116, 117}` in `[0, 126]`, so `e_K = 6`;
* sums of at most 6 terms cover all of `[0, 126]` (BT0).
* So `m_1 ≥ n − 7 > 0` for `n ≥ 8`, and **BN4 passes the pigeonhole filter for every `n ≥ 8`**.
* `r15_fam.py` confirms both coverage facts.

**Families [computer; checked].** Margins `(m_1, …, m_{r+1})` and their sum:

| `n` | binary family BN | sum | BN4 = `W′` | sum |
|---|---|---:|---|---:|
| 8 | (−1, −2, −3, −2, −1) | −9 | (1, −1, −3, −1, 1) | −3 |
| 9 | (−1, −2, −2, −2, −2, −1) | −10 | (3, 3, 0, 0, 3, 3) | 12 |
| 10 | (−1, −2, −2, −1, −2, −2, −1) | −11 | (4, 8, 7, 5, 7, 8, 4) | 43 |
| 11 | … | −12 | … | 106 |
| 12 | … | −13 | … | 233 |
| 13 | … | −14 | (7, 26, 54, 75, 82, 82, 75, 54, 26, 7) | 488 |

* For the binary family every margin is negative and the sum is `−(n + 1)` for `8 ≤ n ≤ 13`.
* ChatGPT's beam search (`n = 10` to `13`) found no PH0 counterexample. The smallest margins came from
  `W′_N = {4, 10} ∪ {2^k − 2 : 5 ≤ k ≤ N − 1}`.
* I checked that `W′_N` is a one-AP (DU) prefix (`r12_chk.c`) and has exactly the ball sizes of BN4 for `8 ≤ n ≤ 13`.
* So near the binary family, the extremal non-binary prefixes pass the filter with margins that grow quickly.

*Size of the two terms [computer].* Over the `p₂ = 0` prefixes:

| `n` | `Ξ/M` min / mean / max | `2Δ/M` min / mean / max | mean of `Σ m_j / M` |
|---|---|---|---:|
| 7 | 3.889 / 5.119 / 10.079 | 0.889 / 2.243 / 7.143 | 0.12 |
| 8 | 3.858 / 5.436 / 17.024 | 1.008 / 2.817 / 14.079 | 0.38 |
| 9 | 3.863 / 5.714 / 27.204 | 1.059 / 3.313 / 24.502 | 0.60 |

* The mean column is `3 − mean(Ξ/M) + mean(2Δ/M)`.
* `Ξ` alone always exceeds `3M`, so the subset-sum gaps alone never make the sum positive; the saving `Δ` from repeated letters is essential.
* Large `Ξ` (clumped subset sums) comes with large `Δ`.

### 6.55 Round 15 (ChatGPT): related work; Lemma SD; Theorems BTM and BT2 (2026-12-07)

ChatGPT answered round 15 (identified by its `utm_source=chatgpt.com` links). It first searched the literature, then proved
three results. PS-C, PH0 and RH-F2 are still open in general. Scripts:
* `r16_sd.c`: Lemma SD on every prefix;
* `r16_btm.py`: Theorem BTM and the BT2 certificate;
* `r16_modtab.py`: the modular table for the two-point family;
* `r16_ps3.c`: the split of `Δ`.

**Related work (pages fetched and read on 2026-12-07; I have not rerun anyone's searches or compiled their Lean).**

* **T. N. Sitjar**, *A lower bound and the cases n = 8, 9 of Fonollosa's minimum-modulus conjecture*, Zenodo, 14 Nov 2026,
  doi:10.5281/zenodo.24228247.
  * Claims `N_min(8) = 248` and `N_min(9) = 504`, i.e. Conjecture 1 for `n = 8, 9`, by two exhaustive searches.
  * The author states that both searches share the same insertion test and normal form.
  * Also proves `N_min(n) ≥ 2^(n−1) + max(2n − 2, ⌈(2^(n−1) − 1)/(n − 1)⌉)` for `n ≥ 5`.
  * The counting in its §3.2 (Lemma 3.5, Theorem C) uses the sums `s(U) + 2w`, the same objects as our double-pair recursion (§6.52).
* **A. Collé**, Fonollosa branch of "Open Discrete Geometry & Spectral Frontier" (mathematics.distributed.systems, updated 29 Nov 2026).
  * Proves `N_min(n) ≥ 2^(n−1) + (9/16)2^(n−2) / (1 + √(2(n−2) log(4(n−2))))`, using Bollobás plus a Hoeffding tail on the hypercube.
  * Reports a Lean proof.
  * The page marks priority as not established.
* **Yi Yu**, *Fonollosa's minimum-modulus conjecture … n − 1 binary progression terms with arbitrary step*, Zenodo, 2 Dec 2026, doi:10.5281/zenodo.24752411.
  * If a valid `n`-set contains `n − 1` residues `b + d·2^j` (`0 ≤ j ≤ n − 2`), then `N ≥ 2^n − 2^⌊log₂ n⌋`.
  * If moreover `N ≤ 2^n − 4`, the set is a binary affine progression.
  * The page labels it AI-reviewed, not formalized and not peer reviewed.
  * It assumes a valid set, so it does not apply directly to our (DU) prefixes.
* **M. Inal**, *The exact minimum order for unique multiset sums in finite abelian groups* (OSF preprint, 2026). It shows the minimum is `2^(n−1)` over all finite abelian groups, and it is formalized in `jarfo/min-modulus` (`AbelianMin.lean`). The README there still lists Conjecture 1 as open (CP-certified for `n ≤ 7`).
* **Gómez, Gutierrez, Ibeas**, *Cayley digraphs of finite abelian groups and monomial ideals*, SIAM J. Discrete Math. (2007), doi:10.1137/050646056.
  It gives a dictionary between Cayley balls and standard monomials, including average distance.
* ChatGPT also listed work on iterated sumsets, additive dimension and the modular Erdős distinct-subset-sum problem.
  * Cambie et al. classify near-perfect tilings mod `2^r + 1`, `2^r + 3`. They do not apply here, because subset sums cover only about `1/8` of `Z/M`.
  * I have not checked these entries.

*Comparison.* Our unconditional bound `N_min(n) ≥ (23/16)·2^(n−1)` (paper, Zenodo doi:10.5281/zenodo.24926640) is
`2^(n−1) + (7/16)·2^(n−1)`, which is larger than the Collé bound for every `n ≥ 5` and than the Sitjar bound for every `n ≥ 6` (at `n = 5`: 23 against 24; `N_min(5) = 28` is known).

**Lemma SD (single double, after Sitjar's Lemma 3.5) [proved; checked].** Let `B = s(2^W)`. For a subset `Q ⊆ W` let
`K_Q = {w : s(S_w) + 2w = s(Q)` for some `S_w ⊆ W \ {w}}`. Under (DU):
* each `(w, Q)` has at most one `S_w`, by distinct subset sums;
* `w ∉ Q`: otherwise cancel one copy of `w`;
* `S_w ⊄ Q`: otherwise `2w` is a subset sum;
* `|Q| ≤ |S_w|`: otherwise `σ = s(W \ Q) + s(S_w) + 2w` is a second representation of length `≤ r + 1`;
* if `v ∈ S_w ∩ K_Q`, then `|S_w| ≥ |S_v| + 2`. So the `w` with the smallest `|S_w|` has `S_w ∩ K_Q = ∅` and `S_w \ Q ≠ ∅`.

The conclusion is **(SD1)** `|K_Q| ≤ max(0, r − |Q| − 1)`. Counting double representations of length `≤ j` that leave `B` gives

**(SD2)** `|P_j| ≥ Σ_{i ≤ j} C(r, i) + ⌈(1/r) Σ_{i ≤ j−2} C(r, i)⌉` for `2 ≤ j ≤ r + 1`.

The counting identity behind it is `r·C(r − 1, i) − (r − i − 1)C(r, i) = C(r, i)`.

`r16_sd.c` checks every claim on all prefixes, with 0 violations:

| `n` | prefixes | double representations landing in `B` | SD1 violations | SD1 equality cases | SD2 violations | mean `\|P_j\|`/SD2 at middle `j` |
|---|---:|---:|---:|---:|---:|---:|
| 7 | 3,568 | 1,984 | 0 | 1,208 | 0 | 2.47 |
| 8 | 160,346 | 266,434 | 0 | 75,432 | 0 | 3.94 |
| 9 | 4,607,988 | 20,555,602 | 0 | 2,660,872 | 0 | 3.54 |

* SD1 is often sharp.
* SD2 is far from what PH needs: the middle balls must be about `4 · 2^r`.
* ChatGPT notes that exits from `B` need not save distance. In BN4 at `n = 8`, `4 + 2·14 = 32 ∉ B`, yet `32 = 30 + 1 + 1` also has length 3.
  So exit counts (Sitjar, Collé) must be weighted by the distance saved before they bear on PS-C.

**Theorem BTM (binary tail, mean) [proved; checked].**
* Let `W_k = S ∪ {2^j − 2 : K + 1 ≤ j ≤ k}` with `|S| = K − 2`, so `r = k − 2` and `M_k = 2^(k+1) − 1`.
* Let `d_k(z)` be the integer distance: the least `Σ a_w + |t|` with `z = Σ a_w w + t`, `a_w ≥ 0`, `t ∈ Z`.
* Let `T_k = Σ_{z=0}^{M_k−1} d_k(z)` and `J_k = (k + 1)M_k − 2T_k − 2`.

Claims:
* **BTM1:** `Σ_j m_j ≥ J_k`. Proof: PM (§6.54) and `d_L ≤ D ≤ d_k`.
* **BTM2:** `J_k ≥ 2J_{k−1} + k − 11 + 2d_{k−1}(2^k − 2)`. Proof: split `[0, M_k − 1]` with `b = 2^k − 2 = M_{k−1} − 1` into three parts:
  * `[0, b − 1]`, with the old distances;
  * `[b, 2b]`, with the old distance of `z − b` plus 1;
  * `2b + 1, 2b + 2`, with 3 and 4 terms.
  This gives `T_k ≤ 2T_{k−1} − d_{k−1}(b) + M_{k−1} + 7`. I redid the algebra by hand.
* **BTM3:** since `d_{k−1}(b) ≥ 1`, `J_k ≥ 2J_{k−1}` for `k ≥ 9`. So `J_K > 0` for some `K ≥ 8` gives `Σ_j m_j ≥ 2^(k−K) J_K > 0` for all later `k`.

`r16_btm.py` checks BTM2 for `k = 9, 10, 11` and BTM1 for `k = 9, 10` on the 49 cores below. There are 0 violations.

**Theorem BT2 (two-point low cores) [proved with a finite computer certificate; certificate recomputed].**
* Let `W = {a, b} ∪ {2^j − 2 : 5 ≤ j ≤ n − 2}` with `2 ≤ a < b ≤ 29`; there are 378 cores.
* Integer (DU) and integer "one AP" are necessary for every `n ≥ 10`:
  * an integer relation survives mod every `M`;
  * (DU) is hereditary under adding the tail.
* At `k = 8` (`n = 10`), exactly 49 cores pass both tests.
* Of these, only `{6, 14}` (the binary family) has `J_8 ≤ 0`, with `J_8 = −21`. The other 48 have `J_8 ≥ 27`. For example:
  * `{4, 10}` (`W′`): 27;
  * `{4, 14}` (BN4): 31;
  * `{5, 8}`: 59;
  * `{4, 11}`, `{6, 9}`: 95;
  * `{5, 14}`, `{11, 14}`: 99;
  * `{4, 16}`: 101.
* Hence for `n ≥ 10` every one-AP (DU) member of this family other than the binary one has
  `Σ_j m_j ≥ 27 · 2^(n−10) > 0`. Equivalently, `2Δ ≥ Ξ − 3M + 2 + 27 · 2^(n−10)`. So PH holds on the whole family.
* The modular survivors (`r12_chk.c`, `r16_modtab.py`) number 56, 45, 39, 36, 36 for `n = 8` to `12`, and all have `p₂ = 0`.
* The ones with `Σ_j m_j ≤ 0` are:
  * `n = 8`: `{4, 10}`, `{4, 14}` (sum −3 each) and `{6, 14}` (−9);
  * `n = 9` to `12`: only `{6, 14}`.
  This matches ChatGPT's table.

**Δ splits into a repeat part and a truncation part [checked].**
* `Δ = Δ_repeat + Δ_trunc`, with `Δ_repeat = Σ (D₀ − D)` and `Δ_trunc = Σ (D − L)₊` (ChatGPT's red-team point).
* `Δ_trunc > 0` exactly when `H_{r+2} ≠ ∅`:
  * `n = 8`: 132 prefixes, 4 of them with `p₂ = 0`, maximum 2;
  * `n = 9`: 60 prefixes, 2 with `p₂ = 0`, maximum 1.
* So in the statistics of §6.54, `Δ` is essentially all repeat saving.

**Monomial-ideal form [proved].**
* Map `R = Q[X₊, X₋, X_1, …, X_r]` to the group algebra of `Z/M`. Let `J` be the initial ideal of the kernel under a degree-compatible order.
* Standard monomials then correspond to residues, with degree equal to `D`. So `|P_j|` is the number of standard monomials of degree `≤ j`.
* Under (DU), every squarefree monomial `∏_{i∈U} X_i` is standard. Any other representation of `s(U)` of length `≤ |U|` would extend, with `W \ U`, to a second representation of `σ` of length `≤ r`.
* `X₊X₋ ∈ J`.
* ChatGPT reports that down-closed monomial sets with these properties alone can fail PH, so the cyclic lattice ideal must be used. I have not checked this.

**Conjecture PS-Stability (ChatGPT).** There is a constant `c` such that for large `n`, every one-AP (DU) prefix with `p₂ = 0` and
`Σ_j m_j ≤ 0` is, after normalisation, a binary tail `{2^j − 2}` except for at most `c` elements. With BTM this would reduce PS-C to finitely many cores.

**Theorem BT3 (three-point low cores) [proved with a finite computer certificate; mine, using ChatGPT's BTM].**
* Let `W = {a, b, c} ∪ {2^j − 2 : 6 ≤ j ≤ n − 2}` with `2 ≤ a < b < c ≤ 61`. There are 34,220 cores, and BT2 is the subfamily `c = 30`.
* At `k = 8` (`n = 10`), 486 cores pass integer (DU) and integer one AP (`r16_bt3.py`):
  * 415 have `J_8 > 0`, with minimum 1;
  * the binary core `{6, 14, 30}` has `J_8 = −21`;
  * the other 70 have `J_8 ≤ 0`, the worst being `{44, 47, 52}` with `J_8 = −431`. All 70 have `J_9 > 0`, with minimum 12.
* For the binary core, `J_K` is negative for every `K ≤ 12` (−21, −22, …, −25).
* The 70 late cores need `n = 10` checked directly (`r16_bt3_gap.py`). There, 27 are modular one-AP (DU) prefixes, and all 27 have `Σ_j m_j > 0`.

Hence, for every `n ≥ 10`, every one-AP (DU) prefix of this form other than the binary family has `Σ_j m_j > 0`. In particular PH holds and `P_{r+2} = Z/M`.

*Remark.* Integer distances ignore wrap-around, so `J` undercounts when the core sits near the first tail element 62. That is why some cores need one more doubling.

### 6.56 Round 16 (ChatGPT): a counterexample to PS-C at n = 10; the signed doubling graph; high defects (2026-12-07)

ChatGPT answered round 16 (identified by its `utm_source=chatgpt.com` links). I reran every number below and checked the
proofs by hand. Scripts:
* `r17_ce.py`: the counterexample, the negative-core family and the `d = 144` chain;
* `r17_sgpath.c`: all prefixes that form one signed doubling path;
* `r17_sg.c`: doubling-graph statistics and Lemmas SI, SC, SP on all data;
* `r17_cr.py`: the carry-range formula;
* `r17_hd.py`: BJ, HD2 and single-point replacements;
* `r17_mbtm.c`: Lemma MBTM on all data.

**PS-C fails at `n = 10` [computer; checked].**
* `W = {30, 62, 126, 254, 503, 506} = {−8, −5} ∪ {30, 62, 126, 254}` mod 511 (mirror `{5, 8, 257, 385, 449, 481}`) is a one-AP (DU) prefix with `p₂ = 0`.
* Ball sizes are `(1, 9, 44, 124, 244, 376, 469, 505, 511)`.
* Margins are `(3, 2, −11, −23, −11, 2, 3)`. So `max m_j = 3` (PH holds) but `Σ m_j = −35`.
* `Ξ = 3320`, `2Δ = 1754`, `Δ_trunc = 0`, consistent with PS.
* It has 0 legal last points, so DU-E is not affected.
* The same family appears at `n = 9`: `{30, 62, 126, 247, 250}` (sum −20). Its mirror `{5, 8, 129, 193, 225}` is ChatGPT's round-14 example.
* So the `n ≥ 10` form of PS-C proposed in round 15 is false. What survives is an asymptotic form, or a form with finitely many exceptions.

**Theorem NC (negative core) [proved; checked].**
* Let `W_N = R ∪ {2^j − 2 : J ≤ j ≤ N − 1}` with a fixed integer core `R`, `|R| = J − 3`. Then `σ ≡ −2N + κ` with
  `κ = s(R) − 2^J + 2J + 1`.
* If `R` contains `−a` with `a > 2`, then writing `2N − κ = am + t` with `|t| ≤ a/2` gives `σ ≡ m(−a) − t`.
  This has length about `2N/a < N − 2 = r + 1`, so (DU) fails for all large `N`.
* For `R = {−8, −5}`, `J = 5`: `σ ≡ −(2N + 34)`.
  * `N = 10`: `−54 = 6(−8) + (−5) − 1` has length 8 `= N − 2`.
  * `N = 11, 12, 13`: use `7(−8)`, `7(−8) − 1 − 1` and `7(−8) + (−5) + 1`.
  * After that, add one `−8` for every 4 added to `N`.
  * So (DU) fails for all `n ≥ 11`. The computer agrees: (DU) holds for `n = 8, 9, 10` (sums −13, −20, −35) and fails for `n = 11` to `16`.

**The signed doubling graph.** Draw an edge `u → v` on `W` when `v = 2u + 2ε`, `ε = ±1`.

*Exhaustive search over signed doubling paths [computer; reproduced].* Count the one-AP (DU) prefixes with `p₂ = 0` whose `r` elements form one path:

| `n` | such prefixes | with `Σ m_j ≤ 0` |
|---|---:|---|
| 8 | 208 | 10 |
| 9 | 344 | 8 (exactly the 8 non-positive `p₂ = 0` prefixes of the full `n = 9` data) |
| 10 | 344 | 4: the binary family, the counterexample, and their mirrors |
| 11 | 260 | 2: the binary family and its mirror |
| 12 | 138 | 2: the binary family and its mirror |
| 13 | 92 | 2: the binary family and its mirror (new run; ChatGPT did not finish `n = 13`) |
| 14 | 70 | 2: the binary family and its mirror (new run, 16 CPU-min) |

**Lemma SI [proved; checked].** If `p₂ = 0`, every vertex has in-degree `≤ 1`.
* Two edges into `v` with the same sign give `2u = 2u′`, and `M` is odd.
* Opposite signs give `u′ = u + 2`, a parallel pair.
* The out-degree can be 2: `{8, 14, 18, 44}` mod 127 has `8 → 14` and `8 → 18`.

**Lemma SC [proved; checked].** A directed cycle of length `ℓ` has `s(cycle) = −2 Σ ε_i`. Then `σ` has a representation using `±1`
instead of the cycle, so (DU) forces `2|Σ ε_i| ≥ ℓ + 2`.

**Lemma SP [proved; checked].** A directed path `w_0, …, w_{ℓ−1}` with sign sum `S` has `s(path) = 2w_{ℓ−1} − w_0 − 2S`. So (DU) forces `D(−w_0 − 2S) ≥ ℓ`.

`r17_sg.c` checks SI, SC and SP on every one-AP (DU) prefix (`n = 7, 8, 9`), with 0 violations:

| `n` | directed paths tested (SP) | cycle traversals tested (SC) |
|---|---:|---:|
| 7 | 1,232 | 84 |
| 8 | 50,664 | 0 |
| 9 | 1,416,728 | 34,100 |

*Doubling-graph statistics [computer].* These cover the prefixes with `p₂ = 0` and `Σ m_j ≤ 0`.
* `n = 9`: all 8 have `|E| = 4 = r − 1` and a spanning path.
* `n = 8`: the 28 such prefixes have `(|E|, longest path)` equal to
  * `(0, 1)` for 2;
  * `(1, 2)` for 4;
  * `(2, 2)` for 6;
  * `(2, 3)` for 6;
  * `(3, 4)` for 10.

  So 18 of them have `|E| < r − 1`, and SG-Path fails at `n = 8`.
* Among prefixes with `Σ m_j > 0` at `n = 9`, 336 also have a spanning path; spanning paths alone do not force a negative sum.

**Conjecture SG-Path (ChatGPT).** For `n ≥ 9`, every one-AP (DU) prefix with `p₂ = 0` and `Σ m_j ≤ 0` has a spanning directed path in its signed doubling graph.
* It holds on the full `n = 9` data.
* For `n ≥ 10` only path-shaped prefixes have been searched.

**Carry range (CR) [proved; checked].** Let `R_ℓ(h) = {wt(a + h) − wt(a) : 0 ≤ a < 2^ℓ − h}`. Then
`R_ℓ(h) = [wt(h) − (v − u)₊, wt(h)]`, where `u` is the lowest 1-bit of `h` and `v` is the highest 0-bit of `h` below `ℓ`. `r17_cr.py` confirms this for all 8,178 pairs with `ℓ ≤ 12`.

**Step bound [proved].**
* Take a same-sign chain `w_i = d·2^i − 2`, `i < ℓ`, inside a (DU) prefix. If `q = ord_M(d) < 2^(ℓ−1)`, then `0 ∈ R_ℓ(q)`.
* That gives two equal-rank subsets of the chain with equal sums. So `ord_M(d) ≥ 2^(ℓ−1)`, and `gcd(d, M) < 2^(c+1)` when `ℓ ≥ N − c`.
* A full chain does not force `d` to be a power of 2. For example, `d = 144`, `W = {7, 63, 128, 142, 258, 286}` mod 511 is a one-AP (DU) prefix with `p₂ = 0` and `Σ m_j = 247`.

**Lemma BJ [proved; checked].** For the binary core `B_k = {2^j − 2 : 3 ≤ j ≤ k}`, `J_k(B_k) ≥ −k − 13`.
* The proof improves BTM2 at five positions, saving 7, which gives `J_k ≥ 2J_{k−1} + k + 11`.
* Computer: `J_k(B_k) = −k − 13` exactly for `4 ≤ k ≤ 12`, so the bound is sharp.

**Theorem HD2 (high +2 defect) [proved; checked].** Replace `2^ℓ − 2` by `2^ℓ` in the binary family, for any `3 ≤ ℓ ≤ N − 2`.
* (DU) holds. The proof uses the weight lemma with `b` copies of `2^ℓ`, `b ≤ 2e + 1`, and three cases `w = 2`; `w = 3, e = 0`; `w = 3, e = 1`. I checked the cases.
* There is one AP and `p₂ = 0`.
* Each nonempty subset `U` of the old family avoiding 6 has `d_old(s(U) − 4) ≥ h + 2` (HS). But `2^ℓ + s(U) − 4 = 2a + s(U)` with `a = 2^(ℓ−1) − 2`.
  So there are `2^(ℓ−4) − 1` distinct savings, and with BJ, `J_ℓ ≥ 2^(ℓ−3) − ℓ − 27 > 0` for `ℓ ≥ 9`.
* The cases `ℓ ≤ 8` at `k = 8` have `J_8 = 125, 183, 183, 183, 193, 93`. I reproduced these.
* Computer, `n = 8` to `14`, every `ℓ`: all are one-AP (DU) prefixes with `p₂ = 0`.
  For `n ≤ 13`, `Σ m_j > 0` already from `n = 8`. For example, `n = 13` gives `1256` and `1880` (×7).

**Theorem HD (bounded high defect) [proof outline; read, not fully checked].** Replace `2^ℓ − 2` by `2^ℓ − 2 + δ` with `δ` fixed and `ℓ` large.
* If `δ ∈ {−3, −2, −1}` or `δ = −2^s` with `s ≥ 3`, (DU) or one-AP fails.
* Otherwise `J_ℓ ≥ 2^(ℓ−2−s) − ℓ − O_δ(1) > 0`.

The `O_δ(1)` bookkeeping is only sketched.

*Single-point replacements, `|δ| ≤ 12` [computer].* Counts of one-AP (DU) prefixes with `p₂ = 0`, with the minimum sum:

| `n` | mine | ChatGPT's | minimum `Σ m_j` |
|---|---:|---:|---:|
| 8 | 22 | 20 | −3 (BN4) |
| 9 | 19 | 18 | 12 |
| 10 | 19 | 19 | 43 |
| 11 | 21 | 21 | 106 |

* The minima agree.
* The counts at `n = 8, 9` differ by 2 and 1. I have not traced this. My count dedupes sets and allows any position, including the top one.
* At `n = 8, 9` the survivors include `6 → −6, −5`, which are negative cores and vanish for larger `n`, as NC predicts.

**Lemma MBTM (modular BTM) [proved; checked].**
* For `W ⊆ Z/m`, `m = 2^k − 1`, let `t_z` be the wrap count of a shortest representation of `z`, and `e(t) = |t| + 2[|t| = 1]`.
* Then `J^mod_k(W ∪ {m − 1}) ≥ 2J^mod_{k−1}(W) + k − 1 − 2 Σ_z e(t_z)`, where `J^mod = (k + 1)M − 2 Σ D − 2` (untruncated).
* `r17_mbtm.c` uses BFS shortest words and tests this on every one-AP (DU) prefix (`n = 7, 8, 9`, about 4.77 million sets). There are 0 violations, and the minimum slack is 16.
* For BN4 at `k = 9` my BFS choice gives `Σ e = 12` (ChatGPT's choice gave 18), so the bound is 70 against the true 106.

**Red-team fixes.**
* `r16_btm.py` now asserts that every distance is `≤ 61`, which proves the BFS window `[0, M + 60]` is large enough. It passes on BT2 and BT3.
* `r16_btm.py`'s script part now sits under `if __name__ == "__main__"`.
* `r16_bt3_gap.py` now calls `./chk` with `check=True` and asserts its output format.
* `r16_sd.c` now also checks step 3 of Lemma SD (`v ∈ S_w ∩ K_Q ⇒ |S_w| ≥ |S_v| + 2`):
  * `n = 8`: 1,932 pairs;
  * `n = 9`: 252,252 pairs;
  * 0 violations.
  The statement in §6.55 that it checks every step was premature before this fix.
* ChatGPT independently recomputed every BT3 number (486, 415, 1, 70, 12, 27) with a bitset DP. It also reports a maximum integer distance of 22 in BT3.

**Conjecture PS-Local Stability (ChatGPT).** There are constants `J, B, N₀` such that for `N ≥ N₀`, every one-AP (DU) prefix with `p₂ = 0` and `Σ m_j ≤ 0` has, up to `W ↦ −W`, the form `R ∪ {2^j − 2 : J ≤ j ≤ N − 1}` with `R ⊆ [−B, B]`.
* NC removes negative cores.
* BTM, BT2 and BT3 handle positive cores once a positive certificate exists.
* HD handles isolated high defects.

### 6.57 Round 17 (ChatGPT): an exact sieve for signed doubling paths; same-sign paths classified (2026-12-08)

ChatGPT answered round 17 (identified by its `utm_source=chatgpt.com` links). The main new result closes the same-sign branch of the path classification. Scripts:
* `r18_sgpath.c`: a rewrite of `r17_sgpath.c` with three additions:
  * the comparator fix;
  * a distinct-subset-sum prefilter;
  * counts of `(w₀, ε)` pairs, `m₁` and `|H_{r+1}|`.
  `SAME=1` restricts it to constant signs.
* `r18_cert.py`: the SC4 certificate, the step-90 example and the minimal wrap cost.

**Red team: a real bug in `r17_sgpath.c` (ChatGPT).**
* The bug: `qsort(…, (int(*)(const void*, const void*)) memcmp)` passes a two-argument comparator to `memcmp`, which takes three. That is undefined behaviour.
* Fixed with an explicit lexicographic comparator on the first `r` entries.
* The fixed program gives the same counts for `n = 8` to `11`. The new `r18_sgpath.c` reproduces every count of §6.56.
* ChatGPT's independent C++ sieve also reproduces them.

**Lemma FD (formal doubling uniqueness) [proved; checked].**
* In `Z²` let `v_i = (2^i, c_i)` with `c_{i+1} = 2c_i + 2ε_i`, together with `±(0, 1)`.
* Then `Σ v_i` has no other representation of length `≤ r + 1`:
  * the first coordinate forces the binary expansion of `2^r − 1`, or one split `v_i → 2v_{i−1}`;
  * a split shifts the second coordinate by `±2` and leaves no budget to repair it.
* So every (DU) failure of a signed path comes from the reduction mod `M`. Local sign patterns alone cannot be excluded.

**Lemma CI and Theorem RS (root sieve) [proved; the counts confirm exactness].**
* Fix the signs and write `w_i = 2^i x + c_i`.
* Fix the binary index `h = Σ a_i 2^i` of a competitor. Its least length is `a₀(h) = wt(h mod 2^(r−1)) + ⌊h / 2^(r−1)⌋`.
* The second coordinates reachable within length `r + 1` form one integer interval `C_h + [−R_h − A_h, R_h + B_h]`, with `R_h = r + 1 − a₀(h)`.
  `A_h`, `B_h` come from a tree knapsack over splits.
* Hence (DU) holds iff `x` avoids the congruences `(2^r − 1 − h)x ≡ C_h − C + t (mod M)` over that range, for `h ≠ 2^r − 1`.

The count of `(w₀, ε)` pairs with distinct elements outside `{−1, 0, 1}` that satisfy (DU) is the same by brute force (`r18_sgpath.c`, sequential Lemma SB) and by ChatGPT's sieve:

| `n` | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| pairs | 248 | 426 | 424 | 380 | 202 | 150 | 108 | 100 |
| one-AP, `p₂ = 0` prefixes | 208 | 344 | 344 | 260 | 138 | 92 | 70 | 52 |

ChatGPT extends the classification with its sieve:
* `n = 14`: 70 prefixes;
* `n = 15`: 52;
* `n = 16`: 40;
* `n = 17`: 34.

In each case the only prefixes with `Σ m_j ≤ 0`, or with `max m_j ≤ 0`, are the binary family and its mirror. My brute-force runs for `n = 14` (11 min) and `n = 15` (83 min) agree: 108 and 100 pairs, 70 and 52 prefixes.

**Same-sign chains.** Normalise to `W = {d·2^i − 2 : 0 ≤ i < r}`.
* **SI-C / SI-L [proved].** These are the same-sign form of RS: for `h ≥ r + 1` with `a₀(h) ≤ r + 1`, (DU) forces `(2^r − 1 − h)d ∉ [−2, 3(r − a₀(h)) + 1] (mod M)`.
* **A non-unit step exists for small `n` [checked].** `{92, 182, 362, 419, 647, 722, 836}` mod 1023:
  * it is the chain `w_{i+1} = 2w_i − 2`, with `d = 90` and `gcd(90, 1023) = 3`;
  * it is a one-AP (DU) prefix with `p₂ = 0`.
* **Theorem SU [proved; read].** For `r ≥ 17` a full same-sign chain satisfying (DU) has `gcd(d, M) = 1`. The two cases are:
  * `g ≥ 9`: `h = Q − 1 − M/g`;
  * `g = 3, 5, 7`: `h = Q − 1 + M/g` and the periodic binary expansion of `M/g`.
* **Theorem IR [proved; read].** For `r ≥ 32`, `min(±d⁻¹ mod M) = t·2^(r−14)` with `2^14 ≤ t < 2^16`.
* **Theorem SC4 [proved with a finite certificate; certificate rerun].**
  * Test all `98,304` pairs `(s, t)` against SI-L with `z ∈ {−2, −1, 1, …, 13}`.
  * Exactly `(1, 16384), (1, 24576), (1, 40960), (1, 49152)` survive.
  * I reran the certificate at `r = 32, 33, 40` with identical survivors. That is consistent with ChatGPT's argument that the residues `h` have `r`-independent shape.
  * So for `r ≥ 32` the step is `d ∈ {8, 16/3, 16/5, 8/3}` (mod `M`). ChatGPT extends this to `17 ≤ r ≤ 31` by a further finite check, which I have not rerun.
* **The three non-binary steps pass PH [ChatGPT's weighted certificates; not rerun].**
  * Multiplying by a unit gives fixed cores with tails `2^j − 6` or `2^j − 10`.
  * A weighted-tail version of BTM (WBT) has base values `J_8 = 117, 93` and `J_9 = 232`.
  * A coverage argument gives `|H_{r+1}| ≤ 3`, so `m₁ ≥ r`.

*Same-sign enumeration [computer; reproduced].* `SAME=1 ./r18_sgpath n` gives these counts of one-AP (DU) prefixes with `p₂ = 0`:

| `n` | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|
| prefixes | 12 | 10 | 2 | 10 | 4 | 8 | 2 |

These agree with ChatGPT's table, which continues to `n = 20`.
* In each case only the binary family and its mirror have `Σ m_j ≤ 0`, `max m_j ≤ 0` or `m₁ ≤ 0`.
* At `n = 15, 16` every non-binary chain has a step from SC4. They appear only when the denominator is invertible:
  * `3 | M` iff `N` is even;
  * `5 | M` iff `4 | N`.
* At `n = 14` (`r = 10 < 17`) there is one extra pair with `d = 3162`.
* Each non-binary chain has `m₁ ≥ r`.

**Theorem SSP (same-sign paths) [proved with finite certificates; partly reproduced].** For `n ≥ 11`, a full same-sign path that is a one-AP (DU) prefix with `p₂ = 0` has `Σ m_j > 0` and `m₁ > 0`, except for the binary family and its mirror. The proof is enumeration for `n ≤ 20`, then SU, IR, SC4 and WBT.

**Path-PH1 (ChatGPT's conjecture).** Every one-AP (DU) prefix with `p₂ = 0` that forms a spanning signed doubling path has `m₁ > 0`, i.e. `|H_{r+1}| < r + 3`, except for the binary family and its mirror.

Data from `r18_sgpath.c` on all path-shaped prefixes. The histogram counts prefixes by `|H_{r+1}|`, with the value for BN and its mirror in bold:

| `n` | `m₁ ≤ 0` | smallest `m₁` off BN | histogram of `\|H_{r+1}\|` |
|---|---|---:|---|
| 8 | BN pair only | 1 | 0:56 1:58 2:46 3:24 4:12 5:4 6:6 **8:2** |
| 9 | BN pair only | 2 | 0:238 1:52 2:32 3:10 4:4 6:6 **9:2** |
| 10 | BN pair only | 3 | 0:286 1:24 2:16 3:6 4:8 6:2 **10:2** |
| 11 | BN pair only | 6 | 0:224 1:10 2:12 3:8 4:4 **11:2** |
| 12 | BN pair only | 8 | 0:114 1:6 2:10 3:6 **12:2** |
| 13 | BN pair only | 9 | 0:76 1:4 2:4 3:6 **13:2** |
| 14 | BN pair only | 10 | 0:54 1:4 2:6 3:4 **14:2** |
| 15 | BN pair only | 11 | 0:44 2:4 3:2 **15:2** |

Off BN, `|H_{r+1}|` stays at most 6, and at most 3 from `n = 12`. So the binary family is isolated by the outer shell alone.

**Theorem WC (wrap cost) [proved; checked].**
* For the mirror of BN, with representatives in `[0, M − 1]`, each subset sum has a unique shortest word with wrap count `|U| − 1`.
* So `E_min ≥ (r − 2)2^(r−1) + 1`. No polynomial bound holds for the minimal wrap cost in MBTM with this embedding.
* I recomputed ChatGPT's table of exact `E_min` (shortest-path DAG with all wrap counts):

| `n` | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|
| BN | 6 | 6 | 6 | 6 | 6 |
| BN4 | 12 | 12 | 12 | 12 | 12 |
| BN mirror | 282 | 646 | 1,468 | 3,324 | 7,494 |

**Related work.** ChatGPT reports that Yi Yu's preprint is now listed on aiXiv, still under the hypothesis of a valid set with `n − 1` affine doubling terms.

**What is left on the path route.**
* Mixed-sign paths: prove Path-PH1, or at least `Σ m_j > 0`, off BN.
* SG-Path: show that a non-positive sum forces a spanning path.

**The pigeonhole filter is the `j = 1` filter (follow-up computation, mine) [computer].**
* On every one-AP (DU) prefix with `y = 1`, whenever some split `j` has `m_j > 0`, the split `j = 1` already has `m₁ > 0`. This holds at `n = 7` (3,568 prefixes), `n = 8` (160,346) and `n = 9` (4,607,988); see `r18_m1.c`.
* §6.53 listed the split with the largest margin, which sits in the middle. The smallest working split is always `j = 1`.
* Since `m₁ = r + 3 − |H_{r+1}|`, PH0 is equivalent, on all this data, to a statement about the outermost shell: `|H_{r+1}| ≤ r + 2`.

Distribution of `|H_{r+1}|` (number of residues at distance `≥ r + 2`):

| `n` | `p₂ = 0` | `p₂ ≥ 1` |
|---|---|---|
| 8 | 0:71130 1:29658 2:9334 3:2300 4:534 5:94 6:34 7:2 8:2 | 0:13312 … 13:4 (max 13) |
| 9 | 0:2658642 1:110344 2:11668 3:1160 4:234 5:18 6:8 9:2 | 0:1522984 … 11:2 (max 11) |

* At `n = 9`, `p₂ = 0`, the binary family and its mirror have `|H_{r+1}| = 9 = r + 4`. Every other prefix has `|H_{r+1}| ≤ 6 = r + 1`.
* At `n = 8` the exceptions are:
  * the binary pair, with `|H_{r+1}| = 8`;
  * `±{14, 31, 65, 69}`, with `7 = r + 3`, so `m₁ = 0`.

**Conjecture SH (outer shell).** For `n ≥ 9`, every one-AP (DU) prefix with `y = 1` and `p₂ = 0` other than the binary family and its mirror has `|H_{r+1}| ≤ r + 2` (data: `≤ r + 1`).
* By Lemma PH with `j = 1`, SH gives `P_{r+2} = Z/M`, i.e. the `F₀` part of DU-E for `p₂ = 0`.
* It is a statement about the residues at distance exactly `≥ r + 2`, so no middle balls or `Ξ`, `Δ` are involved.

*The outer shell of the binary family [computer, `n = 8` to `11`].* `H_{r+1} = σ + ({2, 3, 4, 5} ∪ {−(w − 3) : w ∈ W})`, exactly `r + 4` residues.
* For example, at `n = 9` it is `σ + {−123, −59, −27, −11, −3, 2, 3, 4, 5}`.
* All of them are at distance `r + 2`, except `σ + 3`, which is at distance `r + 3`.
* For `{14, 31, 65, 69}` (`n = 8`): `H_{r+1} = σ + {−61, −60, −59, −2, 2, 36, 53}`.

### 6.58 Round 18 (ChatGPT): exact outer shells of the binary family; shells of high defects; from a saturated shell to doubling edges (2026-12-08)

ChatGPT answered round 18 (identified by its `utm_source=chatgpt.com` links). It attacked Conjecture SH (§6.57). Scripts:
* `r19_shell.py`: BSH1, BSH2, the integer base cases, the HD2 shells and the non-(DU) examples;
* `r19_shell.c`: DS, SE, M2, DT, SDR and the shell structure of every prefix with `m₁ ≤ 0`, run on all prefixes for `n = 7, 8, 9`.

**Related work (ChatGPT).** Hamidoune's isoperimetric method (Ann. Inst. Fourier 2008; J. Number Theory 1996), with Klopsch–Lev, studies `|X + A| − |X|` through `k`-fragments and atoms. ChatGPT found no result that proves SH.

**Theorem BSH1 (outer shell of the binary family) [proved; checked].** For `n ≥ 8`, `H_{r+1} = σ + ({2, 3, 4, 5} ∪ {3 − w : w ∈ W})`, so `|H_{r+1}| = r + 4 = n`.
Only `σ + 3` is at distance `r + 3`.
* *Upper bound.* An integer induction with `E_k = [0, 2^(k+1) − 2] \ Q_k(k − 1)` splits the range into `[0, b]`, `[b, 2b]` and `2b + 1, 2b + 2`.
  * Base `k = 5`: the gaps are `{23, 39, 47, 52, 53, 54, 55}`. I enumerated them; with `S₅ = 50` they match the formula.
* *Lower bound.* The cyclic binary weight lemma covers both kinds of point.
  * `σ + c` for `c = 2, …, 5`: only `c = 2`, `m = 3` survives, and `M − 3` contains the missing bit `2²`.
  * `σ − w_j + 3`: the inequality `b ≤ 3 wt(b) − 3` forces `b = 3`, so `m = 2^j + 3`, and `M − m` contains `2²`.
* `r19_shell.py` confirms the formula for `8 ≤ n ≤ 15`.

**Theorem BSH2 (second shell of the binary family) [proved; checked].** With `z* = σ + 3`: `H_r = (z* − P₂) ⊔ {σ − 1, σ + 7}`, so `|H_r| = |P₂| + 2 = C(r + 4, 2) + 1`.
* *Upper bound.* The same induction with `e₂(6) = 29`, which I enumerated.
* *The two extra points.*
  * `D(σ − 1) = r + 1` by (DU).
  * `σ + 7` by the weight lemma, which gives `2^w − 1 ≤ 3w − 9`, impossible.
* `r19_shell.py` confirms the exact set equality for `8 ≤ n ≤ 13`, and the sizes 29, 37, 46, 56, 67, 79, 92, 106 for `n = 8, …, 15`.
* This explains the shell difference 2 that the tables of §6.53 showed for the binary family.

**Theorem HDS (shells of the high +2 defects) [proved; checked].** For the HD2 family `T_{N,ℓ}` (§6.56), `|H_{r+1}| ≤ 4` for `n ≥ 8`, and `H_{r+1} = {σ + 3}` for `n ≥ 9`, `ℓ ≥ 4`.
* With `a = 2^(ℓ−1) − 2` and `b = 2^ℓ`, the relation `2a = b − 4` fills `σ − w + 3` (`w ≠ 6`), `σ + 4` and `σ + 5`.
* The next tail element `c = 2b − 2` gives `2b = c + 2`, which fills three more.
* `σ + 3` stays in the shell by the weight lemma (`m ≤ 4w − 6 < 2^w − 1`).

`r19_shell.py`, `n = 8` to `14`, every `ℓ`:
* `ℓ = 3` gives `{σ − 4, σ − 3, σ + 3}`;
* `ℓ ≥ 4` gives `{σ + 3}`;
* except at `n = 8`, where `ℓ = 4, 5` give 2 points.

ChatGPT proved the upper bound 3 for `ℓ = 3`, but not that it is attained for every `n`.

So the whole row `σ − w + 3` of the binary shell disappears after a single +2 defect.

**Lemma DS (difference structure) [proved; checked].** Assume `p₂ = 0` and let `A = P₁ = {0, ±1} ∪ W`. Since the only collision of 2-sums is `−1 + 1 = 0 + 0`, `|A ∩ (A + t)|` is 2 for `t = ±1`, 1 for other `t ∈ A − A`, and 0 otherwise.

**Lemma SE (shell expansion) [proved; checked].** For `T ⊆ H_{r+1}`,
`|T − P₁| ≥ s|T| − C(|T|, 2) + u(T) − c(T)`, where:
* `s = r + 3`;
* `u` counts pairs in `T` whose difference is not in `A − A`;
* `c` counts maximal runs of length `≥ 2`.

Proof: exact inclusion–exclusion, `|∪| = Σ|A_i| − Σ|A_i ∩ A_j| + Σ_x C(m_x − 1, 2)`, where each consecutive triple contributes its centre. I checked the argument.

**Bound M2 [proved; checked].** If `m₁ ≤ 0`, then any `T ⊆ H_{r+1}` with `|T| = s` gives `m₂ = |P₂| − |H_r| ≤ c(T) − u(T) − 1`.
* So when one run dominates the shell, `j = 2` cannot rescue `j = 1`.
* If `|H_{r+1}| ≥ 2s − 3`, then `m₂ ≤ 0`.

**ChatGPT: the equivalence "PH ⇔ j = 1" needs (DU) [checked].** Two one-AP sets with `p₂ = 0` that fail (DU) have `m₁ = 0` but `max m_j = 1`:
* `{77, 81, 86, 120}` mod 127, with margins `(0, −3, 1, −3, 0)`;
* `{28, 58, 84, 101, 242}` mod 255, with margins `(0, −10, 1, 1, −10, 0)` and `σ = 3`.

**Lemma DT (doubling targets) [proved; checked].** Under (DU), one AP and `p₂ = 0`, `w − 2 ∈ P₂` iff one of these holds:
* `w = 4`;
* `w = v + 3` for some `v ∈ W`;
* `w = 2v + 2` for some `v ∈ W`.

The other cases break down as follows:
* two distinct elements give `σ` with `w` doubled, of length `r + 1`;
* `v + 1` breaks the rank gap;
* `v + 2` is a parallel pair;
* `2` and `3` create APs.

At most one pair `(v, v + 3)` exists.

**Theorem SDR (shell to doubling rigidity) [proved; checked].** Suppose `z ∈ H_{r+2}`, `z + 2 ∈ H_{r+1}` and `|H_r| − |P₂| ≤ C`.
* Then `E₊ ≥ r − C − 2`, where `E₊` counts edges `v → 2v + 2`.
* The proof uses `(z + 2) − P₁ ⊆ H_r` and `z − P₂ ⊆ H_r`.
* Symmetrically, `z − 2 ∈ H_{r+1}` gives `E₋ ≥ r − C − 2`.
* Since every in-degree is `≤ 1` (SI), having both extra points forces `r ≤ 2C + 4`.
* The binary family has `C = 2`, so the bound is `E₊ ≥ r − 4`; the true value is `E₊ = r − 1`.

`r19_shell.c` checks DS, SE (with `T = H_{r+1}` and with its first `s` points), M2, DT and SDR on every one-AP (DU) prefix with `p₂ = 0`:

| `n` | prefixes with `p₂ = 0` | violations |
|---|---:|---:|
| 7 | 2,706 | 0 |
| 8 | 113,088 | 0 |
| 9 | 2,782,076 | 0 |

SDR is tested only twice per `n` (on the binary pair), because no other prefix with `p₂ = 0` has a hole with an extra shell point at distance 2.

**Shell structure of every prefix with `m₁ ≤ 0` [computer].**
* With `p₂ = 0`:
  * `n = 9`: only the binary pair. Each has `|H_{r+1}| = 9`, `C = 2`, one hole, `H_{r+1} = (z − P₁) ⊔ {z + 2}` (resp. `z − 2`), and `E₊ = 4` (resp. `E₋ = 4`).
  * `n = 8`, binary pair: the same pattern.
  * `n = 8`, `±{14, 31, 65, 69}`: `|H_{r+1}| = 7 = s`, `C = 1`, `E± = 0`. The shell is exactly the shadow `z − P₁` of its single hole, with no extra point.
* With `p₂ ≥ 1` (516 at `n = 8`, 120 at `n = 9`; the 520 and 122 above are the totals), most have no hole at all.
  * `n = 8`, most common: `|H_{r+1}| = 7`, `C = 4`, 0 holes (118 prefixes).
  * `n = 9`, most common: `|H_{r+1}| = 8`, `C = 2`, 1 hole whose shadow is the whole shell (14 prefixes).
  * So "a large shell contains a hole" fails once parallel pairs are allowed. Those prefixes are handled by `F₁` anyway (§6.52).

**Conjecture SC-Shell (ChatGPT).** For large `n`, a one-AP (DU) prefix with `p₂ = 0` and `|H_{r+1}| ≥ r + 3` has a hole `z` with:
* `H_{r+1} = (z − P₁) ⊔ {z + 2}` (or the mirror);
* `|H_r| − |P₂| ≤ 2`.

With SDR this gives `E₊ ≥ r − 4`, a near-spanning family of same-sign edges. Section 6.57 then applies to same-sign chains.

**Directed search (ChatGPT, not rerun).** Starting from BN and BN4, ChatGPT ran a beam search over single swaps at `n = 10` to `13` that maximises `|H_{r+1}|`:
* it visited 4,819 prefixes;
* off BN the maximum was 5;
* it found no SH counterexample.

The `n = 10` negative-core example (§6.56) has 6 shell points, so the beam does not reach every extreme.

**Red team.**
* `r18_sgpath.c` recognised the binary family by `w₀ = 6, w₁ = 14` only. That also matches, e.g., `{6, 14, 26, 50}` at `n = 8`.
  * Fixed: it now compares every element, and it counts the sets the old test misread: 6, 6, 2 at `n = 8, 9, 10`, and 0 at `n = 11, 12, 13`.
  * The minimum `m₁` off BN is unchanged: 1, 2, 3, 6, 8, 9.
  * The `|H_{r+1}|` histogram now has an overflow bucket.
* ChatGPT independently recomputed the WBT certificates of §6.57:
  * `J = 117, 93, 232` with `C = 37, 37, 73`;
  * maximum integer distance 8.
* `r18_m1.c` and `r18_cert.py` are correct.

### 6.59 Round 19 (ChatGPT): affine carry counting; at most one extra shell point when C ≤ 2; SDR+ and the binary equality; cycles of the doubling graph (2026-12-08)

ChatGPT answered round 19. I checked every finite claim by computer (`experiments/mersenne_rigidity/r20_ac.c`) and the arguments by hand.
Setting as in §6.58: one-AP (DU) prefix, `y = 1`, `p₂ = 0`, `A = P₁ = {0, ±1} ∪ W`, `s = |A| = r + 3`, a hole `z ∈ H_{r+2}`,
`C = |H_r| − |P₂|`, and the extra shell `T_z = H_{r+1} ∖ (z − A)`, `e = |T_z|`. An offset `t` is admissible when `−t ∉ A`; `z + t ∈ T_z` iff `t` is admissible and `z + t ∈ H_{r+1}`.

**Lemma AC (affine carry counting) [proved; checked].** For every admissible `t`,
`d_t = s − 2b_t + λ_t − q_t + 2I_t`, where
* `K_t = #{a ∈ A : a − t ∈ P₂}` and `b_t = s − K_t`;
* `d_t = |B_t|`, `B_t = {u ∈ A : 2u + t ∈ A}` (affine doubling sources);
* `λ_t = #{u ∈ A : u + t ∉ A − A}`, `q_t = #{u ∈ A : u + t = ±1}`, `I_t = [t ∈ A]`.

Proof: count triples `a = u + v + t` in `A³` by `u` (DS: one ordered difference representation, two for `±1`) and by `a` (unique sum representation in `P₂`, three for `0`).
Also `q_t ≤ 1`, since two elements of `A` at distance 2 must be `±1`, forcing `t = 0`.

**AD [proved].** If `z + t ∈ T_z`, then `z + t − A ⊆ H_r`, and `b_t` of these points lie outside `z − P₂`. So `b_t ≤ C` and `d_t ≥ s − 2C − q_t ≥ s − 2C − 1`.
This holds for every extra offset `t`, not only `t = ±2`.

**AI and Theorem AS [proved].**
* AI: `|B_t ∩ B_{t′}| ≤ 2` if `t − t′ = ±1`, and `≤ 1` otherwise (the two targets differ by `t − t′`; DS).
* AS: if `s > 4C + 4`, then `e ≤ 1`.
* **AS2:** if `n ≥ 13` and `C ≤ 2`, then `e ≤ 1`. The extra step: `q_t = 1` forces `t = ±2`. Otherwise `t = ±1 − u` with `u ∈ W`, every target `a ∈ W ∖ {u}` gives `a + u = 2b ± 1` (a DU violation of length `r + 1`), so `d_t ≤ 4 < s − 5`.
  The three cases `(q_t, q_{t′}) = (0,0), (0,1), (1,1)` give `s ≤ 10, 11, 11`.
* I checked the case analysis by hand. It needs only DS, the unique `P₂` representation and the DU exchange.

**ACE and MH [proved; vacuous on the data].**
* ACE: with `d = max(0, s − 2C − 1)`, Cauchy–Schwarz over the multiplicities gives `e(d² − 2s) ≤ s² − 2s`.
* MH: two holes `z ≠ z′` give `e ≥ s − 2`, hence `C ≥ (s − 1 − √(3s))/2`.
* No prefix with `p₂ = 0` at `n = 7, 8, 9` has two holes, so the computer test of MH is empty.

**Lemma AT [proved].** For `n ≥ 13` and `C ≤ 2`, an extra offset with `−t ∈ P₂` must be `t = −2a`, `a ∈ A ∖ {0}`.
A distinct representation `−t = u + v` caps `d_t` at 5 (two elements of `W`: `a + u + v = 2b`, length `r − 1`) or 4 (`u ∈ W`, `v = ±1`).
So the extra offset is `±2`, `−2w` (`w ∈ W`), or lies outside `−P₂`.
At `n = 7` (where `s = 6` is too small for AT), 8 of the 10 extra offsets do have a distinct representation.

**SDR+ and the exact form SDR-E [proved; checked].**
* `α = [4 ∈ W] + #{u ∈ W : u + 3 ∈ W} ≤ 1`, because `4 − 1 = 3` already uses the only difference-3 representation.
* The three DT classes are disjoint, so `#{w ∈ W : w − 2 ∈ P₂} = E₊ + α`.
* **DT+:** `#{a ∈ A : a − 2 ∉ P₂} = r − E₊ − α + β` with `β = [−3 ∉ P₂]`. This is an identity about `A` alone.
* **SDR+:** if `z ∈ H_{r+2}` and `z + 2 ∈ H_{r+1}`, then `E₊ ≥ r − C − α + β ≥ r − C − 1` (one better than SDR).
* **SDR-E:** `E₊ = r − C − α + β + R` with `R = |H_r ∖ ((z − P₂) ∪ (z + 2 − A))|`.
* Binary family: `C = 2`, `α = β = 0`, `R = 1` (the point `z + 4`), so `E₊ = r − 1`.
* Two-sided extras `z ± 2` now force `r ≤ 2C + 2` (was `2C + 4`); with `C ≤ 2` this rules them out for `n ≥ 11`.

**Perfect shadow (`e = 0`) [proved].**
* `H_{r+1} = z − A` forces a unique hole and `D(z) = r + 3`.
* With `x = z − σ`: `C ≥ [x − 1 ∉ P₂] + [x + 1 ∉ P₂]`, because `σ ± 1 ∈ H_r`.
* For `{14, 31, 65, 69}` mod 127 I confirm `σ = 52`, `z = 119`, `C = 1`.

**Doubling-graph components; correction of my brief [proved; checked].**
* In `u → 2u + 2` on `W` every in- and out-degree is `≤ 1`, so the components are paths and cycles, and `E₊ = r − p` with `p` the number of paths.
* Cycles cost nothing, so SDR+ bounds only the paths: `p ≤ C + 1`. My brief's "at most 4 chains" was wrong: cycles are not counted.
* **CY:** a cycle of length `ℓ` has sum `−2ℓ` (write `a = u + 2`, so `a ↦ 2a`). Then:
  * subsets of cycles have distinct sums;
  * their total lengths differ by `≥ 2` (a difference of 1 gives a word of length `r + 1`);
  * so `2^c ≤ ⌊r/2⌋ + 1`;
  * cycle lengths are distinct, divide `N`, and are `≤ r`.
* Computer: at `n = 9`, 8,505 prefixes with `p₂ = 0` have a cycle, always exactly one; `n = 7`: 20; `n = 8`: none.

**Theorem LCR (long chain rigidity) [ChatGPT's proof; I have not checked it line by line].**
* Setting: a same-sign subchain `{d·2^i − 2 : i < ℓ}` with `r = ℓ + k`, `k` fixed, `K = 2^{k+3}`, and `ℓ ≥ 8K²` (not optimised).
* Then `d` is a unit and `d ≡ 2^{k+3+2K−2}/t` with `2^{2K−2} ≤ t < (K/2)·2^{2K−2}`.
* So the number of candidate steps depends on `k` only.
* At `k = 0` this is IR's range: 49,152 values of `t`.
* Limits:
  * the `k` loose elements are not yet placed;
  * several chains of length about `r/3` are not covered.

**Computer check (`r20_ac.c`, every one-AP (DU) prefix with `p₂ = 0`).**

| `n` | prefixes | AC tests (all admissible `t`) | AC / DS / DT+ / `α ≤ 1` / CY violations | hole prefixes `(C, e)` |
|---|---:|---:|---:|---|
| 7 | 2,706 | 154,242 | 0 | `(2,0)`: 12, `(3,1)`: 10 |
| 8 | 113,088 | 13,570,560 | 0 | `(1,0)`: 2, `(2,1)`: 2 |
| 9 | 2,782,076 | 687,172,772 | 0 | `(2,1)`: 2 |

* For every extra point: `b_t ≤ C`, AD, ACE and the perfect-shadow bound hold.
* SDR-E is exact on the binary family at `n = 7` to `14`: `E₊ = r − 1`, `R = 1`.
* At `n = 10` to `14` I also ran BN plus every one-AP (DU) single `±2` shift of BN. All checks pass, and only BN has a hole.
* The `n = 7` numbers agree with ChatGPT's independent recount (2,706 prefixes, 22 with a hole).
* `C = 3` occurs at `n = 7`, e.g. `{4, 14, 30}` mod 63, so SC2 needs `n ≥ 8`.

**New observation: shell excesses are the pigeonhole margins (mine).**
* Since `|H_{L−j}| = M − |P_{L−j}|`, the layer excess `C_j = |H_{L−j}| − |P_j|` equals `−m_j`. In particular:
  * `m₀ = 1 − #holes`;
  * `m₁ = −e` (with a hole);
  * `m₂ = −C`.
* So SC-Shell says exactly `m₁ ≥ −1`, `m₂ ≥ −2`, and the exact sums PM, PE and PS of §6.54 bound the total excess.
* A hole gives `z − P_j ⊆ H_{L−j}`, i.e. every `m_j ≤ 0`.
* Margin profiles of every hole prefix:

| family | margin profile `(m₀, …, m_L)` | `Σ m_j` |
|---|---|---:|
| binary family, `n ≥ 10` | `(0, −1, −2, −2, −1, …, −1, −2, −2, −1, 0)` | `−(r + 5)` |
| binary family, `n = 9` | `(0, −1, −2, −2, −2, −2, −1, 0)` | `−(r + 5)` |
| binary family, `n = 8` | `(0, −1, −2, −3, −2, −1, 0)` | `−(r + 5)` |
| `±{14, 31, 65, 69}`, `n = 8` | `(0, 0, −1, −1, −1, 0, 0)` | `−(r + 5) + 6` |
| `n = 7`, `C = 3` | `(0, −1, −3, −3, −1, 0)` | `−(r + 5)` |
| `n = 7`, `C = 2` | `(0, 0, −2, −2, 0, 0)` | `−(r + 5) + 4` |

* On all data with `p₂ = 0` and a hole:
  * `m_j ≤ −1` for `2 ≤ j ≤ L − 2`;
  * `Σ m_j ≥ −(r + 5)`.
* With `p₂ ≥ 1` the sum drops to `−(r + 5) − 50` (`n = 9`), so the bound is special to `p₂ = 0`.
* **Squeeze:** these two facts and symmetry would give `2e + 2(C − 1) ≤ 6`, i.e. `C ≤ 4 − e`.
* So a proof of the sum bound alone already caps `C` at 3. One more unit is needed for SC2.

**Red team.**
* ChatGPT read `r19_shell.c`: the run count `c(T)`, the difference test `u(T)` and the hole test are correct.
* It caught one wrong count in §6.58: the 520 prefixes at `n = 8` are the total, and 516 of them have `p₂ ≥ 1`. Fixed above.

### 6.60 The conjecture is resolved (Renneson, 2026-12-12)

Robert Renneson posted *Fonollosa's minimum-modulus conjecture for unique multiset sums*, hexagon:2612.01482v1 (https://hexagonmath.org/2612.01482v1).
* It proves `N_min(n) = 2^n − 2^⌊log₂ n⌋` for every `n ≥ 2`.
* It also classifies the valid sets below `2^n` for `n ≥ 6`: affine images of the powers of two, plus one even-`n` exception at `2^n − 2`.
* The proof combines rigidity of affine doubling with counts of representations that contain a repeated label.
* According to the paper, GPT-6.3 Astra (OpenAI) generated the proof, the Lean formalization and the text.

**Lean formalization.**
* Source: https://github.com/sidequestbob/fonollosa-minimum-modulus; archive: Zenodo 10.5281/zenodo.25136977.
* `Fonollosa.minimum_modulus` states the conjecture with plain multiplicity vectors `Fin n → ℕ` and no project-defined predicate.
* All 30 reported declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
* I read the statement and the axiom report. I have not rebuilt it.

**Effect on this file.**
* The paper cites our Zenodo paper (10.5281/zenodo.24926640).
* The open targets of §6.26–6.59 are superseded as routes to the conjecture:
  * Mersenne rigidity;
  * conjecture S;
  * DU-2;
  * SC-Shell.
* Their "doubling cycle" and "affine doubling" lemmas are close in spirit to §6.56–6.59 (CY, LCR, AC), but I have not compared them in detail.
* The round-20 brief was not needed.
