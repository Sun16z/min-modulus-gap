# Research Notes: Constant-Factor Breakthrough (`5/4 · 2^(n-1)`), Barriers, and Path Toward `3/2` and `2`

This note records how we broke the `1 / √(n - 1)` barrier to prove the **first unconditional constant-factor exponential-gap lower bound `|G| ≥ (5/4) · 2^(n-1)`** (`MinModulusGapConst.lean`, `MinModulusGapFiveFourths.lean`), documents why the single-direction method naturally saturates near `81/64 ≈ 1.2656`, and isolates what is needed to reach `(3/2) · 2^(n-1)` (general abelian ceiling) or Fonollosa's cyclic conjecture `2^n - 2^(⌊log₂ n⌋)`.

---

## 1. How Barrier 1 Was Broken (`v3.0.0` Breakthrough: `1/√n → 9/8 → 5/4`)

Earlier in `v2.x`, Barrier 1 stated that shifting by `+2·aᵢ` in a single direction could only force `Θ(2^m / √m)` overflow because a hole in `E = G \ Σ` could seemingly reset Hamming weight across the central `√m` window.

**Key Discovery (`MinModulusGapConst.lean`)**: That barrier **only** held when ignoring multi-step `ValidTuple` relations across consecutive holes along the `+aᵢ` orbit!
1. **Multi-Step Level-Drop (`multi_step_level_drop`)**: For any `L ≥ 1`, `Φ(S) + (L + 1)·aᵢ = Φ(T)` implies `|T| ≤ |S| + L - 1` (12-line proof via `no_valid_relation`). Thus a run of `L` consecutive holes in `E` can raise Hamming weight by **at most `L - 1`**, not `√m`.
2. **Global Orbit Potential `orbitPot` (`W₁ : G → ℤ`)**: Set `W₁(Φ(S)) = |S|` on `Σ` and `W₁(z) = W₁(z - k·aᵢ) + (k - 1)` on `E` (minimal `k ≥ 1` with `z - k·aᵢ ∈ Σ`, or `0` on all-`E` orbits).
3. **Exact `|Aᵢ|` Cancellation (`card_strictDropSubsets_le_excess`)**: Summing `W₁(z + aᵢ) - W₁(z)` over `z ∈ G` equals `0` and yields `0 ≤ (|Aᵢ| - |Dᵢ|) + (|E| - |Aᵢ|) = |E| - |Dᵢ|`, i.e. **`|Dᵢ| ≤ |E|`**! Combined with Bollobás's `|Cᵢ| ≤ 2^(m-2)` and `|Aᵢ| ≤ |E|`, this gives **`|G| ≥ (9/8) · 2^(n-1)`** in one page.

**Doubling the Excess to `(5/4) · 2^(n-1)` (`MinModulusGapFiveFourths.lean`)**:
4. **Five-Way Partition + Weighted Orbit Potential + Disjoint Holes**: Partitioning `HalfSubsets i` into `(CD1, D2, A1p, A1le, Age2)` refines `orbitPot` to `|D1| + 2|D2| + |A1le| ≤ |E|` (`weighted_orbit_pot_le_excess`), while disjointness of `+2aᵢ` and `+3aᵢ` hole images gives `|A1p| + |A1le| + 2|Age2| ≤ |E|` (`disjoint_holes_le_excess`), yielding:
   - **Master A**: `2^m ≤ 2|CD1| + |A1p| + 2|E|`,
   - **Master B**: `2^m + 2|Age2| ≤ 2|CD1| + 3|E|`.
5. **Cross-Layer Symmetric Bollobás & `Q_00 ⊆ Age2` Forcing**: Both `CD1Pairs` (drops `∈ {0, 1}`) and `A1pPairs` (`+3aᵢ`, rise `+1`) satisfy symmetric Bollobás; moreover every pair `(A, B)` with `A ≠ ∅` forces the entire complementary subcube `Q_00(A, B)` into `Age2`.
6. **Order-4 Bonus (`3/2`) & No-4-Clique `(2, 2)` Lemma**: If `4·aᵢ = 0` (`2·aᵢ ≠ 0`), `|Dᵢ| = 0` and every exit has length `≥ 2`, giving the sharp abelian ceiling **`|G| ≥ (3/2) · 2^(n-1)`** (`four_smul_eq_zero_three_halves_gap`). Otherwise, after `iterated_two_torsion_reduction` (`NoTwoTorsionDiff`), any 4 `(2, 2)` pairs in `CD1Pairs` have union `≤ 6`, where a kernel-verified `Fin 6` check finds a `2+2` relation violating `no_valid_relation`. Thus at most `3` pairs of type `(2, 2)` exist, forcing `|CD1| ≤ (11/32)·2^(m-1)` and `|A1p| ≤ (5/16)·2^(m-1)`, which yields **`|G| ≥ (5/4) · 2^(n-1)`** unconditionally!

---

## 2. Exact Algebraic Ceiling & New Barrier for Pushing Past `5/4` Toward `3/2` / `2`

- **Exact General-Abelian Ceiling (`MinModulusGapHighMult.lean`, `sharp_three_halves_non_elem2`)**:
  `G = ZMod 3 × (ZMod 2)^(n - 2)` of order `3 · 2^(n - 2) = (3/2) · 2^(n - 1)` carries an explicit `ValidTuple` for every `n ≥ 2`. No theorem using only general non-elementary-2 abelian group axioms can exceed `(3/2) · 2^(n - 1)`.
- **Infinite-Family Sharpness (`MinModulusGapT6.lean`)**:
  For every `n ≥ 2` with 2-torsion quotient length `1 ≤ t ≤ 6`, `|G| ≥ (3/2) · 2^(n - 1)` (`two_torsion_reduced_three_halves_gap_le_six`).
- **Single-Direction Saturation Ceiling (`81/64 ≈ 1.2656`)**:
  Even if all small-support pairs up to `|A| + |B| ≤ 4` are ruled out, single-direction symmetric Bollobás allows `|CD1| ≤ (5/16)·2^(m-1)` and `|A1p| ≤ (5/16)·2^(m-1)` via `|A| + |B| ≥ 5` pairs, where Master A saturates at `|E|/2^(m-1) = 17/32`, i.e., `|G|/2^m = 81/64 = 1.265625`. Pushing to `4/3` or `3/2` (and eventually toward `2` in cyclic groups) requires **multi-direction coupling** (combining shifts across all `m` directions simultaneously or additive-structure / Fourier bounds).

---

## 3. Earlier No-Go Barriers (Still Valid for Black-Box Sumset / DAG / Dissociated Methods)

1. **Barrier 2 (Bare Kneser / Generic Sumset Bounds on `Q_k + P_{≤ m/2 + 1 - 2k}`)**:
   `a_j = 2^j` in `ZMod p` (`p > 2^(m+2)`) shows no generic sumset theorem ignoring `ValidTuple` can beat `1/√m`.
2. **Barrier 3 (Non-Commutative Multi-Direction Level-Drop DAGs)**:
   Ignoring translation commutativity (`fᵢ ∘ fⱼ = fⱼ ∘ fᵢ`) allows an abstract multi-direction level-drop DAG with `|E| = C(m - 1, ⌊(m - 1)/2⌋) = Θ(2^m / √m)`.
3. **Barrier 4 (Pure Dissociated-Set Fourier Energy Bound `η ≤ 1 - δ`)**:
   For the non-valid dissociated set `a_j = 2^j` in `ZMod(2^m + 1)`, `η = 1 - Θ(1/√m) → 1`, whereas valid Fonollosa sets remain flat at `η ≈ 0.24–0.31`.
   - Our formalized Fourier reduction (`MinModulusGapHighMult.lean`: `fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap`) remains a prime candidate for pushing beyond `5/4` toward `3/2` or `2` if a uniform `η ≤ 1 - δ` bound (e.g. `η < 1/4` for cyclic groups) can be proved under `ValidTuple`.

---

## 4. Multi-Model Adversarial Red-Team Protocol

A key lesson from the `v3.0.0` breakthrough is that **adversarial counterexample hunting** should be institutionalized alongside proof synthesis:
- Whenever a new lemma or bound is proposed, assign an independent red-team check (a separate model or adversarial subagent + Python exhaustive/LP falsifier) whose **sole objective is to break the claim or find a counterexample**, rather than letting all reasoning converge toward confirmation.
- Example from `v3.0.0`: testing the naive "skew Bollobás implies `|Cᵢ| + |Dᵢ| ≤ 2^(m-2)`" claim immediately produced a counterexample on Fonollosa `n = 6, N = 60, i = 2` (`|Cᵢ| + |Dᵢ| = 9/16`), and testing `U = 7` caught `15/128 < 1/8` for four generic 4-sets — directly steering the proof to the airtight symmetric-Bollobás (`CD1`) + `Fin 6` no-4-clique lemma.

---

## 5. Exploratory Scripts (`experiments/`)

- `experiments/probe_relaxation_hierarchy.py`: Relaxation hierarchy (`L0` dissociated through `L4` full `ValidTuple`) showing `N/2^m = 1.5, 1.5, 1.625, 1.75` for `m = 2, 3, 4, 5` even at `L1`.
- `experiments/probe_Mr_coverage.py`: High-multiplicity set `M_r` coverage vs. `UpperLayer`.
- `experiments/probe_overlap_fourier.py`: Pairwise double-shift overlap `|Dᵢ ∩ Dⱼ|` and Fourier energy.
- `experiments/probe_overlap_adversarial.py`: Non-cyclic / mixed abelian groups and Fourier anti-correlation tests.
- `experiments/probe_lowfreq_spectrum.py`: Low-frequency spectrum `B_ε = {ψ ≠ 0 : |μ̂(ψ)| ≥ (1 - ε) m}` and `η` measurements.
- `experiments/probe_kfold_sumset.py`: `k`-fold sumset `Q_k + P_{≤ m/2 + 1 - 2k}` expansion ratios across Fonollosa, prime cyclic, and `PowersOf2` benchmarks.
