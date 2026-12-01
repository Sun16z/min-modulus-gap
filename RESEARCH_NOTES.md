# Research Notes: Barriers and Reductions Toward a Constant-Factor `(1 + c) · 2^(n-1)` Gap

This note summarizes the theoretical barriers (four strict No-Go obstructions) and verified reductions established while attacking the remaining `1 / √(n - 1)` factor between our current universal lower bound `2^(n-1) + 2^(n-1) / (16 √(n-1))` (`MinModulusGapBollobas.lean`) and a constant-factor exponential gap `(1 + c) · 2^(n-1)`.

---

## 1. Exact Algebraic Ceiling for General Non-Elementary-2 Finite Abelian Groups

In `MinModulusGapHighMult.lean` (`sharp_three_halves_non_elem2`), we construct an explicit valid `n`-tuple in `G = ZMod 3 × (ZMod 2)^(n - 2)` of order `3 · 2^(n - 2) = (3/2) · 2^(n - 1)` for every `n ≥ 2`.
- **Consequence**: No theorem proved using only general non-elementary-2 finite abelian group axioms can exceed `|G| ≥ (3/2) · 2^(n - 1)`. Reaching Fonollosa's full cyclic conjecture `N_min(n) = 2^n - O(1)` necessarily requires cyclic-group structure (ruling out large elementary-2 subgroups).
- **Infinite-Family Sharpness (`MinModulusGapT6.lean`)**: For every `n ≥ 2`, whenever the iterated 2-torsion quotient reduction has length `1 ≤ t ≤ 6`, we have formally proved `|G| ≥ (3/2) · 2^(n - 1)` (`two_torsion_reduced_three_halves_gap_le_six`), and for `2 ≤ n ≤ 6` the exact minimum order of a non-elementary-2 finite abelian group is `3, 6, 12, 24, 48` (`exact_non_elem2_min_order_le_five`, `exact_non_elem2_min_order_six`).

---

## 2. Four Strict No-Go Barriers Against Black-Box `1 / √(n - 1)` Elimination

Let `m = n - 1`, `P = Im(Φ)` (`|P| = 2^m`), `E = G \ P`, `A₂ = {2·a₁, …, 2·aₘ}`, `Q_k = {2·Φ(T) : |T| = k}`, and `P_{< r} = {Φ(S) : |S| < r}`.

1. **Barrier 1 (Single-Direction Shift / Bollobás)**:
   Any single-direction shift `2·aᵢ + Hᵢ` only forces overflow proportional to the central binomial layer `C(m - 1, ⌊(m - 1)/2⌋) = Θ(2^m / √m)`.
2. **Barrier 2 (Bare Kneser / Generic Sumset Bounds on `Q_k + P_{≤ m/2 + 1 - 2k}`)**:
   - Even with trivial stabilizer `H = {0}` (Cauchy-Davenport), `|Q_k| ≤ C(m, ⌊m/4⌋) ≤ 2^{H(1/4)m} = o(2^m)`, so `|Q_k| + |P_{≤ m/2 + 1 - 2k}| < 2^(m-1)` for all `k ≥ 1`.
   - More strongly, the dissociated set `a_j = 2^j` in `ZMod p` (`p > 2^(m+2)`, `H = {0}`) satisfies `pop2(q + p) ≤ m/2 + 1 - k`, giving `|Q_1 + P_{≤ m/2 - 1}| ≤ (1/2 + O(1/√m))·2^m` and `|Q_k + P_{≤ m/2 + 1 - 2k}| < 2^(m-1)` for all `k ≥ 2`. Thus **no generic sumset theorem ignoring `ValidTuple` can beat `1/√m`**.
3. **Barrier 3 (Multi-Direction Level-Drop DAG Edge Counting Without Commutativity)**:
   Summing outgoing edges from `D_k = {Φ(S) : |S| ≤ k}` minus maximum incoming internal edges into `D_{k-1}` yields `EscapeEdges(D_k → E) ≥ m · C(m - 1, k)`. Dividing by max in-degree `m` of `E` cancels `m`, giving `|E| ≥ C(m - 1, ⌊(m - 1)/2⌋) = Θ(2^m / √m)`. An explicit abstract multi-direction level-drop DAG where all `m` bijections share the same overflow set `E` achieves `|E| = C(m - 1, ⌊(m - 1)/2⌋)` exactly. Thus **ignoring abelian translation commutativity (`fᵢ ∘ fⱼ = fⱼ ∘ fᵢ`) cannot beat `1/√m`**.
4. **Barrier 4 (Pure Dissociated-Set Fourier Energy Bound `η ≤ 1 - δ`)**:
   Define the weighted spectral ratio
   `η := (∑_{ψ ≠ 0} (|μ̂(ψ)|² / m²) |P̂_{< r}(ψ)|²) / (∑_{ψ ≠ 0} |P̂_{< r}(ψ)|²)`.
   For the non-valid but strictly dissociated set `a_j = 2^j` in `ZMod(2^m + 1)`, `2·(aᵢ - aⱼ) = a_{i+1} - a_{j+1}` preserves Hamming weight, forcing `η = 1 - Θ(1/√m) → 1` (numerically `0.281 → 0.344 → 0.397 → 0.439` for `m = 7, 9, 11, 13`, matching `1 - 2/√m`). By contrast, valid Fonollosa sets remain flat at `η ≈ 0.24–0.31`.

---

## 3. Formalized Reduction Interface (`MinModulusGapHighMult.lean`)

We have formally proved in Lean 4 (zero `sorry`, standard axioms only):
- `card_doubleDiffs_add_ge_of_fourier_bound`: `|G| · |P| ≤ |A₂ + P| · (|P| + η · (|G| - |P|))`.
- `fourier_anticorrelation_exact_gap_odd` (for odd `m`, `r = (m + 1) / 2`):
  `((1 + 1 / √η) / 2) · 2^m ≤ |G|`.
- `fourier_anticorrelation_delta_gap_odd`: if `0 < η ≤ 1 - δ`, then `(1 + δ / 4) · 2^m ≤ |G|`.

**Exact Remaining Open Problem**: Prove that under `ValidTuple` (strict level-drop + disjointness of `A₂ + P_{< r}` from `P_{≥ r}`), the doubled differences `2(aᵢ - aⱼ)` cannot almost stabilize `P_{< r}` (i.e., `η ≤ 1 - δ` for some absolute constant `δ > 0`).

---

## 4. Exploratory Scripts (`experiments/`)

- `experiments/probe_Mr_coverage.py`: High-multiplicity set `M_r` coverage vs. `UpperLayer`.
- `experiments/probe_overlap_fourier.py`: Pairwise double-shift overlap `|Dᵢ ∩ Dⱼ|` and Fourier energy.
- `experiments/probe_overlap_adversarial.py`: Non-cyclic / mixed abelian groups and Fourier anti-correlation tests.
- `experiments/probe_lowfreq_spectrum.py`: Low-frequency spectrum `B_ε = {ψ ≠ 0 : |μ̂(ψ)| ≥ (1 - ε) m}` and `η` measurements.
- `experiments/probe_kfold_sumset.py`: `k`-fold sumset `Q_k + P_{≤ m/2 + 1 - 2k}` expansion ratios across Fonollosa, prime cyclic, and `PowersOf2` benchmarks.
