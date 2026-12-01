# Exact $(L, D)$ Conservation Law, Universal $2\times 2$ Bollobás Blocks, and Unconditional $\frac{11}{8}\cdot 2^{n-1}$ Lower Bounds for the Unique Multiset-Sum Problem

*Lean 4 kernel-verified progress on Conjecture 1 of J. A. R. Fonollosa, [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).*

[![Lean 4 Verification CI](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml)

This repository contains complete, **Lean 4 kernel-verified** proofs (**117 audited theorems/lemmas** across **18 library modules**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, strictly `[propext, Classical.choice, Quot.sound]`) advancing **Conjecture 1** of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem* ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366), July 2026), formalized in Google DeepMind's [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures).

## Background & Scope

A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of size $|A| = n$ is **valid mod $N$** (`IsValidMod A`) if the all-ones multiset is the unique multiset of size $n$ drawn from $A$ whose sum equals $\sum_{a \in A} a \pmod N$. More generally, an $n$-tuple $g : \operatorname{Fin} n \to G$ in a finite abelian group $G$ is **valid** (`ValidTuple g`) if $\sum k_i = n$ and $\sum k_i g_i = \sum g_i$ imply $k_i = 1$ for all $i$.

* **Fonollosa (`arXiv:2607.08366`)** proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $2^n - 2^{\lfloor \log_2 n \rfloor}$ and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$.
* **Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus`)** proved $|G| \ge 2^{n-1}$ for all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$.
* **Sitjar (`alphaxiv`, Nov 2026)** proved a double-counting lower bound $N \ge 2^{n-1} + \max(2n-2, \lceil (2^{n-1}-1)/(n-1) \rceil)$ for cyclic groups ($n \ge 5$) and ran an unverified search for $n = 8, 9$.

> **Honest Scope Statement:** Advancing past our v3.0.0 ($\frac{5}{4}\cdot 2^{n-1}$) and v4.0.0 ($\frac{4}{3}\cdot 2^{n-1}$) milestones via a **lossless $(L, D)$ global conservation law** and **universal $2\times 2$ symmetric Bollobás blocks** (with **zero `Fin 6` casework** and **zero direction switching**), this repository proves the **unconditional constant-factor exponential-gap lower bound**
> $$|G| \ge \frac{11}{8}\cdot 2^{n-1} \qquad (\varepsilon = 3/8 = 0.375)$$
> across **all** non-elementary-2 finite abelian groups ($n \ge 2$) and **all** cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **75% of the entire gap** to the exact general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ (attained by $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$). It also establishes sharp small-order theorems for $\operatorname{ord}(a_i) \in \{3, 4, 5\}$ ($\frac{3}{2}$, $\frac{3}{2}$, and $\frac{15}{8} > \frac{3}{2}$), matching cyclic upper bounds $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$) and $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$), **exact equalities** $N_{\min}(n) = 6, 12, 28, 60$ for $n = 3, 4, 5, 6$ with **zero `native_decide`**, and the exact $\frac{3}{2}\cdot 2^{n-1}$ bound for all $2$-torsion quotient lengths $1 \le t \le 6$. Both the full general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ for $t \ge 7$ and the full cyclic Conjecture 1 ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$ for $n \ge 7$) remain open.

## Headline Theorems (117 Kernel-Verified Declarations, Zero `sorry`, Zero `native_decide`)

1. **Universal $\frac{11}{8}\cdot 2^{n-1}$ Lower Bound via Exact $(L, D)$ Conservation & Universal $2\times 2$ Bollobás Blocks (`MinModulusGapElevenEighths.lean`)**:
   For **every** finite abelian group $G$, every $n \ge 2$, and every valid $n$-tuple $g : \operatorname{Fin} n \to G$:
   $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; 11 \cdot 2^{n-1} \le 8 |G| \quad\Bigl(|G| \ge \frac{11}{8}\cdot 2^{n-1}\Bigr).$$
   * `no_two_torsion_diff_eleven_eighths_gap`: $11\cdot 2^{n-1} \le 8|G|$ under `NoTwoTorsionDiff` ($n \ge 2$).
   * `non_elem2_abelian_eleven_eighths_gap`: universal non-elementary-2 finite abelian group dichotomy ($n \ge 2$).
   * `cyclic_min_modulus_eleven_eighths_gap` & `cyclic_min_modulus_eleven_eighths_real`: verbatim `IsValidMod A` bound $11\cdot 2^{n-1} \le 8N$ (and $\frac{11}{8}\cdot 2^{n-1} \le N$) for all $n \ge 3$.
   * `odd_order_abelian_eleven_eighths_gap`: $11\cdot 2^{n-1} \le 8|G|$ for all odd-order finite abelian groups ($n \ge 2$).

   *Method (zero `Fin 6` casework, zero direction switching)*: (i) **Exact $(L, D)$ Global Conservation Law** (`sum_holeLen_le_excess`, `sum_defect_eq_sum_holeLen`): defining $L(S) \ge 0$ as the hole run length and $\Delta(S) := (|S| + L(S)) - |T(S)| \ge 0$ along the return bijection $T$ on $\mathcal{H}_i$ yields $\sum \Delta(S) = \sum L(S) \le |G| - 2^m$ losslessly; (ii) **Universal $2\times 2$ Symmetric Bollobás Blocks** (`gridBlock_bollobas`): every $2\times 2$ grid block $\{L_0, L_0+1\} \times \{D_0, D_0+1\}$ is a single disjoint, mutually cross-intersecting Bollobás family; (iii) **Small-Order Sharp Theorems**: $3a_i = 0 \implies \frac{3}{2}$ (`three_smul_eq_zero_three_halves_gap`), $4a_i = 0 \implies \frac{3}{2}$ (`four_smul_eq_zero_three_halves_gap`), $5a_i = 0 \implies \frac{15}{8} > \frac{3}{2}$ (`five_smul_eq_zero_fifteen_eighths_gap`); (iv) **Complete 5-Case Classification for $\operatorname{ord}(a_i) \ge 6$**: $2a_i + a_u = 0 \implies \frac{3}{2}$, $3a_i = a_u \implies \frac{23}{16}$ (`case_three_smul_eq_diff_twentythree_sixteenths`), $3a_i + a_u = a_v \implies \frac{3}{2}$ (`case_three_smul_one_one_three_halves`), $2a_i + a_u = a_v \implies \frac{11}{8}$ (`case_two_smul_one_one_eleven_eighths`), and no small pairs in $B(0, 0) \implies \frac{11}{8}$ (`case_no_small_b00_eleven_eighths`, via the exact 5-block integer dual certificate $192 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) \le 320$, accounting for the true $|\delta| = 3$ supremum $\binom{7}{5}/128 = 21/128$).

2. **Earlier Constant-Factor Progression ($\frac{9}{8} \to \frac{5}{4} \to \frac{4}{3}$, `MinModulusGapConst.lean`, `MinModulusGapFiveFourths.lean`, `MinModulusGapFourThirds.lean`)**:
   * `non_elem2_abelian_four_thirds_gap` ($\frac{4}{3}$, multi-direction `wDist` + `i → v` switching + `JointPairs` + `Super-Age2` + pure-kernel `Fin 6` audit).
   * `non_elem2_abelian_five_fourths_gap` ($\frac{5}{4}$, five-way partition + `master_ineq_A`/`master_ineq_B`) & `four_smul_eq_zero_three_halves_gap` (order-4 $\frac{3}{2}$).
   * `non_elem2_abelian_nine_eighths_gap` ($\frac{9}{8}$, one-page global orbit potential `orbitPot` + `multi_step_level_drop`).

3. **Universal Fonollosa Upper Bounds & Exact Minimum-Modulus Equalities (`MinModulusGapUpper.lean`)**:
   Using a self-contained binary carry-weight invariant $w_n(S) = 2\lfloor S/2^n\rfloor + \operatorname{popcount}(S \bmod 2^n)$:
   * `fonollosa_upper_bound_three` ($N=6$, $n=3$), `fonollosa_upper_bound_sub_four` ($2^n - 4$, $n \ge 4$), `fonollosa_upper_bound_sub_eight` ($2^n - 8$, $n \ge 8$).
   * **Exact Equalities (`IsLeast`, zero `native_decide`)**: `exact_min_modulus_three` ($6$), `exact_min_modulus_four` ($12$), `exact_min_modulus_five` ($28$), `exact_min_modulus_six` ($60$).
   * **Exact Non-Elementary-2 Minimum Group Orders (`exact_non_elem2_min_order_le_five`, `exact_non_elem2_min_order_six`)**: $3, 6, 12, 24, 48 = 3 \cdot 2^{n-2}$ for $n = 2, 3, 4, 5, 6$.

4. **Exact $\frac{3}{2}\cdot 2^{n-1}$ Algebraic Ceiling, $t \le 6$ Infinite Family & Fourier Reduction (`MinModulusGapHighMult.lean`, `MinModulusGapT6*.lean`)**:
   * **Exact Ceiling (`sharp_three_halves_non_elem2`)**: For every $n \ge 2$, $G = \mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$ of order $\frac{3}{2}\cdot 2^{n-1}$ carries an explicit `ValidTuple`.
   * **Infinite-Family $\frac{3}{2}\cdot 2^{n-1}$ Bound (`two_torsion_reduced_three_halves_gap_le_six`, `no_two_torsion_diff_six_ge_48`)**: Holds for all $n \ge 2$ with $2$-torsion quotient length $1 \le t \le 6$ (ruling out $G_{44}$ and $G_{45}$ via pure-kernel certificates in `MinModulusGapT6Cert.lean`).
   * **All-$m$ Fourier Anti-Correlation Reduction (`fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap`)** and **$k$-Fold High-Multiplicity Sumset Packing**.

5. **Bollobás–Hoeffding $\Omega(2^{n-1}/\sqrt{n-1})$, Double-Counting & Zero-`native_decide` $n = 5, 6$ Foundations (`MinModulusGap.lean`, `MinModulusGapBollobas.lean`, `MinModulusGapDoubleCount.lean`, `MinModulusGapN5.lean`, `MinModulusGapN6*.lean`)**:
   Includes the self-contained Bollobás two-families theorem (`bollobas_two_families`), clamped linear potential + Hoeffding bound (`non_elem2_abelian_bollobas_hoeffding_gap`), general abelian double-counting bound, Master Level-Drop Theorem (`level_drop`), iterated $2$-torsion quotient reduction (`iterated_two_torsion_reduction`), and pure-kernel refutation certificates for $n = 5$ ($N \ge 28$) and $n = 6$ ($N \ge 60$).

## Verbatim Statement Alignment

`MinModulusGap.IsValidMod` matches `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` token-for-token:

```lean
def IsValidMod {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = #A → ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a →
    ∀ a ∈ A, m a = 1
```

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan). Toolchain: `leanprover/lean4:v4.37.0-rc1`, Mathlib4 commit `8ec7bd8e5f837ab7e335374928e18341c4e9f385`.

```bash
git clone https://github.com/Sun16z/min-modulus-gap.git
cd min-modulus-gap
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

All **117** audited theorems and lemmas depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 errors, 0 `sorry`/`admit`/`sorryAx`, and 0 `native_decide` (`Lean.ofReduceBool`).

## Transparency & Multi-Model Adversarial Research Workflow

The mathematical discovery, proof construction, and Lean 4 formalization in this repository were developed through an AI-assisted, multi-model adversarial research workflow directed and verified by the repository author (combining cross-model strategic guidance, dedicated counterexample/red-team falsification on finite benchmarks before formalization, and independent Lean 4 kernel verification). Logical soundness is independently certified by the Lean 4.37.0-rc1 kernel (`lake build` + `CheckAxioms.lean` + GitHub Actions CI).
