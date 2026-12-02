# Unconditional $\frac{45}{32}\cdot 2^{n-1}$ Lower Bounds, Local Subgroup Packing & Exact $(L, D)$ Conservation for the Unique Multiset-Sum Problem

*Lean 4 kernel-verified progress on Conjecture 1 of J. A. R. Fonollosa, [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).*

[![Lean 4 Verification CI](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml)

This repository contains complete, **Lean 4 kernel-verified** proofs (**134 audited theorems/lemmas** across **20 library modules**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, strictly `[propext, Classical.choice, Quot.sound]`) advancing **Conjecture 1** of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem* ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366), July 2026), formalized in Google DeepMind's [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures).

## Background & Scope

A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of size $|A| = n$ is **valid mod $N$** (`IsValidMod A`) if the all-ones multiset is the unique multiset of size $n$ drawn from $A$ whose sum equals $\sum_{a \in A} a \pmod N$. More generally, an $n$-tuple $g : \operatorname{Fin} n \to G$ in a finite abelian group $G$ is **valid** (`ValidTuple g`) if $\sum k_i = n$ and $\sum k_i g_i = \sum g_i$ imply $k_i = 1$ for all $i$.

* **Fonollosa (`arXiv:2607.08366`)** proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $2^n - 2^{\lfloor \log_2 n \rfloor}$ and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$.
* **Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus`)** proved $|G| \ge 2^{n-1}$ for all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$.
* **Sitjar (`alphaxiv`, Nov 2026)** proved a double-counting lower bound $N \ge 2^{n-1} + \max(2n-2, \lceil (2^{n-1}-1)/(n-1) \rceil)$ for cyclic groups ($n \ge 5$) and ran an unverified search for $n = 8, 9$.

> **Honest Scope Statement:** Advancing past our v3.0.0 ($\frac{5}{4}$), v4.0.0 ($\frac{4}{3}$), and v5.0.0 ($\frac{11}{8}$) milestones via our **lossless $(L, D)$ global conservation law** and **universal $2\times 2$ symmetric Bollobás blocks**, this repository breaks past $1.4$ and proves the **unconditional constant-factor exponential-gap lower bound**
> $$|G| \ge \frac{45}{32}\cdot 2^{n-1} = 1.40625 \cdot 2^{n-1} \qquad (\varepsilon = 13/32 = 0.40625)$$
> across **all** non-elementary-2 finite abelian groups ($n \ge 2$) and **all** cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **81.25% of the entire gap** to the exact general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ (attained by $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$) — with **$\frac{23}{16} = 1.4375$** already proved for all $(1, 1)$ directions and all directions without $(2, 2)$ pairs in $(0, 0)$. It also establishes arbitrary-difference small-order ceilings for any pair $g_r - g_s$ of order $3$ ($\frac{3}{2}$), $4$ ($\frac{3}{2}$), or $5$ ($\frac{15}{8} > \frac{3}{2}$), the universal **local subgroup packing theorem** and **minimal counterexample structural restrictions**, matching cyclic upper bounds $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$) and $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$), **exact equalities** $N_{\min}(n) = 6, 12, 28, 60$ for $n = 3..6$ with **zero `native_decide`**, and the exact $\frac{3}{2}\cdot 2^{n-1}$ bound for all $2$-torsion quotient lengths $1 \le t \le 6$. Both the full general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ for $t \ge 7$ and the full cyclic Conjecture 1 ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$ for $n \ge 7$) remain open.

## Headline Theorems (134 Kernel-Verified Declarations, Zero `sorry`, Zero `native_decide`)

1. **Universal $\frac{45}{32}\cdot 2^{n-1}$ (`1.40625`) Lower Bound (`MinModulusGapFortyFiveThirtySeconds.lean`)**:
   For **every** finite abelian group $G$, every $n \ge 2$, and every valid $n$-tuple $g : \operatorname{Fin} n \to G$:
   $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; 45 \cdot 2^{n-1} \le 32 |G| \quad\Bigl(|G| \ge \frac{45}{32}\cdot 2^{n-1}\Bigr).$$
   * `no_two_torsion_diff_fortyfive_thirtyseconds_gap`: $45\cdot 2^{n-1} \le 32|G|$ under `NoTwoTorsionDiff` ($n \ge 2$).
   * `non_elem2_abelian_fortyfive_thirtyseconds_gap`: universal non-elementary-2 finite abelian group dichotomy ($n \ge 2$).
   * `cyclic_min_modulus_fortyfive_thirtyseconds_gap` & `_real`: verbatim `IsValidMod A` bound $45\cdot 2^{n-1} \le 32N$ (and $\frac{45}{32}\cdot 2^{n-1} \le N$) for all $n \ge 3$.
   * `odd_order_abelian_fortyfive_thirtyseconds_gap`: $45\cdot 2^{n-1} \le 32|G|$ for all odd-order finite abelian groups ($n \ge 2$).

   *Method (zero direction switching, zero new `Fin 6` casework)*: (i) **`case_two_smul_one_one_twentythree_sixteenths`** upgrades `(1, 1)` directions ($2a_i + a_u = a_v$) all the way to **`23/16 = 1.4375`** via reduced $2\times 2$ Bollobás blocks `{(2,0), (2,1), (3,0)}` on $Q_{00}$ and `{(0,2), (1,2), (0,3)}` on $Q_{11}$ (closing exceptions $4a_i = a_u$, $3a_i + a_u = 0$, $3a_i + a_v = 0$ directly); (ii) **`case_no_small_b00_fortyfive_thirtyseconds`** combines `card_cd1Pairs22_le_three` with the exact 5-block integer dual certificate $160 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) \le 288$ to yield $45\cdot 2^m \le 32|G|$ (and $\frac{23}{16}$ whenever no $(2, 2)$ pair exists in $(0, 0)$).

2. **Arbitrary-Difference Small-Order Ceilings, Local Subgroup Packing & Minimal Counterexample Structure (`MinModulusGapSubgroupPacking.lean`)**:
   * **Arbitrary-Difference Ceilings** (`reanchor_difference`, `order_three_diff_three_halves_gap`, `order_four_diff_three_halves_gap`, `order_five_diff_fifteen_eighths_gap`): any pair $g_r - g_s$ of order $3$ or $4$ yields $|G| \ge \frac{3}{2}\cdot 2^{n-1}$; any pair of order $5$ yields $|G| \ge \frac{15}{8}\cdot 2^{n-1} = 1.875\cdot 2^{n-1}$ unconditionally.
   * **Local Subgroup Packing** (`local_subgroup_packing_of_lt_two_pow`): for any $I \subseteq \operatorname{Fin} m$ with $H_I = \langle a_i : i \in I \rangle$, if $|H_I| < 2^{|I|+1}$, then $|H_I|\cdot 2^{m - |I|} \le |G|$.
   * **Minimal Counterexample Structure** (`minimal_counterexample_subgroup_ge_two_pow`, `_gen_by_m_sub_one`, `_index_le_two`, `_no_large_fiber`): in any minimal counterexample to $\frac{3}{2}$, every nonempty proper $I \subset \operatorname{Fin} m$ satisfies $|H_I| \ge 2^{|I|+1}$, every $m - 1$ differences generate $G$, every $m - 2$ differences have index $\le 2$, and no surjective quotient $\varphi : G \to Q$ ($|Q| \ge 3$) maps $n - 2$ tuple entries into a single fiber.

3. **Earlier Constant-Factor Progression ($\frac{9}{8} \to \frac{5}{4} \to \frac{4}{3} \to \frac{11}{8}$, `MinModulusGapConst.lean`, `MinModulusGapFiveFourths.lean`, `MinModulusGapFourThirds.lean`, `MinModulusGapElevenEighths.lean`)**:
   * `non_elem2_abelian_eleven_eighths_gap` ($\frac{11}{8}$, exact $(L, D)$ conservation law `sum_holeLen_le_excess`, `sum_defect_eq_sum_holeLen`, and universal $2\times 2$ symmetric Bollobás blocks `gridBlock_bollobas`).
   * `non_elem2_abelian_four_thirds_gap` ($\frac{4}{3}$, multi-direction `wDist` + `i → v` switching + `JointPairs` + `Super-Age2` + pure-kernel `Fin 6` audit).
   * `non_elem2_abelian_five_fourths_gap` ($\frac{5}{4}$) and `non_elem2_abelian_nine_eighths_gap` ($\frac{9}{8}$).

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

All **134** audited theorems and lemmas depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 errors, 0 `sorry`/`admit`/`sorryAx`, and 0 `native_decide` (`Lean.ofReduceBool`).

## Transparency & Multi-Model Adversarial Research Workflow

The mathematical discovery, proof construction, and Lean 4 formalization in this repository were developed through an AI-assisted, multi-model adversarial research workflow directed and verified by the repository author (combining cross-model strategic guidance, dedicated counterexample/red-team falsification on finite benchmarks before formalization, and independent Lean 4 kernel verification). Logical soundness is independently certified by the Lean 4.37.0-rc1 kernel (`lake build` + `CheckAxioms.lean` + GitHub Actions CI).
