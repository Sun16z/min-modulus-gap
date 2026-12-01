# Constant-Factor Exponential-Gap Lower Bounds ($\frac{5}{4}\cdot 2^{n-1}$), Exact Small-Order Values & Structural Barriers for the Unique Multiset-Sum Problem

*Lean 4 kernel-verified progress on Conjecture 1 of J. A. R. Fonollosa, [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).*

[![Lean 4 Verification CI](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml)

This repository contains complete, **Lean 4 kernel-verified** proofs (**89 audited theorems/lemmas** across **16 library modules**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, strictly `[propext, Classical.choice, Quot.sound]`) advancing **Conjecture 1** of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem* ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366), July 2026), formalized in Google DeepMind's [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures).

## Background & Scope

A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of size $|A| = n$ is **valid mod $N$** (`IsValidMod A`) if the all-ones multiset is the unique multiset of size $n$ drawn from $A$ whose sum equals $\sum_{a \in A} a \pmod N$. More generally, an $n$-tuple $g : \operatorname{Fin} n \to G$ in a finite abelian group $G$ is **valid** (`ValidTuple g`) if $\sum k_i = n$ and $\sum k_i g_i = \sum g_i$ imply $k_i = 1$ for all $i$.

* **Fonollosa (`arXiv:2607.08366`)** proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $2^n - 2^{\lfloor \log_2 n \rfloor}$ and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$.
* **Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus`)** proved $|G| \ge 2^{n-1}$ for all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$.
* **Sitjar (`alphaxiv`, Nov 2026)** proved a double-counting lower bound $N \ge 2^{n-1} + \max(2n-2, \lceil (2^{n-1}-1)/(n-1) \rceil)$ for cyclic groups ($n \ge 5$) and ran an unverified search for $n = 8, 9$.

> **Honest Scope Statement:** This repository breaks the $1 + o(1)$ asymptotic barrier and proves the **first unconditional constant-factor exponential-gap lower bound**
> $$|G| \ge \frac{5}{4}\cdot 2^{n-1} \qquad (\varepsilon = 0.25)$$
> across **all** non-elementary-2 finite abelian groups ($n \ge 2$) and **all** cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **half of the entire gap** to the exact general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ (attained by $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$). It also establishes matching cyclic upper bounds $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$) and $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$), locks in **exact equalities** $N_{\min}(n) = 6, 12, 28, 60$ for $n = 3, 4, 5, 6$ with **zero `native_decide`**, and proves the exact $\frac{3}{2}\cdot 2^{n-1}$ bound whenever an order-$4$ difference exists or the $2$-torsion quotient reduction has length $1 \le t \le 6$. The full cyclic Conjecture 1 ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$ for $n \ge 7$) remains open.

## Headline Theorems (89 Kernel-Verified Declarations, Zero `sorry`, Zero `native_decide`)

1. **Universal Constant-Factor $\frac{5}{4}\cdot 2^{n-1}$ Lower Bound (`MinModulusGapFiveFourths.lean`)**:
   For **every** finite abelian group $G$, every $n \ge 2$, and every valid $n$-tuple $g : \operatorname{Fin} n \to G$:
   $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; 5 \cdot 2^{n-1} \le 4 |G| \quad\Bigl(|G| \ge \frac{5}{4}\cdot 2^{n-1}\Bigr).$$
   * `non_elem2_abelian_five_fourths_gap`: universal non-elementary-2 finite abelian group dichotomy ($n \ge 2$).
   * `cyclic_min_modulus_five_fourths_gap` & `cyclic_min_modulus_five_fourths_real`: verbatim `IsValidMod A` bound $5\cdot 2^{n-1} \le 4N$ (and $\frac{5}{4}\cdot 2^{n-1} \le N$) for all $n \ge 3$.
   * `odd_order_abelian_five_fourths_gap`: $5\cdot 2^{n-1} \le 4|G|$ for all odd-order finite abelian groups ($n \ge 2$).
   * `four_smul_eq_zero_three_halves_gap` (**Order-4 Sharp Ceiling Bonus**): whenever some direction satisfies $2a_i \neq 0$ and $4a_i = 0$, the exact abelian ceiling $3\cdot 2^{n-1} \le 2|G|$ ($|G| \ge \frac{3}{2}\cdot 2^{n-1}$) holds unconditionally.

   *Method*: Iterated $2$-torsion quotient reduction (`NoTwoTorsionDiff`) $\implies$ five-way partition of $\mathcal{H}_i$ (`five_way_partition_card`) + refined weighted global orbit potential (`weighted_orbit_pot_le_excess`) + disjoint $+2a_i / +3a_i$ hole images (`disjoint_holes_le_excess`) $\implies$ two integer master inequalities (`master_ineq_A`, `master_ineq_B`) + symmetric Bollobás families on `CD1Pairs` and `A1pPairs` + universal $Q_{00} \subseteq A_{\ge 2}$ forcing + kernel-verified no-4-clique `(2, 2)` lemma on `Fin 6`.

2. **Intermediate Global Orbit-Potential $\frac{9}{8}\cdot 2^{n-1}$ Lower Bound (`MinModulusGapConst.lean`)**:
   A self-contained, 1-page proof breaking the $1/\sqrt{n-1}$ barrier via the **Multi-Step Level-Drop Theorem** (`multi_step_level_drop`: $\Phi(S) + (L+1)a_i = \Phi(T) \implies |T| \le |S| + L - 1$) and global orbit potential `orbitPot`, giving exact $|A_i|$ cancellation (`card_strictDropSubsets_le_excess`: $|D_i| \le |E|$) and $9\cdot 2^{n-1} \le 8|G|$ (`non_elem2_abelian_nine_eighths_gap`, `cyclic_min_modulus_nine_eighths_gap`, `cyclic_min_modulus_const_factor_real`, `odd_order_abelian_nine_eighths_gap`).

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

All **89** audited theorems and lemmas depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 errors, 0 `sorry`/`admit`/`sorryAx`, and 0 `native_decide` (`Lean.ofReduceBool`).

## Transparency & Multi-Model Adversarial Research Workflow

The mathematical discovery, proof construction, and Lean 4 formalization in this repository were developed through an AI-assisted, multi-model adversarial research workflow directed and verified by the repository author (combining cross-model strategic guidance, dedicated counterexample/red-team falsification on finite benchmarks before formalization, and independent Lean 4 kernel verification). Logical soundness is independently certified by the Lean 4.37.0-rc1 kernel (`lake build` + `CheckAxioms.lean` + GitHub Actions CI).
