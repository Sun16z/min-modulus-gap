# Exponential-Gap Lower Bounds, Exact Upper Bounds & High-Multiplicity Packing for the Unique Multiset-Sum Problem

*Lean 4 kernel-verified progress on Conjecture 1 of J. A. R. Fonollosa, [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).*

[![Lean 4 Verification CI](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml)

This repository contains complete, **Lean 4 kernel-verified** proofs (**72 audited theorems/lemmas**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, strictly `[propext, Classical.choice, Quot.sound]`) advancing **Conjecture 1** of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem* ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366), July 2026), formalized in Google DeepMind's [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures).

## Background & Scope

A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of size $|A| = n$ is **valid mod $N$** (`IsValidMod A`) if the all-ones multiset is the unique multiset of size $n$ drawn from $A$ whose sum equals $\sum_{a \in A} a \pmod N$. More generally, an $n$-tuple $g : \operatorname{Fin} n \to G$ in a finite abelian group $G$ is **valid** (`ValidTuple g`) if $\sum k_i = n$ and $\sum k_i g_i = \sum g_i$ imply $k_i = 1$ for all $i$.

* **Fonollosa (`arXiv:2607.08366`)** proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $2^n - 2^{\lfloor \log_2 n \rfloor}$ and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$.
* **Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus`)** proved $|G| \ge 2^{n-1}$ for all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$.
* **Sitjar (`alphaxiv`, Nov 2026)** proved a double-counting lower bound $N \ge 2^{n-1} + \lceil (2^{n-1}-1)/(n-1) \rceil$ for cyclic groups $\mathbb{Z}/N\mathbb{Z}$.

> **Honest Scope Statement:** This repository proves a **universal $\Omega(2^{n-1}/\sqrt{n-1})$ lower bound** across **all** non-elementary-2 finite abelian groups (strictly faster by $\sqrt{n}$ than $2^{n-1}/n$ and removing all $\log n$ factors), establishes **matching upper bounds** $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$) and $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$), locks in **exact equalities** $N_{\min}(n) = 6, 12, 28, 60$ for $n = 3, 4, 5, 6$ with **zero `native_decide`**, and proves that **$\frac{3}{2}\cdot 2^{n-1}$ is the exact algebraic ceiling** for general non-elementary-2 finite abelian groups. The full cyclic Conjecture 1 ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$ for $n \ge 7$) remains open.

## Headline Theorems (72 Kernel-Verified Theorems, Zero `sorry`, Zero `native_decide`)

1. **Universal Bollobás–Hoeffding $\Omega(2^{n-1}/\sqrt{n-1})$ Lower Bound (`MinModulusGapBollobas.lean`)**:
   For **every** finite abelian group $G$, every $n \ge 3$, and every valid $n$-tuple $g : \operatorname{Fin} n \to G$:
   $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; |G| \ge 2^{n-1} + \frac{2^{n-1}}{16\sqrt{n-1}}.$$
   (`non_elem2_abelian_bollobas_hoeffding_gap`, `cyclic_min_modulus_bollobas_hoeffding_gap`, `odd_order_abelian_bollobas_hoeffding_gap`; also includes the Chebyshev version `1/(20\sqrt{n-1})` and MGF version `1/(12\sqrt{(n-1)\ln n})`.)

   *Method*: Self-contained proof of the **Bollobás Two-Families Theorem** (`bollobas_two_families`) $\implies$ single-direction same-layer rigidity (`card_sameLayer_le_quarter_pow`) $\implies$ **clamped linear potential telescoping** (`clamped_potential_exit_and_tail`) + **Hoeffding exponential tail bound** (`half_cube_mgf_le`), requiring no Fourier analysis and no $\operatorname{rank}_2(G) \le 1$ restriction.

2. **Universal Fonollosa Upper Bounds & Exact Minimum-Modulus Equalities (`MinModulusGapUpper.lean`)**:
   Using a self-contained binary carry-weight invariant $w_n(S) = 2\lfloor S/2^n\rfloor + \operatorname{popcount}(S \bmod 2^n)$:
   * `fonollosa_upper_bound_three`: $\exists A \subseteq \mathbb{Z}/6\mathbb{Z},\; |A|=3 \land \operatorname{IsValidMod}(A)$.
   * `fonollosa_upper_bound_sub_four`: for every $n \ge 4$, $\exists A \subseteq \mathbb{Z}/(2^n-4)\mathbb{Z},\; |A|=n \land \operatorname{IsValidMod}(A)$.
   * `fonollosa_upper_bound_sub_eight`: for every $n \ge 8$, $\exists A \subseteq \mathbb{Z}/(2^n-8)\mathbb{Z},\; |A|=n \land \operatorname{IsValidMod}(A)$.
   * **Exact Equalities (`IsLeast`, zero `native_decide`)**:
     * `exact_min_modulus_three` ($N_{\min}(3) = 6$), `exact_min_modulus_four` ($N_{\min}(4) = 12$),
     * `exact_min_modulus_five` ($N_{\min}(5) = 28$), `exact_min_modulus_six` ($N_{\min}(6) = 60$).
   * **Exact Non-Elementary-2 Minimum Group Orders (`exact_non_elem2_min_order_le_five`, `exact_non_elem2_min_order_six`)**:
     For $n = 2, 3, 4, 5, 6$, the exact minimum order of a non-elementary-2 finite abelian group carrying a valid $n$-tuple is $3, 6, 12, 24, 48 = 3 \cdot 2^{n-2}$.

3. **Exact $\frac{3}{2}\cdot 2^{n-1}$ Algebraic Ceiling, $t \le 6$ Infinite Family & Fourier Reduction (`MinModulusGapHighMult.lean`, `MinModulusGapT6*.lean`)**:
   * **Exact Ceiling (`sharp_three_halves_non_elem2`)**: For every $n \ge 2$, the non-elementary-2 group $G = \mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$ of order $3 \cdot 2^{n-2} = \frac{3}{2}\cdot 2^{n-1}$ carries an explicit `ValidTuple`. Thus no universal bound for general non-elementary-2 abelian groups can exceed $\frac{3}{2}\cdot 2^{n-1}$.
   * **Infinite-Family Constant-Factor $\frac{3}{2}\cdot 2^{n-1}$ Bound (`two_torsion_reduced_three_halves_gap_le_six`, `no_two_torsion_diff_six_ge_48`)**: Any non-elementary-2 finite abelian group whose iterated 2-torsion quotient reduction has length $1 \le t \le 6$ satisfies $|G| \ge 3\cdot 2^{n-2} = \frac{3}{2}\cdot 2^{n-1}$ (proved by classifying all finite abelian groups of order $42..47$ and ruling out $\mathbb{Z}/2\mathbb{Z}\times\mathbb{Z}/2\mathbb{Z}\times\mathbb{Z}/11\mathbb{Z}$ and $\mathbb{Z}/3\mathbb{Z}\times\mathbb{Z}/3\mathbb{Z}\times\mathbb{Z}/5\mathbb{Z}$ via pure-kernel certificates in `MinModulusGapT6Cert.lean`).
   * **All-$m$ Fourier Anti-Correlation Reduction (`fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap`, plus sharp odd-$m$ variants)**: For **every** $m = n - 1 \ge 1$ (even or odd) and $r = \lfloor(m+1)/2\rfloor$, any weighted spectral bound $\eta \le 1 - \delta$ on $\mu = \sum \delta_{2a_i}$ against $P_{< r}$ immediately yields $|G| \ge \frac{1 + \sqrt{m/((m+1)\eta)}}{2} \cdot 2^m$ (and $|G| \ge (1 + \delta/8)\cdot 2^m$ once $\delta(m+1) \ge 2$; for odd $m$, $|G| \ge \frac{1 + 1/\sqrt{\eta}}{2} \cdot 2^m \ge (1 + \delta/4)\cdot 2^m$). See `RESEARCH_NOTES.md` and `experiments/` for the four No-Go barriers and numerical probes.
   * **$k$-Fold High-Multiplicity Sumset Packing (`highMult_disjoint_upperLayer`, `kFold_doubleSums_add_lowerLayer_subset_highMult`, `half_pow_add_kFold_sumset_le_card`, `card_doubleSubsetSums_odd_order`)**: For every $k \ge 1$ and $2k + b \le \lfloor m/2\rfloor + 1$, $2^{m-1} + |Q_k + P_{\le b}| \le |G|$, where $Q_k = \{2\Phi(T) : |T| = k\}$ has exact size $\binom{m}{k}$ in every odd-order group.

4. **General Non-Elementary-2 Double-Counting Lower Bound (`MinModulusGapDoubleCount.lean`)**:
   Extends Sitjar's cyclic double-counting bound to **all** non-elementary-2 finite abelian groups ($n \ge 2$):
   $|G| \ge 2^{n-1} + \lceil (2^{n-1}-1)/(n-1) \rceil$.

5. **Zero-`native_decide` Certificate-Verified Proof of Conjecture 1 at $n = 6$ (`MinModulusGapN6Core.lean`, `MinModulusGapN6CertA/B/C.lean`, `MinModulusGapN6.lean`, `gen_n6_certs.py`)**:
   Replaces all 18 `native_decide` calls from v1.2 with unit-scaling symmetry reduction and external refutation certificates verified purely inside the Lean 4 kernel (`cyclic_min_modulus_six`: $N \ge 60$, strictly `[propext, Classical.choice, Quot.sound]`).

6. **Foundational Framework (`MinModulusGap.lean`, `MinModulusGapN5.lean`)**:
   Master Level-Drop Theorem (`level_drop`), layer-weight telescoping (`layer_exit_sum_le`), $d$-to-1 Erdős–Moser variance inequality (`erdos_moser_d_to_one`), Fourier–MGF bounds, iterated 2-torsion quotient reduction (`iterated_two_torsion_reduction`), and kernel-verified `n = 5` ($N \ge 28$).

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

All **72** audited theorems and lemmas depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 errors, 0 `sorry`/`admit`/`sorryAx`, and 0 `native_decide` (`Lean.ofReduceBool`).

## Transparency & AI-Assisted Research Disclosure

The mathematical discovery, proof construction, and Lean 4 formalization in this repository were developed through an AI-assisted mathematical research workflow directed and verified by the repository author. Logical soundness is independently certified by the Lean 4.37.0-rc1 kernel (`lake build` + `CheckAxioms.lean` + GitHub Actions CI).
