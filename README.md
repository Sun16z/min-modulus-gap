# Exponential-Gap Lower Bounds & 2-Torsion Quotient Reduction for the Unique Multiset-Sum Problem

*Lean 4–verified partial progress on Conjecture 1 of J. A. R. Fonollosa, [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).*

[![Lean 4 Verification CI](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml)

This repository contains complete, **Lean 4 kernel-verified** proofs (0 `sorry`, 0 `admit`, 0 custom axioms) of new unconditional lower bounds and structural theorems advancing **Conjecture 1** of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem* ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366), July 2026), formalized in Google DeepMind's [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures).

---

## Background & Scope

A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of size $|A| = n$ is **valid mod $N$** (`IsValidMod A`) if the all-ones multiset is the unique multiset of size $n$ drawn from $A$ whose sum equals $\sum_{a \in A} a \pmod N$. More generally, an $n$-tuple $g : \operatorname{Fin} n \to G$ in a finite abelian group $G$ is **valid** (`ValidTuple g`) if $\sum k_i = n$ and $\sum k_i g_i = \sum g_i$ imply $k_i = 1$ for all $i$.

- **Fonollosa (`arXiv:2607.08366`)** proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$ and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < N_{\min}(n)$ (computationally verified for $n \le 7$).
- **Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus`)** proved $|G| \ge 2^{n-1}$ for all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$. For cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$) and odd-order abelian groups, the only previously proved lower bound was $N \ge 2^{n-1} + 1$.

> **Honest Scope Statement:** This work proves the first **exponential additive gap** above $2^{n-1}$ for cyclic and odd-order abelian groups, along with a general iterated 2-torsion quotient reduction theorem, exact conceptual proofs for $n = 3, 4$, a kernel-checked computer-assisted proof for $n = 5$, and a computer-assisted proof for $n = 6$ that relies on `native_decide`. It does **not** resolve the full Conjecture 1 ($N \ge 2^n - 2^{\lfloor \log_2 n \rfloor}$), which remains open.

---

## Main Theorems (All Lean 4 Verified in `MinModulusGap.lean`, `MinModulusGapN5.lean` and `MinModulusGapN6.lean`)

1. **Sharpened Chernoff–MGF Exponential-Gap Bounds (`cyclic_min_modulus_mgf_gap`, `odd_order_abelian_mgf_gap`)**:
   For every $n \ge 3$ and every valid $n$-subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ ($N > 0$), or every valid $n$-tuple in an odd-order finite abelian group $G$:
   $$|G| \ge 2^{n-1} + \frac{2^{n-1}}{72(n-1)\sqrt{(n-1)\ln n}}.$$
   (An integer-only quadratic version `cyclic_min_modulus_quadratic_gap` / `odd_order_abelian_gap` also gives $2^{n-1} < |G|$ and $2^{n-1} \le 18(n-1)^2(|G| - 2^{n-1})$.)

   *Method*: Combines a **Master Level-Drop Theorem** (`level_drop`), **layer-weight telescoping** (`layer_exit_sum_le`), a **$d$-to-1 Erdős–Moser variance inequality** (`erdos_moser_d_to_one`) over finite abelian characters (`abelian_fourier_gap_raw`), and a **half-cube Hamming-weight MGF / Jensen–Hoeffding bound**.

2. **Sharp No-Order-2-Difference Linear Gap (`no_two_torsion_diff_two_ge_three`, `no_two_torsion_diff_three_ge_seven`, `no_two_torsion_diff_linear_gap`)**:
   For **any** finite abelian group $G$ carrying a valid $n$-tuple with $2(g_i - g_j) \neq 0$ for all $i \neq j$:
   - $n = 2$: $|G| \ge 3$ (sharp: $\mathbb{Z}/3\mathbb{Z}$);
   - $n = 3$: $|G| \ge 7$ (sharp: $\{0, 1, 3\} \subseteq \mathbb{Z}/7\mathbb{Z}$);
   - $n \ge 4$: $|G| \ge 2^{n-1} + 2(n-1)$ (sharp at $n = 4$: $14$, attained by $\{0, 1, 4, 6\} \subseteq \mathbb{Z}/14\mathbb{Z}$).

3. **Iterated 2-Torsion Quotient Reduction (`iterated_two_torsion_reduction`) & Universal Non-Elementary-2 Gap (`non_elem2_abelian_gap`)**:
   For every finite abelian group $G$ and every valid $n$-tuple ($n \ge 1$), there exist $1 \le t \le n$, a subgroup $V \le G$ of order $2^{n-t}$, and a valid $t$-tuple in $G/V$ with no order-2 differences. Consequently, for every finite abelian group $G$ and $n \ge 3$:
   $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; |G| \ge \min\!\bigl(3 \cdot 2^{n-2},\; 2^{n-1} + 2(n-1)\bigr).$$
   Immediate 3-line corollaries give purely conceptual, zero-casework proofs of Conjecture 1 at $n = 3$ (**`cyclic_min_modulus_three`**: $N \ge 6$) and $n = 4$ (**`cyclic_min_modulus_four`**: $N \ge 12$).

4. **Conjecture 1 at $n = 5$ (`cyclic_min_modulus_five`, in `MinModulusGapN5.lean`)** *(new in v1.1)*:
   For every $N > 0$ and every valid 5-subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$: $N \ge 28 = 2^5 - 2^{\lfloor \log_2 5 \rfloor}$, which is sharp by Fonollosa's Main Theorem.

   *Method*: `non_elem2_abelian_gap` already gives $N \ge 24$. For $N = 24, 25, 26, 27$, a Boolean checker `check N` walks all sorted difference tuples $0 < b_1 < b_2 < b_3 < b_4 < N$ (47,081 cases in total) and finds, for each one, a size-5 multiset other than the all-ones one with the same sum. The soundness theorem `not_isValidMod_five` shows that `check N = true` rules out every valid 5-subset of $\mathbb{Z}/N\mathbb{Z}$. The four checks are evaluated by the Lean kernel with `decide +kernel` (no `native_decide`, so no extra axioms).

5. **Conjecture 1 at $n = 6$ (`cyclic_min_modulus_six`, in `MinModulusGapN6.lean`)** *(new in v1.2)*:
   For every $N > 0$ and every valid 6-subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$: $N \ge 60 = 2^6 - 2^{\lfloor \log_2 6 \rfloor}$, which is sharp by Fonollosa's Main Theorem.

   *Method*: `non_elem2_abelian_gap` gives $N \ge 42$. For $N = 42, \dots, 59$, a pruned search builds the sorted differences $0 < b_1 < \dots < b_5 < N$ one entry at a time. It drops a prefix as soon as that prefix is already invalid in its own size, which is sound because a witness can be padded with one copy of each later entry (`Inv.cons`). About 7.2 million nodes remain. The soundness theorem `not_isValidMod_six` uses only the standard axioms.

   > **Trust level.** The 18 facts `check N = true` are proved with **`native_decide`**: the checker is compiled and run instead of being evaluated by the kernel. `#print axioms MinModulusGap.cyclic_min_modulus_six` therefore lists one extra `…native_decide.ax_…` axiom per modulus, so this result trusts the Lean compiler as well as the kernel. Kernel-only evaluation (as for $n = 5$) was tried and is impractical at this size.

---

## Verbatim Statement Alignment

`MinModulusGap.IsValidMod` matches `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` token-for-token:

```lean
def IsValidMod {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = #A → ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a →
    ∀ a ∈ A, m a = 1
```

---

## Reproducing the Lean 4 Verification

Requires [`elan`](https://github.com/leanprover/elan). Toolchain: `leanprover/lean4:v4.37.0-rc1`, Mathlib4 commit `8ec7bd8e5f837ab7e335374928e18341c4e9f385`.

```bash
git clone https://github.com/Sun16z/min-modulus-gap.git
cd min-modulus-gap
lake exe cache get
lake build MinModulusGap MinModulusGapN5 MinModulusGapN6
lake env lean CheckAxioms.lean
```

All 20 audited theorems and key lemmas except `cyclic_min_modulus_six` depend strictly on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`. `cyclic_min_modulus_six` additionally uses the `native_decide` axioms described above, with 0 errors, 0 warnings, and 0 `sorry`/`admit`/`sorryAx`. See [`REPORT.md`](REPORT.md) for the complete human-readable mathematical proofs and [`VERIFICATION.txt`](VERIFICATION.txt) for the archived verification log.

---

## Transparency & AI-Assisted Research Disclosure

The mathematical discovery, proof construction, and Lean 4 formalization in this repository were developed through an autonomous AI mathematical research workflow directed and verified by the repository author. Logical soundness is independently certified by the Lean 4.37.0-rc1 kernel (`lake build MinModulusGap` + `CheckAxioms.lean` + GitHub Actions CI above). Literature originality against `arXiv:2607.08366`, `OSF 10.17605/OSF.IO/C58Q9`, `jarfo/min-modulus`, and `google-deepmind/formal-conjectures` was checked on 2026-11-27; feedback or pointers to related prior work are warmly welcomed via Issues.
