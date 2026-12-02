# Exponential-Gap Lower Bounds and 2-Torsion Quotient Reduction for the Unique Multiset-Sum Problem

**Mathematical Proofs & Verification Report (2026-11-27)**
- **Target Problem**: Conjecture 1 of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem*, `arXiv:2607.08366` (July 2026), formalized in `google-deepmind/formal-conjectures` (`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`).
- **Lean 4 Formalization**: [`MinModulusGap.lean`](MinModulusGap.lean) (2,990 lines, SHA-256 `2efe19f9f3285202dfbe5acdf86a5389bdd734a2247f9940e8767011ae1db317`).
- **Kernel Verification Log**: [`VERIFICATION.txt`](VERIFICATION.txt) (0 errors, 0 warnings, 0 `sorry`/`admit`/`sorryAx`, standard axioms `[propext, Classical.choice, Quot.sound]` only across all 17 exported theorems and key lemmas).

---

## 1. Executive Summary & Scope

### 1.1 Background and State of the Art

For a finite abelian group $(G, +)$ and an $n$-tuple $g = (g_0, \dots, g_{n-1}) \in G^n$, we call $g$ **valid** (`ValidTuple g`) if the all-ones multiset is the unique multiset of cardinality $n$ drawn from $g$ having sum $\sum_{i=0}^{n-1} g_i$:
$$\forall k : \{0, \dots, n-1\} \to \mathbb{N}, \quad \sum_{i=0}^{n-1} k_i = n \;\land\; \sum_{i=0}^{n-1} k_i g_i = \sum_{i=0}^{n-1} g_i \implies \forall i,\; k_i = 1.$$
When $G = \mathbb{Z}/N\mathbb{Z}$ and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ has $|A| = n$, this matches verbatim `IsValidMod A` in `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` and governs the minimum DFT/NTT modulus needed to isolate the permanent of an $n \times n$ matrix via multiset-sum encoding (Fonollosa, `arXiv:2607.08366`).

Prior published lower bounds:
1. **Fonollosa (`arXiv:2607.08366`, July 2026)**: Proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $N_{\min}(n) := 2^n - 2^{\lfloor \log_2 n \rfloor}$ (`jarfo/min-modulus/MinModulus/UniqueSums.lean`) and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$ (computationally certified for $n \le 7$).
2. **Michael Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus/MinModulus/AbelianMin.lean`)**: Proved $|G| \ge 2^{n-1}$ over all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$. For cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$) and odd-order finite abelian groups, the only previously proved lower bound was $N \ge 2^{n-1} + 1$.

### 1.2 New Results Proved and Kernel-Verified in Lean 4

1. **First Exponential-Gap Lower Bound for Cyclic Groups (`cyclic_min_modulus_mgf_gap` & `cyclic_min_modulus_quadratic_gap`)**:
   For every $n \ge 3$, $N > 0$, and valid $n$-element subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ (`IsValidMod A`),
   $$N \ge 2^{n-1} + \frac{2^{n-1}}{72(n-1)\sqrt{(n-1)\ln n}}$$
   (and in integer arithmetic, $2^{n-1} < N$ and $2^{n-1} \le 18(n-1)^2 (N - 2^{n-1})$).

2. **First Exponential-Gap Lower Bound for Odd-Order Finite Abelian Groups (`odd_order_abelian_mgf_gap` & `odd_order_abelian_gap`)**:
   For every finite abelian group $G$ of odd order and every valid $n$-tuple $g : \operatorname{Fin} n \to G$ ($n \ge 3$),
   $$|G| \ge 2^{n-1} + \frac{2^{n-1}}{72(n-1)\sqrt{(n-1)\ln n}}$$
   (and $2^{n-1} < |G|$, $2^{n-1} \le 18(n-1)^2 (|G| - 2^{n-1})$).
   Both results follow from a **Unified Finite Abelian Group Fourier–Moser Theorem** (`abelian_fourier_gap_raw`, `abelian_mgf_gap_of_badChars_le_two`) valid for every finite abelian group $G$ with at most 2 two-torsion characters (equivalently, $\operatorname{rank}_2(G) \le 1$).

3. **Sharp No-Order-2-Difference Linear Gap (`no_two_torsion_diff_two_ge_three`, `no_two_torsion_diff_three_ge_seven`, `no_two_torsion_diff_linear_gap`)**:
   For **any** finite abelian group $G$ carrying a valid $n$-tuple $g$ with no order-2 differences ($2(g_i - g_j) \neq 0$ for all $i \neq j$):
   - $n = 2$: $|G| \ge 3$ (sharp: $\mathbb{Z}/3\mathbb{Z}$);
   - $n = 3$: $|G| \ge 7$ (sharp: $\{0, 1, 3\} \subseteq \mathbb{Z}/7\mathbb{Z}$);
   - $n \ge 4$: $|G| \ge 2^{n-1} + 2(n-1)$ (sharp at $n = 4$: $2^3 + 6 = 14$, attained by $\{0, 1, 4, 6\} \subseteq \mathbb{Z}/14\mathbb{Z}$).

4. **Iterated 2-Torsion Quotient Reduction & Universal Non-Elementary-2 Abelian Gap (`iterated_two_torsion_reduction`, `non_elem2_abelian_gap`, `cyclic_min_modulus_three`, `cyclic_min_modulus_four`)**:
   - For **every** finite abelian group $G$ and valid $n$-tuple ($n \ge 1$), there exist $1 \le t \le n$, a subgroup $V \le G$ of order $2^{n-t}$, and a valid $t$-tuple $h : \operatorname{Fin} t \to G/V$ with no order-2 differences.
   - Consequently, for **every** finite abelian group $G$ and valid $n$-tuple ($n \ge 3$):
     $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; |G| \ge \min\!\bigl(3 \cdot 2^{n-2},\; 2^{n-1} + 2(n-1)\bigr).$$
   - Immediate 3-line corollaries give conceptual, zero-casework proofs of Conjecture 1 at $n = 3$ ($N \ge 6$) and $n = 4$ ($N \ge 12$).

### 1.3 Honest Scope Boundary

This work does **not** prove the full Conjecture 1 ($N \ge 2^n - 2^{\lfloor \log_2 n \rfloor}$). Closing the remaining constant factor between $2^{n-1} + \Omega(2^{n-1} n^{-3/2} (\ln n)^{-1/2})$ and $2^n - 2^{\lfloor \log_2 n \rfloor}$ remains open.

---

## 2. Complete Mathematical Proofs

Set $m := n - 1 \ge 2$. Given a valid $(m+1)$-tuple $g : \operatorname{Fin}(m+1) \to G$, define translated differences $a_j := g_{j+1} - g_0$ for $j \in \operatorname{Fin} m$ and the subset-sum map $\Phi(S) := \sum_{j \in S} a_j$ for $S \subseteq \operatorname{Fin} m$.

### 2.1 Universal Rival-Multiplicity Criterion & Master Level-Drop Theorem

**Lemma 1 (`no_valid_relation`).** *No nonzero $d : \operatorname{Fin} m \to \mathbb{Z}$ satisfying $d_j \ge -1$ for all $j$, $\sum_{j} d_j \le 1$, and $\sum_j d_j a_j = 0$ exists.*

*Proof.* Set $k_{j+1} := d_j + 1 \ge 0$ and $k_0 := 1 - \sum_j d_j \ge 0$. Then $\sum_{i=0}^m k_i = 1 + m$ and
$$\sum_{i=0}^m k_i g_i - \sum_{i=0}^m g_i = \left(-\sum_j d_j\right) g_0 + \sum_j d_j g_{j+1} = \sum_j d_j a_j = 0.$$
By `ValidTuple g`, $k_{j+1} = 1$, hence $d_j = 0$ for all $j$. $\square$

Applying Lemma 1 to $d = \mathbf{1}_A - \mathbf{1}_B$ with $|A| \le |B|$ recovers **dissociation** (`ssum_injective`): $\Phi$ is injective on $\mathcal{P}(\operatorname{Fin} m)$, so $\Sigma := \operatorname{im}(\Phi)$ has $|\Sigma| = 2^m \le |G|$.

**Theorem 2 (Master Level-Drop Theorem, `level_drop`).** *For any $i \in \operatorname{Fin} m$ and any $S, T \subseteq \operatorname{Fin} m \setminus \{i\}$, if $2a_i + \Phi(S) = \Phi(T)$, then $|T| \le |S|$.*

*Proof.* Suppose for contradiction that $|T| \ge |S| + 1$. Set $d_j := 2\mathbf{1}_{j=i} + \mathbf{1}_{j \in S} - \mathbf{1}_{j \in T}$. Then $d_j \ge -1$ for all $j$, $\sum_j d_j = 2 + |S| - |T| \le 1$, $\sum_j d_j a_j = 2a_i + \Phi(S) - \Phi(T) = 0$, and $d_i = 2 \neq 0$, contradicting Lemma 1. $\square$

Also (`two_smul_ne_one_smul`), $2a_i + \Phi(S) \neq a_i + \Phi(T)$ for all $S, T \subseteq \operatorname{Fin} m \setminus \{i\}$.

### 2.2 Layer Decomposition & Weight Telescoping

For each $i \in \operatorname{Fin} m$, let $\mathcal{H}_i := \{S \subseteq \operatorname{Fin} m : i \notin S\}$, $H_i := \Phi(\mathcal{H}_i)$, and $L_k^{(-i)} := \{\Phi(S) : S \in \mathcal{H}_i,\; |S| = k\}$ ($0 \le k < m$). Define:
$$A_i := \{S \in \mathcal{H}_i : 2a_i + \Phi(S) \notin H_i\}, \qquad B_i := \{T \in \mathcal{H}_i : \Phi(T) - 2a_i \notin H_i\}.$$

1. **Exit cardinality bound (`card_exitSubsets_le_excess`)**: By `two_smul_ne_one_smul`, for $S \in A_i$ we have $2a_i + \Phi(S) \notin \Sigma$. Injectivity gives $|A_i| \le |G \setminus \Sigma| = |G| - 2^m$.
2. **Bijection on interior (`exit_entry_card_and_weight`)**: Translation by $+2a_i$ restricts to a bijection between $\mathcal{H}_i \setminus A_i$ and $\mathcal{H}_i \setminus B_i$. Hence $|A_i| = |B_i|$ and
   $$\sum_{S \in \mathcal{H}_i \setminus A_i} (|S| - |\sigma_i(S)|) = \sum_{T \in B_i} |T| - \sum_{S \in A_i} |S| =: \Delta_i.$$
3. **Weight telescoping (`layer_exit_sum_le_weight_drop`, `layer_exit_sum_le`)**: Every $S \in \mathcal{H}_i$ with $2a_i + \Phi(S) \notin L_{|S|}^{(-i)}$ either belongs to $A_i$ or has $|\sigma_i(S)| \neq |S|$. By Theorem 2, $|\sigma_i(S)| \le |S|$, so $|\sigma_i(S)| \neq |S|$ implies $|S| - |\sigma_i(S)| \ge 1$. Summing over $k < m$:
   $$\sum_{k=0}^{m-1} \bigl|(2a_i + L_k^{(-i)}) \setminus L_k^{(-i)}\bigr| \le |A_i| + \Delta_i.$$

### 2.3 The $d$-to-1 Erdős–Moser Variance Inequality

**Theorem 3 (`erdos_moser_d_to_one`).** *Let $c : \operatorname{Fin} m \to \mathbb{Z}$ and $d \ge 1$ be integers such that every integer $v \in \mathbb{Z}$ has at most $d$ subsets $S \subseteq \operatorname{Fin} m$ with $\sum_{j \in S} c_j = v$. Assume $4d \le 3 \cdot 2^m$. Then*
$$\sum_{j=0}^{m-1} c_j^2 \ge \frac{4^m}{8 d^2}.$$

*Proof.* Set $V := \sum_{j} c_j^2$ and $S_{\mathrm{tot}} := \sum_j c_j$. By the hypercube variance identity (`hypercube_variance_identity`),
$$\sum_{S \subseteq \operatorname{Fin} m} \bigl(2 \sum_{j \in S} c_j - S_{\mathrm{tot}}\bigr)^2 = 2^m V.$$
For any $r \ge 0$, at most $d \cdot r$ subsets satisfy $|2\sum_{j \in S} c_j - S_{\mathrm{tot}}| < r$. By the discrete layer-cake formula (`sq_ge_layer_cake`, `layer_cake_weighted_sum`) with $R := \lfloor 2^m / d \rfloor$,
$$2^m V \ge \sum_{r=1}^{R} (2r - 1)(2^m - d r) = 2^m R^2 - \frac{d R(R+1)(4R-1)}{6}.$$
Writing $2^m = d(R + \theta)$ with $\theta \in [0, 1)$ and $R + \theta \ge 4/3$, an elementary polynomial bound (`poly_eighth_bound`) gives $6(R + \theta) R^2 - R(R+1)(4R-1) \ge \frac{3}{4}(R + \theta)^3$, whence $V \ge \frac{(R+\theta)^2}{8} = \frac{4^m}{8 d^2}$. $\square$

### 2.4 Fourier Analysis on Finite Abelian Groups

For $\psi \in \widehat{G} = \operatorname{AddChar} G \,\mathbb{C}$ and $X \subseteq G$, set $\widehat{X}(\psi) := \sum_{x \in X} \psi(x)$.
1. **Shift-difference identity (`fourier_shift_diff_card`)**: $|G| \cdot |(t + X) \setminus X| = \sum_{\psi \in \widehat{G}} (1 - \operatorname{Re}\psi(t))\, |\widehat{X}(\psi)|^2$.
2. **Parallelogram layer inequality (`parallelogram_layer_sum`)**: $\Phi_2(\psi) := \sum_{k=0}^m |\widehat{L_k}(\psi)|^2 \le 4 \sum_{k=0}^{m-1} |\widehat{L_k^{(-i)}}(\psi)|^2$, with Parseval sum $\sum_\psi \Phi_2(\psi) = |G| \cdot 2^m$ and pointwise bound $\Phi_2(\psi) \le \binom{2m}{m}$.
3. **Character cosine-sum lower bound (`char_cos_sum_lower_bound`)**: For $\psi$ with $\chi(x) := \psi(2x) \not\equiv 1$, put $d := |\ker(\chi)|$ and $q := |\operatorname{im}(\chi)| \ge 2$ ($qd = |G|$). Lifting $\chi(a_j) = e^{2\pi i c_j / q}$ ($|c_j| \le q/2$) gives a $d$-to-1 subset-sum map; assuming $2|G| < 3 \cdot 2^m$, we have $4d \le 2|G| < 3 \cdot 2^m$, so Theorem 3 and $1 - \cos(2\pi c/q) \ge 8c^2/q^2$ give
   $$\sum_{i=0}^{m-1} (1 - \operatorname{Re}\psi(2a_i)) \ge \frac{8}{q^2} \cdot \frac{4^m}{8 d^2} = \frac{4^m}{|G|^2}.$$
4. **Unified Fourier–Moser exit bound (`abelian_fourier_exit_sum_ge`, `abelian_fourier_gap_raw`)**: When $B := |\{\psi : \psi(2\cdot -) \equiv 1\}| \le 2$, $m \ge 8$, and $2|G| < 3 \cdot 2^m$, using $4\binom{2m}{m} \le 4^m$ (`four_mul_central_binom_le`) yields
   $$\sum_{i=0}^{m-1} (|A_i| + \Delta_i) \ge \frac{2^m}{18}.$$

### 2.5 Quadratic Gap and Sharpened Chernoff–MGF Gap

- **Quadratic bound (`abelian_quadratic_gap_of_badChars_le_two`)**: $\Delta_i \le (m-1)|A_i| \le (m-1)(|G| - 2^m)$ gives $2^m \le 18 m^2 (|G| - 2^m)$.
- **Sharpened Chernoff–MGF bound (`abelian_mgf_gap_of_badChars_le_two`)**: Using $\cosh u \le e^{u^2/2}$ (`cosh_le_exp_half_sq`),
  $$\sum_{S \in \mathcal{H}_i} \exp\!\bigl(t (|S| - (m-1)/2)\bigr) \le 2^{m-1} \exp\!\bigl((m-1)t^2/8\bigr).$$
  Applying Jensen's inequality (`convexOn_exp`) to $A_i$ and $B_i$, monotonicity of $x \ln(2^{m-1}/x)$ (`mul_log_div_mono`), and $t := \sqrt{8 L / m}$ with $L := \ln(2^{m-1}/E_0) < 6 \ln(m+1)$ contradicts $\sum_i (|A_i| + \Delta_i) \ge 2^m / 18$ whenever $|G| < 2^m + \frac{2^m}{72 m \sqrt{m \ln(m+1)}}$ ($m \ge 12$; small $2 \le m \le 11$ hold automatically from $|G| \ge 2^m + 1$). $\square$

### 2.6 Sharp No-Order-2-Difference Linear Gap & Iterated 2-Torsion Quotient Reduction

1. **No-order-2-difference bounds**: Assuming $2(g_i - g_j) \neq 0$ for all $i \neq j$:
   - $n = 2$: $\{0, a_0, -a_0\}$ has cardinality $3$.
   - $n = 3$: $\{0, a_0, a_1, -a_0, -a_1, a_0 - a_1, a_1 - a_0\}$ has cardinality $7$ (by Lemma 1 + hypothesis).
   - $n \ge 4$: $\Sigma$, $U = \{2a_i\}$, and $W = \{P - 2a_i\}$ ($P = \Phi(\operatorname{Fin} m)$) are pairwise disjoint (Theorem 2 rules out $U \cap \Sigma$, complementation rules out $W \cap \Sigma$, and Lemma 1 with $d_k = 2\mathbf{1}_{k=i} + 2\mathbf{1}_{k=j} - 1$ rules out $U \cap W$ for $m \ge 3$), giving $|\Sigma \sqcup U \sqcup W| = 2^m + 2m \le |G|$.
2. **Iterated 2-Torsion Quotient Reduction (`iterated_two_torsion_reduction`)**: If $2(g_i - g_j) = 0$ ($i \neq j$), put $H := \{0, g_i - g_j\}$ ($|H| = 2$); deleting $g_i$ yields a valid $(n-1)$-tuple in $G/H$. Inducting on $n$ and lifting via `(G ⧸ H) ⧸ W ≃+ G ⧸ V` gives $1 \le t \le n$, $V \le G$ with $|V| = 2^{n-t}$, and a valid $t$-tuple in $G/V$ with no order-2 differences.
3. **Universal Non-Elementary-2 Gap (`non_elem2_abelian_gap`)**: If $|G| = 2^{n-1}$, `diff_two_smul_eq_zero_of_card_eq` forces $2x = 0$ for all $x \in G$. Otherwise $|G| = |G/V| \cdot 2^{n-t}$, and checking $t = 1, 2, 3$ and $t \ge 4$ yields $|G| \ge \min(3 \cdot 2^{n-2}, 2^{n-1} + 2(n-1))$. $\square$

---

## 3. Separate Audits: Lean 4 Kernel Correctness vs. Literature Originality

- **Lean 4 Kernel Verification**: Verified on `Lean 4.37.0-rc1` (`0b77e12952ad39077d80d8bd6b66d601f225c321`) + `mathlib4` (`8ec7bd8e5f837ab7e335374928e18341c4e9f385`). Exit code 0, 0 errors, 0 warnings, 0 `sorry`/`admit`/`sorryAx`. All 17 audited theorems depend strictly on `[propext, Classical.choice, Quot.sound]` (see [`VERIFICATION.txt`](VERIFICATION.txt)).
- **Literature Originality Audit (2026-11-27)**: Checked against `arXiv:2607.08366`, `OSF 10.17605/OSF.IO/C58Q9`, `jarfo/min-modulus` (commit `e7c78dd6`), and `google-deepmind/formal-conjectures` PRs. No prior paper, preprint, or PR establishes any super-constant gap above $2^{n-1}$ for cyclic or odd-order abelian groups or the iterated 2-torsion quotient reduction.

---

## Addendum (v1.1): Conjecture 1 at $n = 5$

**Theorem (`cyclic_min_modulus_five`, `MinModulusGapN5.lean`).** If $N > 0$ and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is a valid 5-subset, then $N \ge 28$. Fonollosa's Main Theorem shows $\{0, 1, 3, 7, 15\}$ is valid mod $28$, so the bound is sharp.

**Proof.**

1. *Reduction to four moduli.* By `non_elem2_abelian_gap` with $n = 5$, either $N = 16$ and $2x = 0$ for every $x \in \mathbb{Z}/16\mathbb{Z}$, which fails at $x = 1$, or $N \ge \min(3 \cdot 2^3,\, 2^4 + 8) = 24$. It remains to rule out $N \in \{24, 25, 26, 27\}$.

2. *Normal form.* A valid 5-subset gives an injective valid tuple $g : \mathrm{Fin}\,5 \to \mathbb{Z}/N\mathbb{Z}$ (`isValidMod_to_validTuple`). Validity does not depend on the order of the entries (`validTuple_comp_perm`), so sort the entries by `ZMod.val`: $v_0 < v_1 < \dots < v_4 < N$. Put $b_i = v_i - v_0$, so $0 < b_1 < b_2 < b_3 < b_4 < N$.

3. *Witness.* Suppose $k_1, \dots, k_4 \ge 0$ satisfy $\sum k_i \le 5$, $(k_1, \dots, k_4) \ne (1, 1, 1, 1)$ and $\sum k_i b_i \equiv \sum b_i \pmod N$. Put $k_0 = 5 - \sum k_i$. Then $K = (k_0, k_1, \dots, k_4)$ has $\sum K_i = 5$ and
   $$\sum_i K_i g_i = 5 g_0 + \sum_{i \ge 1} k_i b_i = 5 g_0 + \sum_{i \ge 1} b_i = \sum_i g_i,$$
   but $K$ is not all ones. That contradicts validity (`not_isValidMod_five`).

4. *Exhaustive check.* The Boolean function `check N` loops over all sorted $(b_1, \dots, b_4)$ and searches the 125 candidate patterns $(k_1, \dots, k_4)$. The lemmas `allLT_eq_true`, `exLT_eq_true`, `check_spec` and `good_spec` turn `check N = true` into the hypothesis of step 3 for every sorted tuple. The facts `check 24 = true`, …, `check 27 = true` (8,855 + 10,626 + 12,650 + 14,950 = 47,081 tuples) are proved by `decide +kernel`: the Lean kernel evaluates the checker itself. No `native_decide` is used, so `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`. $\blacksquare$

The whole file elaborates in about one minute on a laptop.

---

## Addendum (v1.2): Conjecture 1 at $n = 6$

**Theorem (`cyclic_min_modulus_six`, `MinModulusGapN6.lean`).** If $N > 0$ and $A \subseteq \mathbb{Z}/N\mathbb{Z}$ is a valid 6-subset, then $N \ge 60$. This is sharp, since $\{0, 1, 3, 7, 15, 31\}$ is valid mod $60$.

**Proof.**

1. *Reduction.* `non_elem2_abelian_gap` with $n = 6$ gives $N \ge \min(48, 42) = 42$ (the elementary-2 branch $N = 32$ fails at $x = 1$). It remains to rule out $N = 42, \dots, 59$.
2. *Normal form.* As for $n = 5$: sort, translate, and write the differences $0 < b_1 < \dots < b_5 < N$.
3. *Hereditary invalidity.* Call a list $l$ of $m$ differences invalid in its own size (`Inv`) if some multiplicities $k$ with $\sum k \le m + 1$, not all $1$, satisfy $\sum k_i b_i \equiv \sum b_i$. If $l$ is invalid, then so is $y :: l$: use multiplicity $1$ for $y$ (`Inv.cons`). For the full list ($m = 5$), a witness gives a size-6 multiset other than the all-ones one with the same sum, which contradicts validity (`not_isValidMod_six`).
4. *Pruned search.* `search` adds $b_1, b_2, \dots$ in increasing order and stops extending a prefix once `inv` finds it invalid. `inv` only tries multiplicity $\ne 1$ for the newest entry, since $k = 1$ would already have pruned the parent. By `search_zero`, `search_succ` and `check_spec`, `check N = true` implies that every sorted 5-tuple is invalid. About 7.2 million nodes are visited over the 18 moduli.
5. *Evaluation.* In v1.2, the 18 facts `check N = true` were proved by `native_decide`. **Update (v2.0+):** All 18 `native_decide` calls were subsequently eliminated via unit-scaling symmetry reduction and pure-kernel refutation certificates (`MinModulusGapN6Core.lean`, `MinModulusGapN6CertA/B/C.lean`), so `cyclic_min_modulus_six` now depends strictly on `[propext, Classical.choice, Quot.sound]` with zero `native_decide`. $\blacksquare$

---

## Addendum (v3.0.0): Unconditional Constant-Factor Lower Bounds $\frac{9}{8}\cdot 2^{n-1}$ and $\frac{5}{4}\cdot 2^{n-1}$

In v3.0.0 (`MinModulusGapConst.lean` and `MinModulusGapFiveFourths.lean`, bringing the repository to **89** kernel-verified declarations across 16 library modules with zero `sorry` and zero `native_decide`), we break the $1/\sqrt{n-1}$ asymptotic barrier and establish the **first unconditional constant-factor exponential-gap lower bound** across all non-elementary-2 finite abelian groups ($n \ge 2$) and all cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$).

### 1. Global Orbit Potential and the $\frac{9}{8}\cdot 2^{n-1}$ Bound (`MinModulusGapConst.lean`)

1. **Multi-Step Level-Drop (`multi_step_level_drop`)**: For any $L \ge 1$ and $S, T \subseteq \operatorname{Fin} m$, if $\Phi(S) + (L + 1)a_i = \Phi(T)$, then $|T| \le |S| + L - 1$ (from Lemma 1 with $d_j = (L+1)\mathbf{1}_{j=i} + \mathbf{1}_{j \in S} - \mathbf{1}_{j \in T}$).
2. **Global Orbit Potential (`orbitPot`)**: Set $W_1(\Phi(S)) = |S|$ on $\Sigma$ and $W_1(z) = W_1(z - k a_i) + (k - 1)$ on $E = G \setminus \Sigma$, where $k \ge 1$ is minimal with $z - k a_i \in \Sigma$ (or $0$ on all-$E$ orbits).
3. **Exact $|A_i|$ Cancellation (`card_strictDropSubsets_le_excess`)**: Telescoping $\sum_{z \in G} (W_1(z + a_i) - W_1(z)) = 0$ yields $0 \le (|A_i| - |D_i|) + (|E| - |A_i|) = |E| - |D_i|$, i.e., $|D_i| \le |E|$. Combining with $|A_i| \le |E|$ and Bollobás's $|C_i| \le 2^{m-2}$ gives $2^{m-1} = |A_i| + |C_i| + |D_i| \le 2^{m-2} + 2|E|$, hence $9\cdot 2^{n-1} \le 8|G|$ (`non_elem2_abelian_nine_eighths_gap`, `cyclic_min_modulus_nine_eighths_gap`).

### 2. Refined Five-Way Potential, $Q_{00}$ Forcing, and the $\frac{5}{4}\cdot 2^{n-1}$ Bound (`MinModulusGapFiveFourths.lean`)

1. **Iterated 2-Torsion Reduction**: Using `iterated_two_torsion_reduction`, reduce (preserving $|G|/2^{n-1}$ exactly) to `NoTwoTorsionDiff g` ($\forall r \neq s,\; 2(g_r - g_s) \neq 0$). Cases $n = 2, 3, 4$ already satisfy $|G| \ge \frac{3}{2}\cdot 2^{n-1}$.
2. **Master Inequalities A & B (`master_ineq_A`, `master_ineq_B`)**: Partitioning $\mathcal{H}_i$ into `(CD1, D2, A1p, A1le, Age2)` refines `orbitPot` to $|D_1| + 2|D_2| + |A_1^{\le 0}| \le |E|$ (`weighted_orbit_pot_le_excess`), while disjointness of $\{2a_i + \Phi(S) : S \in A_i\}$ and $\{3a_i + \Phi(S) : S \in A_{\ge 2}\}$ gives $|A_1^+| + |A_1^{\le 0}| + 2|A_{\ge 2}| \le |E|$ (`disjoint_holes_le_excess`). Combining gives:
   $$2^m \le 2|CD_1| + |A_1^+| + 2|E| \quad (\text{Master A}), \qquad 2^m + 2|A_{\ge 2}| \le 2|CD_1| + 3|E| \quad (\text{Master B}).$$
3. **Order-4 Bonus (`four_smul_eq_zero_three_halves_gap`)**: If $4a_i = 0$ ($2a_i \neq 0$), then $D_i = \emptyset$ and every exit has length $\ge 2$, yielding the sharp abelian ceiling $3\cdot 2^{n-1} \le 2|G|$.
4. **Symmetric Bollobás, $Q_{00} \subseteq A_{\ge 2}$, and No-4-Clique `(2, 2)`**: Both `CD1Pairs` (drops $\in \{0, 1\}$) and `A1pPairs` ($+3a_i$, rise $+1$) satisfy symmetric Bollobás; every pair $(A, B)$ with $A \neq \emptyset$ forces all $S \in \mathcal{H}_i$ disjoint from $A \cup B$ into `Age2`. When $4a_i \neq 0$ and `NoTwoTorsionDiff g`, any four $(2, 2)$ pairs in `CD1Pairs` have union of size $\le 6$, and a pure-kernel check on `Fin 6` produces a $2+2$ relation violating `no_valid_relation`. Hence at most $3$ pairs of type $(2, 2)$ exist, giving $|CD_1| \le \frac{11}{32}\cdot 2^{m-1}$ and $|A_1^+| \le \frac{5}{16}\cdot 2^{m-1}$, and Master A/B close **$5\cdot 2^{n-1} \le 4|G|$** (`non_elem2_abelian_five_fourths_gap`, `cyclic_min_modulus_five_fourths_gap`, `odd_order_abelian_five_fourths_gap`). $\blacksquare$

---

## Addendum (v4.0.0): Breaking the $\frac{81}{64}$ Single-Direction Barrier via Multi-Direction Coupling ($\frac{4}{3}\cdot 2^{n-1}$)

In v4.0.0 (`MinModulusGapFourThirds.lean`, bringing the repository to **103** kernel-verified declarations across 17 library modules with zero `sorry` and zero `native_decide`), we break through the $\frac{81}{64}$ single-direction saturation ceiling and establish the unconditional multi-direction constant-factor lower bound
$$4 \cdot 2^{n-1} \le 3 |G| \qquad\Bigl(|G| \ge \frac{4}{3}\cdot 2^{n-1}\Bigr)$$
across all non-elementary-2 finite abelian groups ($n \ge 2$), all odd-order finite abelian groups ($n \ge 2$), and all cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **two-thirds** of the gap to the sharp general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$.

### Key Components (`MinModulusGapFourThirds.lean`)

1. **Joint Bollobás (`jointPairs_bollobas`) & Sharpened Master Inequalities (`master_ineq_A'`, `master_ineq_B'`)**:
   Unifying `JointPairs g i := CD1Pairs g i ∪ A1pPairs g i` forms a single disjoint, mutually cross-intersecting Bollobás family on $\operatorname{Fin} m \setminus \{i\}$ ($\sum \binom{|A|+|B|}{|A|}^{-1} \le 1$). Keeping $C_i$ (weight $2$) separate from $D_1$ (weight $1$) gives:
   $$2^m \le 2|C_i| + |D_1| + |A_1^+| + 2|E| \quad (\text{Master A'}), \qquad 2^m + 2|A_{\ge 2}| \le 2|C_i| + |D_1| + 3|E| \quad (\text{Master B'}).$$
2. **Super-Age2 (`super_age2_mem`)**:
   Every pair $(A, B) \in \mathrm{CD1Pairs}$ forces not only $Q_{00}(A, B)$, but every $S \in \mathcal{H}_i$ with $S \cap B = \emptyset$ and $A \not\subseteq S$ into $A_{\ge 2}$ (size $(2^{|A|}-1) 2^{m-1-|A|-|B|}$).
3. **Universal Multi-Direction Shortest-Path Potential `wDist` & $Q_{11}$ Weight-2 Coupling (`wDist_q11_le_excess`, `coupled_q11_q01_ineq`)**:
   When direction $i$ has a `(1, 1)` pair $2a_i + a_u = a_v$ (with $4a_i \neq 0$), a universal shortest-path potential `wDist : G → ℕ` weighted across $\{a_i, a_v\}$ yields $2|Q_{11}| + |D_1 \cap Q_{01}| + 2|D_2 \cap Q_{01}| + |A_1^{\le 0} \cap Q_{01}| \le |E|$. Coupled with `disjoint_holes_le_excess` and the reduced joint Bollobás bound on $Q_{01}$ (`card_q01_weighted_le_seven_thirtyseconds`: $32(2|C\cap Q_{01}| + |D_1\cap Q_{01}| + |A_1^+\cap Q_{01}|) \le 7\cdot 2^{m-1}$), this yields:
   $$7\cdot 2^{m-2} \le 4|E| + 2|Q_{11} \setminus A_i| + 2\bigl(2|C \cap Q_{01}| + |D_1 \cap Q_{01}| + |A_1^+ \cap Q_{01}|\bigr).$$
4. **`i → v` Double-`(1, 1)` Coupling (`case_both_one_one_four_thirds`)**:
   If direction $i$ has a `(1, 1)` pair $2a_i + a_u = a_v$, switch to direction $v$. If $v$ has no `(1, 1)` pair, the single-direction cases below already give $|G| \ge \frac{4}{3}\cdot 2^m$. If $v$ also has a `(1, 1)` pair $2a_v + a_w = a_z$, then setting $K = \{i, u, v, w, z\}$ ($|K| \le 5$) forces $16|Q_{11} \setminus A_i| \le 3\cdot 2^{m-1}$, closing $171 \cdot 2^m \le 128 |G|$ ($\frac{171}{128} > \frac{4}{3}$).
5. **Single-Direction Closure & Pure-Kernel `Fin 6` Four-Branch Audit (`case_cd1Pairs22_eq_three_four_thirds`)**:
   - `(1, 0)` $\implies \frac{3}{2}$; `(0, 1)` $\implies \frac{11}{8} > \frac{4}{3}$ (`case_zero_one_three_eighths`, caught and strengthened by adversarial red-teaming); `(2, 1)` / `(1, 2)` $\implies \frac{43}{32} > \frac{4}{3}$; `|CD1Pairs22| ≤ 2` $\implies \frac{4}{3}$.
   - For `|CD1Pairs22| = 3`, the union $U$ of the three `(2, 2)` pairs has $|U| \le 6$ (`card_union_three_cd1Pairs22_le_six`). A pure-kernel `decide` check (`checkAll3Cliques6_true`, 404 ordered compatible triples, 0 failures) partitions all triples into 4 branches: `killedTriple6` (188: violates `NoTwoTorsionDiff` or $4a_i \neq 0$), `age2Ok6` (160: `Super-Age2` gives $32|A_{\ge 2}| \ge 11\cdot 2^{m-1} \implies \frac{4}{3}$), `disjointA_clique4` (32) and `orbit0_bound4` (24: both cap $|\mathrm{CD1Pairs33}| \le 4 \implies \frac{683}{512} > \frac{4}{3}$). $\blacksquare$

---

## Addendum (v5.0.0): Exact $(L, D)$ Conservation Law, Universal $2\times 2$ Bollobás Blocks, and Unconditional $\frac{11}{8}\cdot 2^{n-1}$ Lower Bound

In v5.0.0 (`MinModulusGapElevenEighths.lean`, bringing the repository to **117** kernel-verified declarations across 18 library modules with zero `sorry` and zero `native_decide`), we replace `Master A/B` and `Fin 6` casework with a **lossless $(L, D)$ global conservation law** and **universal $2\times 2$ symmetric Bollobás blocks**, proving unconditionally:
$$11 \cdot 2^{n-1} \le 8 |G| \qquad\Bigl(|G| \ge \frac{11}{8}\cdot 2^{n-1} = 1.375 \cdot 2^{n-1}\Bigr)$$
across all non-elementary-2 finite abelian groups ($n \ge 2$), all odd-order finite abelian groups ($n \ge 2$), and all cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **75%** of the gap to the sharp general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ with **zero `Fin 6` casework** and **zero direction switching**.

### Key Components (`MinModulusGapElevenEighths.lean`)

1. **Exact $(L, D)$ Global Conservation Law (`sum_holeLen_le_excess`, `sum_defect_eq_sum_holeLen`)**:
   For any direction $i$ with $2a_i \neq 0$ and each $S \in \mathcal{H}_i$, let $L(S) \ge 0$ be minimal with $(L(S)+2)a_i + \Phi(S) = \Phi(T(S)) \in \Sigma$ (automatically $T(S) \in \mathcal{H}_i$), and define the level defect $\Delta(S) := (|S| + L(S)) - |T(S)| \ge 0$ (nonnegative by `level_drop` / `multi_step_level_drop`). Since $T$ permutes $\mathcal{H}_i$ and the $L(S)$ hole steps are pairwise disjoint in $E = G \setminus \Sigma$:
   $$\sum_{S \in \mathcal{H}_i} \Delta(S) = \sum_{S \in \mathcal{H}_i} L(S) \le |G| - 2^m.$$
2. **Universal $2\times 2$ Symmetric Bollobás Blocks (`gridBlock_bollobas`)**:
   For every $(L_0, D_0) \in \mathbb{N}^2$, the four classes $\{L_0, L_0+1\} \times \{D_0, D_0+1\}$ form a single disjoint, mutually cross-intersecting symmetric Bollobás family on $\operatorname{Fin} m \setminus \{i\}$ (since $k + \delta = (L+2) + (D-L) = D + 2$ is independent of $L$).
3. **Sharp Small-Order Ceiling Theorems**:
   - `three_smul_eq_zero_three_halves_gap`: $3a_i = 0 \implies 3\cdot 2^m \le 2|G|$ ($\frac{3}{2}$).
   - `four_smul_eq_zero_three_halves_gap`: $4a_i = 0 \implies 3\cdot 2^m \le 2|G|$ ($\frac{3}{2}$, from v3.0.0).
   - `five_smul_eq_zero_fifteen_eighths_gap`: $5a_i = 0 \implies 15\cdot 2^m \le 8|G|$ ($\frac{15}{8} > \frac{3}{2}$).
4. **Complete 5-Case Classification for $\operatorname{ord}(a_i) \ge 6$**:
   - `(1, 0)` in $(0, 1)$ ($2a_i + a_u = 0$) $\implies \frac{3}{2}$ (`case_one_zero_three_halves`);
   - `(0, 1)` in $(1, 0)$ ($3a_i = a_u$) $\implies \frac{23}{16} = 1.4375$ (`case_three_smul_eq_diff_twentythree_sixteenths`);
   - `(1, 1)` in $(1, 1)$ ($3a_i + a_u = a_v$) $\implies \frac{3}{2}$ (`case_three_smul_one_one_three_halves`: $Q_{10}$ has $L = 1$ and $Q_{00}$ has $L \ge 3$);
   - `(1, 1)` in $(0, 0)$ ($2a_i + a_u = a_v$) $\implies \frac{11}{8}$ (`case_two_smul_one_one_eleven_eighths`: $Q_{00}$ has $L \ge 2$ with $|Q_{00} \cap (2,0)| \le \frac{1}{8}$, $Q_{11}$ has $\Delta \ge 2$ with $|Q_{11} \cap (0,2)| \le \frac{1}{8}$, and $|Q_{01} \cap B(0,0)| \le \frac{1}{8}$, giving $\frac{5+5+2}{8} = \frac{12}{8}$ on $2|E|/2^{m-1}$);
   - No small pairs in $B(0, 0)$ ($|A| + |B| \ge 3$) $\implies \frac{11}{8}$ (`case_no_small_b00_eleven_eighths`: exact 5-block integer dual certificate $192 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) \le 320$, strictly incorporating the true $|\delta| = 3$ supremum $\binom{7}{5}/128 = 21/128$ via `choose_diff_three_le_21_128`). $\blacksquare$

---

## Addendum (v6.0.0): Breaking Past $1.4$ ($\frac{45}{32}\cdot 2^{n-1} = 1.40625\cdot 2^{n-1}$), Arbitrary-Difference Small-Order Ceilings & Local Subgroup Packing

In v6.0.0 (`MinModulusGapSubgroupPacking.lean` and `MinModulusGapFortyFiveThirtySeconds.lean`, bringing the repository to **134** kernel-verified declarations across 20 library modules with zero `sorry` and zero `native_decide`), we break past $1.4$ and establish the unconditional constant-factor lower bound
$$45 \cdot 2^{n-1} \le 32 |G| \qquad\Bigl(|G| \ge \frac{45}{32}\cdot 2^{n-1} = 1.40625 \cdot 2^{n-1}\Bigr)$$
across all non-elementary-2 finite abelian groups ($n \ge 2$), all odd-order finite abelian groups ($n \ge 2$), and all cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **81.25%** of the gap to the sharp general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ with zero direction switching and zero new `Fin 6` casework.

### Key Components

1. **Upgraded `(1, 1)` Direction (`case_two_smul_one_one_twentythree_sixteenths`) $\implies \frac{23}{16} = 1.4375$**:
   - On $Q_{00}$ ($L \ge 2$), applying the reduced $2\times 2$ block `{(2, 0), (2, 1), (3, 0)}` on $U_3 = \operatorname{Fin} m \setminus \{i, u, v\}$ (with injectivity proved in 3 lines via `ssum_injective`, and exception $4a_i = a_u$ closed directly via $L = 2, \Delta = 1 \implies L + \Delta = 3$) upgrades $\sum_{Q_{00}} (L + \Delta)$ from $\frac{5}{8}h$ to $\frac{6}{8}h$.
   - Symmetrically on $Q_{11}$ ($\Delta \ge 2$), the reduced block `{(0, 2), (1, 2), (0, 3)}` (with $3a_i + a_u = 0$ impossible and $3a_i + a_v = 0$ closed via $L = 1, \Delta = 2$) upgrades $\sum_{Q_{11}} (L + \Delta)$ to $\frac{6}{8}h$.
   - Combined with $\sum_{Q_{01}} (L + \Delta) \ge \frac{2}{8}h$, this yields $2|E|/h \ge \frac{14}{8} = \frac{7}{4}$, i.e., $23 \cdot 2^m \le 16 |G|$ with zero direction switching.
2. **Upgraded No-Small-Pairs Branch (`case_no_small_b00_fortyfive_thirtyseconds`) $\implies \frac{45}{32} = 1.40625$**:
   - Reusing `card_cd1Pairs22_le_three` ($\le 3$ pairs of type $(2, 2)$ in `GridPairs g i 0 0`, all remaining pairs having $|A| + |B| \ge 6$ with ratio $\le 5/16$) gives $c(0, 0) \le \frac{5}{16} h w(0, 0) + \frac{1}{32} h$.
   - Plugging into the exact 5-block integer dual $160 B(0,0) + 43 B(0,1) + 21 B(0,2) + 43 B(1,0) + 21 B(2,0) \le 288$ yields total penalty $\le 304 h$, giving $208 h \le 256 |E|$, i.e., $45 \cdot 2^m \le 32 |G|$ (and $\frac{23}{16}$ whenever no $(2, 2)$ pair lies in $(0, 0)$).
3. **Arbitrary-Difference Small-Order Ceilings & Local Subgroup Packing (`MinModulusGapSubgroupPacking.lean`)**:
   - `reanchor_difference`, `order_three_diff_three_halves_gap` ($\frac{3}{2}$), `order_four_diff_three_halves_gap` ($\frac{3}{2}$), `order_five_diff_fifteen_eighths_gap` ($\frac{15}{8} = 1.875 > \frac{3}{2}$).
   - `local_subgroup_packing_of_lt_two_pow`: $|H_I| < 2^{|I|+1} \implies |H_I| \cdot 2^{m - |I|} \le |G|$.
   - Minimal counterexample structural restrictions: `minimal_counterexample_subgroup_ge_two_pow` ($|H_I| \ge 2^{|I|+1}$), `minimal_counterexample_gen_by_m_sub_one` ($H_{\mathrm{univ} \setminus \{i\}} = \top$), `minimal_counterexample_index_le_two` (index $\le 2$ for any $m - 2$ differences), and `minimal_counterexample_no_large_fiber` (at most $n - 3$ entries in any fiber of a surjective quotient of order $\ge 3$). $\blacksquare$

