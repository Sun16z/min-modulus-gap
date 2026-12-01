# Alignment Guide for `google-deepmind/formal-conjectures`

This document records the exact statement alignment, verified results, and submission checklist for referencing [`Sun16z/min-modulus-gap`](https://github.com/Sun16z/min-modulus-gap) alongside `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

## 1. Token-for-Token Definition Alignment

`MinModulusGap.IsValidMod` in `MinModulusGap.lean` matches the `IsValidMod` predicate in `FormalConjectures/Arxiv/2607.08366/MinModulus.lean` verbatim:

```lean
def IsValidMod {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∀ m : ZMod N → ℕ, ∑ a ∈ A, m a = #A → ∑ a ∈ A, (m a : ZMod N) * a = ∑ a ∈ A, a →
    ∀ a ∈ A, m a = 1
```

## 2. Status Mapping Against Fonollosa Conjecture 1 (`arXiv:2607.08366`)

- **Overall Status of Conjecture 1**: Still **open** in general ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$): unverified computer-assisted searches cover $n \le 7$ (Fonollosa) and $n = 8, 9$ (Sitjar, Nov 2026); pure Lean 4 kernel proofs without `native_decide` cover $n = 3, 4, 5, 6$ in this repository, and we now prove the **unconditional multi-direction constant-factor lower bound** $N \ge \frac{4}{3}\cdot 2^{n-1}$ for all $n \ge 3$ (and $|G| \ge \frac{4}{3}\cdot 2^{n-1}$ for all non-elementary-2 finite abelian groups, $n \ge 2$), breaking through the $\frac{81}{64}$ single-direction saturation barrier.
- **PR Status**: [PR #8416](https://github.com/google-deepmind/formal-conjectures/pull/8416) (v1.0.1 declarations for $n = 3, 4$ and initial lower bound) is approved and awaiting merge. **Do not push further commits to PR #8416**; open a clean **follow-up PR** after PR #8416 merges to add the v4.0.0 upgrades below.
- **Verified Progress & Partial Resolutions** (all 103 declarations audited in `CheckAxioms.lean`; zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

| Scope | Statement Verified | Lean 4 Declaration | File |
| :--- | :--- | :--- | :--- |
| **Universal cyclic constant-factor lower bound ($n \ge 3$)** | $4\cdot 2^{n-1} \le 3N$ (i.e. $\frac{4}{3}\cdot 2^{n-1} \le N$) | `cyclic_min_modulus_four_thirds_gap`, `_real` | `MinModulusGapFourThirds.lean` |
| **Universal non-elem-2 abelian constant-factor bound ($n \ge 2$)** | $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1} \lor 4\cdot 2^{n-1} \le 3|G|$ | `non_elem2_abelian_four_thirds_gap` | `MinModulusGapFourThirds.lean` |
| **Odd-order abelian constant-factor bound ($n \ge 2$)** | $4\cdot 2^{n-1} \le 3|G|$ | `odd_order_abelian_four_thirds_gap` | `MinModulusGapFourThirds.lean` |
| Earlier single-direction $\frac{5}{4}\cdot 2^{n-1}$ bound ($n \ge 2, 3$) | $5\cdot 2^{n-1} \le 4|G|$ (and $5\cdot 2^{n-1} \le 4N$) | `non_elem2_abelian_five_fourths_gap`, `cyclic_min_modulus_five_fourths_gap` | `MinModulusGapFiveFourths.lean` |
| **Order-4 sharp ceiling bonus** | $2a_i \neq 0 \land 4a_i = 0 \implies 3\cdot 2^{n-1} \le 2|G|$ | `four_smul_eq_zero_three_halves_gap` | `MinModulusGapFiveFourths.lean` |
| Intermediate global orbit-potential bound ($n \ge 2, 3$) | $9\cdot 2^{n-1} \le 8|G|$ (and $9\cdot 2^{n-1} \le 8N$) | `non_elem2_abelian_nine_eighths_gap`, `cyclic_min_modulus_nine_eighths_gap` | `MinModulusGapConst.lean` |
| Exact cyclic minimum moduli ($n = 3, 4, 5, 6$) | `IsLeast (ValidModuli n) N` for $N = 6, 12, 28, 60$ | `exact_min_modulus_three` .. `exact_min_modulus_six` | `MinModulusGapUpper.lean` |
| Universal cyclic upper bounds | $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$), $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$) | `fonollosa_upper_bound_sub_four`, `fonollosa_upper_bound_sub_eight` | `MinModulusGapUpper.lean` |
| Exact non-elem-2 abelian ceiling ($n \ge 2$) | $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$ attains $|G| = 3 \cdot 2^{n-2}$ | `sharp_three_halves_non_elem2` | `MinModulusGapHighMult.lean` |
| Infinite family $\frac{3}{2}\cdot 2^{n-1}$ ($1 \le t \le 6$) | $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1} \lor 3\cdot 2^{n-2} \le |G|$ | `two_torsion_reduced_three_halves_gap_le_six` | `MinModulusGapT6.lean` |
| Exact non-elem-2 abelian orders ($n = 2..6$) | Exact minimum order is $3, 6, 12, 24, 48$ | `exact_non_elem2_min_order_le_five`, `exact_non_elem2_min_order_six` | `MinModulusGapUpper.lean`, `MinModulusGapT6.lean` |
| All-$m$ Fourier anti-correlation reduction | $\eta \le 1 - \delta \implies (1 + \delta/8)\cdot 2^m \le |G|$ | `fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap` | `MinModulusGapHighMult.lean` |

## 3. Ready-to-Use Follow-Up PR / Issue Note for `formal-conjectures`

Wait for PR #8416 to merge first, then use the summary below when opening a follow-up PR or comment on `google-deepmind/formal-conjectures`:

```markdown
### Kernel-Verified v4.0.0 Progress on `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`

Repository: https://github.com/Sun16z/min-modulus-gap (v4.0.0, Lean 4.37.0-rc1, Mathlib4 `8ec7bd8e5f`, GitHub Actions CI green, 103 audited declarations across 17 library modules, 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

Using the verbatim `IsValidMod` definition from `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`, we have formalized and kernel-verified:

1. **Unconditional multi-direction constant-factor lower bound $N \ge \frac{4}{3}\cdot 2^{n-1}$** for all $n \ge 3$ in $\mathbb{Z}/N\mathbb{Z}$ and $|G| \ge \frac{4}{3}\cdot 2^{n-1}$ for all non-elementary-2 finite abelian groups ($n \ge 2$) (`cyclic_min_modulus_four_thirds_gap`, `non_elem2_abelian_four_thirds_gap`, `odd_order_abelian_four_thirds_gap`), breaking through the $\frac{81}{64}$ single-direction saturation ceiling via Joint Bollobás (`CD1Pairs ∪ A1pPairs`), `Super-Age2`, universal multi-direction shortest-path potential `wDist`, `i → v` double-`(1, 1)` coupling, and a pure-kernel `Fin 6` four-branch audit (upgrading the v3.0.0 $\frac{9}{8}$ and $\frac{5}{4}$ bounds), plus the sharp $\frac{3}{2}\cdot 2^{n-1}$ bound whenever an order-$4$ difference exists (`four_smul_eq_zero_three_halves_gap`).
2. **Exact cyclic equalities** $N_{\min}(3) = 6$, $N_{\min}(4) = 12$, $N_{\min}(5) = 28$, and $N_{\min}(6) = 60$ (`exact_min_modulus_three` through `exact_min_modulus_six`) with zero `native_decide`, together with universal upper bounds $2^n - 4$ ($n \ge 4$) and $2^n - 8$ ($n \ge 8$).
3. **Exact $\frac{3}{2}\cdot 2^{n-1}$ algebraic ceiling** for general non-elementary-2 finite abelian groups (`sharp_three_halves_non_elem2`), exact minimum orders $3, 6, 12, 24, 48$ for $n = 2..6$, and an infinite-family $\frac{3}{2}\cdot 2^{n-1}$ lower bound for all $n \ge 2$ with $2$-torsion quotient reduction length $1 \le t \le 6$ (`two_torsion_reduced_three_halves_gap_le_six`).
4. **All-$m$ Fourier anti-correlation reduction** (`fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap`).

Note: Full Conjecture 1 in $\mathbb{Z}/N\mathbb{Z}$ ($2^n - 2^{\lfloor \log_2 n \rfloor}$) remains open in general (exhaustively searched without formal verification through $n \le 9$, formally verified in Lean 4 through $n \le 6$).
```

## 4. Submission Checklist (OSF Preprints / arXiv)

1. Upload `paper/min_modulus_gap.tex` to [Overleaf](https://www.overleaf.com/) (or compile with `pdflatex`) to generate the clean PDF and visually verify Table 1 and page breaks.
2. **For OSF Preprints** (fastest, no endorser needed, instant DOI): create a preprint at OSF Preprints, upload the compiled PDF, link `https://github.com/Sun16z/min-modulus-gap`, and select subject `Mathematics -> Discrete Mathematics and Combinatorics`.
3. **For arXiv (`math.CO`)**: submit `paper/min_modulus_gap.tex` directly as TeX source (no external `.sty` or image files required), list primary class `math.CO` and secondary `math.NT` / `cs.LO`, and link the GitHub repository in the Comments field.
4. After publishing, add the DOI or arXiv link to `README.md` and submit the follow-up PR on `google-deepmind/formal-conjectures` once PR #8416 merges.
