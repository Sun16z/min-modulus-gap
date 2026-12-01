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

- **Overall Status of Conjecture 1**: Still **open** in general ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$): unverified computer-assisted searches cover $n \le 7$ (Fonollosa) and $n = 8, 9$ (Sitjar, Nov 2026); pure Lean 4 kernel proofs without `native_decide` now cover $n = 3, 4, 5, 6$ in this repository.
- **PR Status**: [PR #8416](https://github.com/google-deepmind/formal-conjectures/pull/8416) (v1.0.1 declarations for $n = 3, 4$ and initial lower bound) is approved and awaiting merge. Open a **follow-up PR** after PR #8416 merges to add the v2.1 upgrades below.
- **Verified Progress & Partial Resolutions** (all 72 declarations audited in `CheckAxioms.lean`; zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`):

| Scope | Statement Verified | Lean 4 Declaration | File |
| :--- | :--- | :--- | :--- |
| Universal cyclic lower bound ($n \ge 3$) | $2^{n-1} + \dfrac{2^{n-1}}{16\sqrt{n-1}} \le N$ | `cyclic_min_modulus_bollobas_hoeffding_gap` | `MinModulusGapBollobas.lean` |
| Universal non-elem-2 abelian lower bound ($n \ge 3$) | $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1} \lor 2^{n-1} + \dfrac{2^{n-1}}{16\sqrt{n-1}} \le |G|$ | `non_elem2_abelian_bollobas_hoeffding_gap` | `MinModulusGapBollobas.lean` |
| Exact cyclic minimum moduli ($n = 3, 4, 5, 6$) | `IsLeast (ValidModuli n) N` for $N = 6, 12, 28, 60$ | `exact_min_modulus_three` .. `exact_min_modulus_six` | `MinModulusGapUpper.lean` |
| Universal cyclic upper bounds | $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$), $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$) | `fonollosa_upper_bound_sub_four`, `fonollosa_upper_bound_sub_eight` | `MinModulusGapUpper.lean` |
| Exact non-elem-2 abelian ceiling ($n \ge 2$) | $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$ attains $|G| = 3 \cdot 2^{n-2}$ | `sharp_three_halves_non_elem2` | `MinModulusGapHighMult.lean` |
| Infinite family $\frac{3}{2}\cdot 2^{n-1}$ ($1 \le t \le 6$) | $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1} \lor 3\cdot 2^{n-2} \le |G|$ | `two_torsion_reduced_three_halves_gap_le_six` | `MinModulusGapT6.lean` |
| Exact non-elem-2 abelian orders ($n = 2..6$) | Exact minimum order is $3, 6, 12, 24, 48$ | `exact_non_elem2_min_order_le_five`, `exact_non_elem2_min_order_six` | `MinModulusGapUpper.lean`, `MinModulusGapT6.lean` |
| All-$m$ Fourier anti-correlation reduction | $\eta \le 1 - \delta \implies (1 + \delta/8)\cdot 2^m \le |G|$ | `fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap` | `MinModulusGapHighMult.lean` |

## 3. Ready-to-Use Follow-Up PR / Issue Note for `formal-conjectures`

Wait for PR #8416 to merge first, then use the summary below when opening a follow-up PR or comment on `google-deepmind/formal-conjectures`:

```markdown
### Kernel-Verified v2.1 Progress on `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`

Repository: https://github.com/Sun16z/min-modulus-gap (v2.1.0, Lean 4.37.0-rc1, Mathlib4 `8ec7bd8e5f`, GitHub Actions CI green, 72 audited theorems, 0 `sorry`, 0 `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`).

Using the verbatim `IsValidMod` definition from `FormalConjectures/Arxiv/2607.08366/MinModulus.lean`, we have formalized and kernel-verified:

1. **Universal $\Omega(2^{n-1}/\sqrt{n-1})$ lower bound** for all $n \ge 3$ in $\mathbb{Z}/N\mathbb{Z}$ and all non-elementary-2 finite abelian groups (`cyclic_min_modulus_bollobas_hoeffding_gap`, `non_elem2_abelian_bollobas_hoeffding_gap`).
2. **Exact cyclic equalities** $N_{\min}(3) = 6$, $N_{\min}(4) = 12$, $N_{\min}(5) = 28$, and $N_{\min}(6) = 60$ (`exact_min_modulus_three` through `exact_min_modulus_six`) with zero `native_decide`, together with universal upper bounds $2^n - 4$ ($n \ge 4$) and $2^n - 8$ ($n \ge 8$).
3. **Exact $\frac{3}{2}\cdot 2^{n-1}$ algebraic ceiling** for general non-elementary-2 finite abelian groups (`sharp_three_halves_non_elem2`), exact minimum orders $3, 6, 12, 24, 48$ for $n = 2..6$, and an infinite-family $\frac{3}{2}\cdot 2^{n-1}$ lower bound for all $n \ge 2$ with $2$-torsion quotient reduction length $1 \le t \le 6$ (`two_torsion_reduced_three_halves_gap_le_six`).
4. **All-$m$ Fourier anti-correlation reduction** (`fourier_anticorrelation_exact_gap`, `fourier_anticorrelation_delta_gap`) reducing constant-factor exponential gap bounds to a uniform non-trivial Fourier energy bound $\eta \le 1 - \delta$.

Note: Full Conjecture 1 in $\mathbb{Z}/N\mathbb{Z}$ remains open in general (exhaustively searched without formal verification through $n \le 9$, formally verified in Lean 4 through $n \le 6$).
```

## 4. Submission Checklist (OSF Preprints / arXiv)

1. Upload `paper/min_modulus_gap.tex` to [Overleaf](https://www.overleaf.com/) (or compile with `pdflatex`) to generate the clean PDF and visually verify Table 1 and page breaks.
2. **For OSF Preprints** (fastest, no endorser needed, instant DOI): create a preprint at OSF Preprints, upload the compiled PDF, link `https://github.com/Sun16z/min-modulus-gap`, and select subject `Mathematics -> Discrete Mathematics and Combinatorics`.
3. **For arXiv (`math.CO`)**: submit `paper/min_modulus_gap.tex` directly as TeX source (no external `.sty` or image files required), list primary class `math.CO` and secondary `math.NT` / `cs.LO`, and link the GitHub repository in the Comments field.
4. After publishing, add the DOI or arXiv link to `README.md` and submit the follow-up PR on `google-deepmind/formal-conjectures` once PR #8416 merges.
