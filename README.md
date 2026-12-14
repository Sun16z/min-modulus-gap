# $N_{\min}(7) = 124$, Unconditional $\frac{23}{16}\cdot 2^{n-1}$ Lower Bounds, Exact $n = 7$ Non-Elementary-2 Order, Local Subgroup Packing & Exact $(L, D)$ Conservation for the Unique Multiset-Sum Problem

*Lean 4 kernel-verified progress on Conjecture 1 of J. A. R. Fonollosa, [arXiv:2607.08366](https://arxiv.org/abs/2607.08366).*

[![Lean 4 Verification CI](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml/badge.svg)](https://github.com/Sun16z/min-modulus-gap/actions/workflows/lean_ci.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24926640.svg)](https://doi.org/10.5281/zenodo.24926640)

> **Status Update (December 2026):** Fonollosa's minimum-modulus conjecture for cyclic groups has been completely resolved and Lean 4-verified by Robert Renneson ([paper](https://hexagonmath.org/2612.01482v1), [repository](https://github.com/sidequestbob/fonollosa-minimum-modulus)). That paper cites this project's [Zenodo preprint](https://doi.org/10.5281/zenodo.24926640) for the $(23/16) \cdot 2^{n-1}$ lower bound, the kernel-checked proof of $N_{\min}(7) = 124$, and the antipodal-pair projection reduction (Section 1.2, listed among the three prior-work ideas entering the proof). This repository is preserved as a record of those intermediate results.

**Paper (preprint, 7 Dec 2026):** C. H. Hsieh, *A 23/16 · 2^(n−1) Lower Bound and a Kernel-Checked Proof of N_min(7) = 124 for the Unique Multiset-Sum Problem*, Zenodo, [doi:10.5281/zenodo.24926640](https://doi.org/10.5281/zenodo.24926640). The DOI [10.5281/zenodo.24926639](https://doi.org/10.5281/zenodo.24926639) always points to the latest version. LaTeX source: [`paper/min_modulus_gap.tex`](paper/min_modulus_gap.tex).

```bibtex
@misc{hsieh2026minmodulus,
  author    = {Hsieh, Chi Hsien},
  title     = {A $\frac{23}{16}\cdot 2^{n-1}$ Lower Bound and a Kernel-Checked Proof of $N_{\min}(7) = 124$ for the Unique Multiset-Sum Problem},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.24926640},
  url       = {https://doi.org/10.5281/zenodo.24926640}
}
```

This repository contains complete, **Lean 4 kernel-verified** proofs (**258 audited theorems/lemmas** across **68 library targets**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, strictly `[propext, Classical.choice, Quot.sound]`) advancing **Conjecture 1** of José A. R. Fonollosa, *Minimum modulus for the unique multiset-sum problem* ([arXiv:2607.08366](https://arxiv.org/abs/2607.08366), July 2026), formalized in Google DeepMind's [`FormalConjectures/Arxiv/2607.08366/MinModulus.lean`](https://github.com/google-deepmind/formal-conjectures).

## Current research at the even-modulus coupling bound

The axiom audit now lists 258 declarations. The newer structural modules and the
coupling obstruction below extend the v9 results described in the historical overview.

**Reduction to the A-type conjecture (`MinModulusGapReduction.lean`).**
Folding along half-turn pairs (`cyclic_fold`, after Sitjar's antipodal-pair induction)
until none is left turns any valid `n`-subset of `ZMod N` into a half-turn-free valid
`s`-subset of `ZMod M` with `N = 2^k M` and `n = s + k` (`descent`).
Assume the weak A-type conjecture: every half-turn-free valid `s`-subset of `ZMod M`
has `2^s ≤ M + 2` (proved for `s ≤ 7`). Then every valid `n`-subset of `ZMod N`
satisfies Conjecture 1, `2^n ≤ N + 2^⌊log₂ n⌋`, **unless `N = 2^n − 2^j` with
`2^j > n`** (`reduction`). So, conditionally on the A-type conjecture, Conjecture 1 is
equivalent to the absence of counterexamples at these sparse moduli
(`conjecture_of_typeA_and_sparse`). Adding one fold and induction on `n` narrows this to a
**single critical modulus per `n`**: under the weak A-type conjecture, Conjecture 1 holds for all
`n` provided no valid `n`-subset exists modulo `2^n − 2^(⌊log₂ n⌋ + 1)`
(`conjecture_of_typeA_and_critical`). For `n` a power of two there is no critical case at all.
The critical moduli are 24, 56, 120 for `n = 5, 6, 7` (below the proved minima 28, 60, 124),
then 496 for `n = 9` and 1008 for `n = 10`. Sparse moduli come only from half-turn-free endpoints
at `M = 2^s − 1` or `2^s − 2` lifted `k` times. `MinModulusGapMersenneLift` and
`even_construction_no_lift` already rule out over-lifting for the binary and even
canonical endpoints. Computer searches of all half-turn-free endpoints for `s ≤ 6`
found no lift of any endpoint at `M = 2^s − 2`, and lift depths at `M = 2^s − 1`
that never exceed what Conjecture 1 allows. For `s = 7` there is no half-turn-free valid
7-set at `M = 126` at all. Together with the `n = 8` A-type search (none below 254), this
means the critical moduli 496 (`n = 9`) and 1008 (`n = 10`) can only be reached by a
half-turn-free set at the top level, so (by computer, not yet in Lean) Conjecture 1 for
`n ≤ 10` follows from the A-type conjecture for `s = 8, 9, 10` alone.

**Conjecture 1 from the A-type conjecture and rigidity (`MinModulusGapRigidity.lean`).**
`fold_proj` shows that folding is literally reduction mod `N/2`: the projection of a valid set with
a half-turn pair is again valid, with one fewer element. This connects the folding reduction to the
lift theorems of `MinModulusGapMersenneLift` and `MinModulusGapFoldObs`.
`conjecture_of_typeA_and_rigidity` proves Conjecture 1 for **every** `n` from three hypotheses:
1. the weak A-type conjecture (half-turn-free valid `s`-sets have `2^s ≤ M + 2`);
2. *Mersenne rigidity*: for `s ≥ 5`, every valid `s`-subset of `ZMod (2^s − 1)` is an affine image
   of `{1, 2, 4, …, 2^(s−1)}`;
3. *even rigidity*: for `m ≥ 5`, every half-turn-free valid `(m + 1)`-subset of `ZMod (2(2^m − 1))`
   is an affine image of the even construction.

For `n ≥ 9` a critical set is forced (`chain`) to be an iterated lift of the binary set, which
`mersenne_no_overfold` forbids. An even endpoint is excluded by `even_construction_affine_no_lift`.
For `n ≤ 8` the exact values of `N_min` do the work. Hypotheses 2 and 3 are supported by exhaustive
search: there is exactly one affine class at `2^s − 1` for `s = 5, 6, 7, 8, 9`, exactly one class at
`2^s − 2` for `s = 4, 6, 8`, and none for `s = 5, 7, 9` (the `s = 9` runs at 511 and 510 explored
about 3.4·10^10 and 1.2·10^11 search nodes). So Conjecture 1 now rests on the A-type
conjecture together with the uniqueness of its extremal sets.

**The two-chain construction (`MinModulusGapTwoChain.lean`).** For every `m ≥ 2` the set
`{2, 4} ∪ 5·{1, 2, …, 2^(m−1)}` is a valid `(m + 2)`-subset of `Z/5(2^m − 1)`
(`chainSet_valid`). Up to `x ↦ 5 − x` it is `{0, 1, 3} ∪ {−5(2^k − 1) : 1 ≤ k ≤ m − 1}`.
Exhaustive searches find no valid `s`-set at any odd modulus strictly between `2^s − 1` and
`5(2^(s−2) − 1)` for `s = 5, …, 8`, and this set as the unique class at `5(2^(s−2) − 1)` for
`s = 7, 8`. So the theorem shows that the end of this gap is attained for every `s`. The proof
reduces the multiplicities of 2 and 4 mod 5, then uses a cyclic binary-carry lemma in
`Z/(2^m − 1)` (`merge`): `T` powers of two merge into at most `T` distinct powers with the same
residue.

A kernel-checked counterexample in `MinModulusGapCouplingObstruction.lean` rules out
using dissociation, no order-two differences, and only the singleton conditions
`2 * diff_i ∉ Sigma` to prove the required quarter-density excess bound.
At modulus 50, the tuple `(0,1,8,21,35,39)` has 32 distinct subset sums and satisfies
all of these restrictions, while `|(2 Sigma) \ Sigma| = 7 < 8`.
Its doubling-hit and half-turn-hit counts are 20 and 24, with union size 30.
The tuple is invalid because doubling the subset `{0,1}` of difference indices
has the same sum as `{1,2,4}`, violating the established cardinality restriction
`|T| + 2 ≤ 2|S|`. This identifies a two-subset constraint needed beyond singleton
exclusions. The general unconditional constant greater than 3/2 remains open.

The next module, `MinModulusGapMultipleHits.lean`, extends the validity restriction
to every multiplier `q ≥ 2` in any abelian group. Whenever a nonempty subset
satisfies `q Φ(S) = Φ(T)`, validity forces `|T| + 2 ≤ q |S|`.
Kernel-checked examples show that the q=2 restrictions can miss invalidity at
modulus 62, detected by q=3, and that even all q=2,3 restrictions can miss invalidity
at modulus 60, detected by q=4. These restrictions are necessary conditions for
validity. They have not yet yielded a general constant exceeding 3/2.

## Background & Scope

A subset $A \subseteq \mathbb{Z}/N\mathbb{Z}$ of size $|A| = n$ is **valid mod $N$** (`IsValidMod A`) if the all-ones multiset is the unique multiset of size $n$ drawn from $A$ whose sum equals $\sum_{a \in A} a \pmod N$. More generally, an $n$-tuple $g : \operatorname{Fin} n \to G$ in a finite abelian group $G$ is **valid** (`ValidTuple g`) if $\sum k_i = n$ and $\sum k_i g_i = \sum g_i$ imply $k_i = 1$ for all $i$.

* **Fonollosa (`arXiv:2607.08366`)** proved that $\{2^k - 1 : 0 \le k \le n-1\}$ is valid modulo $2^n - 2^{\lfloor \log_2 n \rfloor}$ and conjectured (**Conjecture 1**) that no valid $n$-subset exists in $\mathbb{Z}/N\mathbb{Z}$ for any $0 < N < 2^n - 2^{\lfloor \log_2 n \rfloor}$.
* **Inal (`OSF 10.17605/OSF.IO/C58Q9`, July 2026; `jarfo/min-modulus`)** proved $|G| \ge 2^{n-1}$ for all finite abelian groups $G$, with equality iff $G \cong (\mathbb{Z}/2\mathbb{Z})^{n-1}$.
* **Sitjar ([alphaXiv](https://www.alphaxiv.org/abs/2611.fonollosa-minimum-modulus-conjecture), 15 Nov 2026; Zenodo `10.5281/zenodo.24228247`)** proved a double-counting lower bound $N \ge 2^{n-1} + \max(2n-2, \lceil (2^{n-1}-1)/(n-1) \rceil)$ for cyclic groups ($n \ge 5$). The proof uses an **antipodal-pair induction**: a valid set with two elements differing by $N/2$ reduces to a valid $(n-1)$-set modulo $N/2$. Sitjar also reports exhaustive computer searches giving $N_{\min}(8) = 248$ and $N_{\min}(9) = 504$; these are not machine-checked proofs.
* **nadeaujonny ([`jarfo/min-modulus` issue #1](https://github.com/jarfo/min-modulus/issues/1), 1 Dec 2026)** reported an exhaustive search giving $N_{\min}(8) = 248$. The same search shows that for $n \le 8$, every valid set at the minimum is an affine image of $\{2^k - 1\}$. This is computer search, not a proof.
* **`ndesmo/leaning` ([issue #23](https://github.com/ndesmo/leaning/issues/23), an AI-driven Lean project, Nov 2026)** proved $N \ge 2^{n-1} + 2n - 4$ (in Lean) and searched $n = 8$ by computer. It also posed the **odd-order conjecture**: every finite abelian group of odd order that carries a valid $n$-family has $|G| \ge 2^n - 1$. The numerical evidence covers all odd-order groups for $n \le 7$ and cyclic groups for $n = 8$.
* **`hrfueinade-pixel/Cyclic-multiset-sum-proof-test` (Oct–Nov 2026)** gave a Lean development of $N_{\min}(8) = 248$ that relies on `native_decide`.

> **Honest Scope Statement:** Advancing past our v3.0.0 ($\frac{5}{4}$), v4.0.0 ($\frac{4}{3}$), v5.0.0 ($\frac{11}{8}$), and v6.0.0 ($\frac{45}{32}$) milestones via our **lossless $(L, D)$ global conservation law** and **universal $2\times 2$ symmetric Bollobás blocks**, this repository breaks past $1.4$ and proves the **unconditional constant-factor exponential-gap lower bound**
> $$|G| \ge \frac{23}{16}\cdot 2^{n-1} = 1.4375 \cdot 2^{n-1} \qquad (\varepsilon = 7/16 = 0.4375)$$
> across **all** non-elementary-2 finite abelian groups ($n \ge 2$) and **all** cyclic groups $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$), capturing **87.5% of the entire gap** to the exact general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ (attained by $\mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$). It also establishes arbitrary-difference small-order ceilings for any pair $g_r - g_s$ of order $3$ ($\frac{3}{2}$), $4$ ($\frac{3}{2}$), or $5$ ($\frac{15}{8} > \frac{3}{2}$), the universal **local subgroup packing theorem** and **minimal counterexample structural restrictions**, matching cyclic upper bounds $N_{\min}(n) \le 2^n - 4$ ($n \ge 4$) and $N_{\min}(n) \le 2^n - 8$ ($n \ge 8$), **exact equalities** $N_{\min}(n) = 6, 12, 28, 60, 124$ for $n = 3..7$ with **zero `native_decide`**, and the exact $\frac{3}{2}\cdot 2^{n-1}$ bound for all $2$-torsion quotient lengths $1 \le t \le 7$, the **exact minimum order $96 = 3\cdot 2^5$** of a non-elementary-2 finite abelian group carrying a valid $7$-tuple. Both the full general-abelian ceiling $\frac{3}{2}\cdot 2^{n-1}$ for $t \ge 8$ and the full cyclic Conjecture 1 ($N_{\min}(n) = 2^n - 2^{\lfloor \log_2 n \rfloor}$ for $n \ge 8$) remain open.

## Headline Theorems (169 Kernel-Verified Declarations, Zero `sorry`, Zero `native_decide`)

1. **Cyclic folding and the A-type conjecture (`MinModulusGapFold.lean`, `MinModulusGapAH*.lean`)** *(new in v9.0.0)*:
   Every valid set either contains a **half-turn pair** ($a - b = N/2$, "B-type") or does not ("A-type").
   * **Cyclic folding** (`cyclic_fold`, `cyclic_fold_ge`), a kernel-checked form of Sitjar's antipodal-pair reduction: a valid $(n+1)$-subset of $\mathbb{Z}/N\mathbb{Z}$ with a half-turn pair yields a valid $n$-subset of $\mathbb{Z}/(N/2)\mathbb{Z}$. Hence such sets have $N \ge 2\,N_{\min}(n)$. With $N_{\min}(7) = 124$ this settles the B-type half of $n = 8$: `eight_half_turn_ge` gives $N \ge 248 = N_{\min}(8)$.
   * **A-type conjecture**, which extends the odd-order conjecture of `ndesmo/leaning`: if a valid $n$-subset of $\mathbb{Z}/N\mathbb{Z}$ ($n \ge 3$) has no half-turn pair, then $N \ge 2^n - 2$ for even $n$ and $N \ge 2^n - 1$ for odd $n$. This is strictly above Conjecture 1's value $2^n - 2^{\lfloor \log_2 n\rfloor}$, so all extremal sets of Conjecture 1 are B-type. For odd $N$ there is never a half-turn pair, and the bound $2^n - 1$ is the odd-order conjecture restricted to cyclic groups. What is new is the even-$N$ case, with bound $2^n - 2$ for even $n$ and the family below. The bound is attained by $\{2^k - 1\}$ modulo $2^n - 1$ (odd $n$) and by $\{0, 1\} \cup \{2^{n-1} - 2^j : 1 \le j \le n-2\}$ modulo $2^n - 2$ (even $n$); these constructions were checked by computer for $3 \le n \le 11$.
   * **Proved for $n = 3, \dots, 7$** (`typeA_three` … `typeA_seven`: $7, 14, 31, 62, 127$). The cases $n = 3, 4$ come from the existing no-order-2-difference theorems. For $n = 5, 6, 7$, the exact values $N_{\min}(n)$ are combined with kernel-checked half-turn-free searches at the remaining moduli (`MinModulusGapAHCert/`, 312 `decide +kernel` chunks, no `native_decide`).
   * **Evidence for $n = 8$** (not a proof): an exhaustive C search finds no A-type valid 8-set for $N \le 253$ and one at $N = 254$.

1. **Conjecture 1 at $n = 7$: $N_{\min}(7) = 124$ (`MinModulusGapC7*.lean`)** *(new in v8.0.0)*:
   `cyclic_min_modulus_seven`: every valid 7-subset of $\mathbb{Z}/N\mathbb{Z}$ ($N > 0$) has $N \ge 124 = 2^7 - 2^{\lfloor \log_2 7\rfloor}$, and `exact_min_modulus_seven : IsLeast (ValidModuli 7) 124`. This is the first proof at $n = 7$ checked entirely by the Lean kernel: no `native_decide` and no external certificates.
   * `exact_non_elem2_min_order_seven` (v7) gives $N \ge 96$, which leaves the 28 moduli $N = 96, \dots, 123$.
   * *Normal form* (`C7Core.normalize`): an affine map $x \mapsto u(x - p)$ ($u$ a unit) followed by sorting sends any valid 7-set to one of two forms. Either it starts $0, 1, c$ with the third point $c$ minimal over all affine maps sending two of its points to $0, 1$, or it starts $0, g$ with $g > 1$ the least $\gcd(\text{difference}, N)$, which needs `exists_unit_mul_eq_gcd`, a lift of units from $\mathbb{Z}/(N/g)$.
   * *Search* (`MinModulusGapC7Defs`): sorted extension with `Nat` bitset sumsets, pruning by hereditary invalidity (`rival`), by the canonical third point (`nonCanon`), and by the minimal gcd (`gcdBad`). `C7Core.not_isValidMod_of_checks` proves that a `true` answer rules out every valid set.
   * *Certificates* (`MinModulusGapC7Cert/N096.lean` … `N123.lean`): about 16.4 million search nodes in 926 `decide +kernel` theorems of at most about 25,000 nodes each. Each module peaks at about 7 GB, and the full set builds in about an hour on a laptop, two modules at a time.

1. **Universal $\frac{23}{16}\cdot 2^{n-1}$ (`1.4375`) Lower Bound (`MinModulusGapTwentyThreeSixteenths.lean`)** *(new in v7.0.0)*:
   For **every** finite abelian group $G$, every $n \ge 2$, and every valid $n$-tuple $g : \operatorname{Fin} n \to G$:
   $$\bigl(|G| = 2^{n-1} \;\land\; \forall x \in G,\; 2x = 0\bigr) \;\;\lor\;\; 23 \cdot 2^{n-1} \le 16 |G| \quad\Bigl(|G| \ge \frac{23}{16}\cdot 2^{n-1}\Bigr).$$
   * `non_elem2_abelian_twentythree_sixteenths_gap`, `no_two_torsion_diff_twentythree_sixteenths_gap`, `odd_order_abelian_twentythree_sixteenths_gap` ($n \ge 2$).
   * `cyclic_min_modulus_twentythree_sixteenths_gap` & `_real`: verbatim `IsValidMod A` bound $23\cdot 2^{n-1} \le 16N$ for all $n \ge 3$.
   * *Method*: per-state Bollobás conditioning (`per_state_bollobas`, `weighted_per_state_bollobas`), the universal No-Swap lemma (`no_swap_gridPairs`), and a dedicated treatment of $k \in \{1, 2, 3\}$ $(2,2)$ pairs (`b00_twentythree_sixteenths_core`, `case_no_small_b00_twentythree_sixteenths`) that closes the last $1/32$ left by v6.0.0.
   * *Limits of this method*: an exact rational LP shows that single-direction $2\times 2$ Bollobás blocks cannot exceed $\frac{189}{128} \approx 1.4766 < \frac{3}{2}$. Natural next milestones are $\frac{93}{64}$ and $\frac{47}{32}$.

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
   * **Exact Equalities (`IsLeast`, zero `native_decide`)**: `exact_min_modulus_three` ($6$), `exact_min_modulus_four` ($12$), `exact_min_modulus_five` ($28$), `exact_min_modulus_six` ($60$), `exact_min_modulus_seven` ($124$, v8.0.0).
   * **Exact Non-Elementary-2 Minimum Group Orders (`exact_non_elem2_min_order_le_five`, `exact_non_elem2_min_order_six`)**: $3, 6, 12, 24, 48 = 3 \cdot 2^{n-2}$ for $n = 2, 3, 4, 5, 6$.

4. **Exact $\frac{3}{2}\cdot 2^{n-1}$ Algebraic Ceiling, $t \le 7$ Infinite Family & Fourier Reduction (`MinModulusGapHighMult.lean`, `MinModulusGapT6*.lean`)**:
   * **Exact Ceiling (`sharp_three_halves_non_elem2`)**: For every $n \ge 2$, $G = \mathbb{Z}/3\mathbb{Z} \times (\mathbb{Z}/2\mathbb{Z})^{n-2}$ of order $\frac{3}{2}\cdot 2^{n-1}$ carries an explicit `ValidTuple`.
   * **Infinite-Family $\frac{3}{2}\cdot 2^{n-1}$ Bound (`two_torsion_reduced_three_halves_gap_le_six`, `no_two_torsion_diff_six_ge_48`)**: Holds for all $n \ge 2$ with $2$-torsion quotient length $1 \le t \le 6$ (ruling out $G_{44}$ and $G_{45}$ via pure-kernel certificates in `MinModulusGapT6Cert.lean`).
   * **$t = 7$ and exact $n = 7$ order (`MinModulusGapT7*.lean`, new in v7.0.0)**: `no_two_torsion_diff_seven_ge_96` ($96 \le |G|$ for every valid $7$-tuple with no order-$2$ differences), `two_torsion_reduced_three_halves_gap_le_seven` (the $\frac{3}{2}\cdot 2^{n-1}$ family extended to $1 \le t \le 7$), and `exact_non_elem2_min_order_seven` (`IsLeast … 96`). The $\frac{23}{16}$ bound gives $|G| \ge 92$. Small-order differences (orders $3, 4, 5$) are excluded by the order-$3/4/5$ gap theorems. Every abelian group of order $92$–$95$ is isomorphic to $\mathbb{Z}/92$, $\mathbb{Z}/2\times\mathbb{Z}/2\times\mathbb{Z}/23$, $\mathbb{Z}/93$, $\mathbb{Z}/94$ or $\mathbb{Z}/95$, and each is ruled out by pure-kernel certificates (`decide +kernel`) split into 77 small theorems over 20 leaf modules.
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
# The 20 T7 certificate leaves each peak at 4–8.5 GB RAM; build them one at a time first
for t in $(grep -oE 'MinModulusGapT7Cert(G92_[0-9]_[0-9]|9[2-5]_[0-9])' lakefile.toml | sort -u); do lake build "$t"; done
# The 28 cyclic n = 7 certificate modules each peak at about 7 GB RAM; build them one at a time too
for N in $(seq 96 123); do lake build $(printf "MinModulusGapC7Cert.N%03d" $N); done
for m in T5N028 T5N029 T5N030 T6N060 T6N061 H7N124 H7N125 H7N126; do lake build MinModulusGapAHCert.$m; done
lake build
lake env lean CheckAxioms.lean
```

All **169** audited theorems and lemmas depend strictly on the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`, with 0 errors, 0 `sorry`/`admit`/`sorryAx`, and 0 `native_decide` (`Lean.ofReduceBool`).

## Transparency & Multi-Model Adversarial Research Workflow

The mathematical discovery, proof construction, and Lean 4 formalization in this repository were developed through an AI-assisted, multi-model adversarial research workflow directed and verified by the repository author (combining cross-model strategic guidance, dedicated counterexample/red-team falsification on finite benchmarks before formalization, and independent Lean 4 kernel verification). Logical soundness is independently certified by the Lean 4.37.0-rc1 kernel (`lake build` + `CheckAxioms.lean` + GitHub Actions CI).
