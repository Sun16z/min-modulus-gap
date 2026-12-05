"""Connect the dimension-seven result to the mission tree (submitted only AFTER make-public).

Target: the Open node MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core_below_145
(jarfo, theorem id 5aef247d-4c29-4ad1-890b-0c8e2b93e29b), the n <= 144 residual of the minimal
critical leaf. Its hypothesis `hseven : n = 7 → Even N` together with `hsmall` puts every n = 7
instance in the range of MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four.
The reduction closes n = 7 and leaves the new child `..._from_eight_below_145` (8 <= n <= 144).

Writes Theorems/ stubs for parent and child, the reduction in Solutions/, and submit/connect.json.
"""
import json, os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PARENT = "MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core_below_145"
PARENT_ID = "5aef247d-4c29-4ad1-890b-0c8e2b93e29b"
CHILD = "MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core_from_eight_below_145"
EVEN = "MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four"
PRE = "import Definitions.Def_MinModulusValidTuple\n"
SOURCE = "https://github.com/Sun16z/min-modulus-gap/tree/main/prove2me"

# copied verbatim from the platform (GET /theorems?q=below_145, 2026-12-05)
PARENT_STMT = """theorem MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core_below_145
    (n N : ℕ) (hn : 7 ≤ n) (hn145 : n ≤ 144) (hN : 0 < N)
    (g : Fin n → ZMod N) (hdistinct : Function.Injective g)
    (hvalid : MinModulusMission.ValidTuple g)
    (hsmall : N < 2 ^ n - 2 ^ Nat.log 2 n)
    (hseven : n = 7 → Even N)
    (hcore : ¬ ∃ (t y : ZMod N) (p : Fin 4 → Fin n), Function.Injective p ∧
      addOrderOf y = 15 ∧
      ∀ j : Fin 4, g (p j) = t + (![0,1,4,6] : Fin 4 → ℕ) j • y)
    (hcompress : ∀ m : ℕ, 2 ≤ m → m + 1 ≤ n →
      ((3 ≤ m ∧ m + 2 ≤ n) ∨ Odd N) →
      ¬ ∃ (t : ZMod N) (H : AddSubgroup (ZMod N)) (p : Fin m → Fin n),
        Function.Injective p ∧ (∀ j, g (p j) - t ∈ H) ∧
        ∀ z : ZMod N, z ∈ H → ∃ s : Multiset (Fin m), s.card = m-1 ∧
          (s.map (fun j => g (p j) - t)).sum = z)
    (hfullcore : ∀ m : ℕ, 0 < m →
      ¬ ∃ (t : ZMod N) (H : AddSubgroup (ZMod N)) (p : Fin m → Fin n),
        Function.Injective p ∧ 2 ^ m ≤ Nat.card H ∧
        (∀ j, g (p j) - t ∈ H) ∧
        ∀ z : ZMod N, z ∈ H → ∃ s : Multiset (Fin m), s.card = m ∧
          (s.map (fun j => g (p j) - t)).sum = z)
    (hpath : ¬ ∃ (t x : ZMod N) (p : Fin 13 → Fin n),
      Function.Injective p ∧ ∀ j : Fin 13, g (p j) = t + (2 ^ j.val) • x)
    (hzero : ∀ k : ℕ, 3 ≤ k → ¬ ∃ (t x : ZMod N) (p : Fin k → Fin n),
      Function.Injective p ∧ (∀ j : Fin k, g (p j) = t + (2 ^ j.val) • x) ∧
        addOrderOf x = 2 ^ k)
    (hcycle : ∀ m : ℕ, 2 ≤ m → (5 ≤ m ∨ n ≤ 2 * m ∨ (m = 3 ∧ n ≤ 9) ∨ (m = 4 ∧ n ≤ 11) ∨ (m = 2 ∧ n ≤ 7)) →
      ¬ ∃ (t y : ZMod N) (p : Fin m → Fin n),
      Function.Injective p ∧ (∀ j : Fin m, g (p j) = t + (2 ^ j.val) • y) ∧ (2 ^ m) • y = y)
    (hcenter : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ (t y : ZMod N) (p : Fin m → Fin n),
      Function.Injective p → (∀ j : Fin m, g (p j) = t + (2 ^ j.val) • y) →
      addOrderOf y = 2 ^ m - 1 →
      ∃ c : Fin n → ℤ, (∀ i, -1 ≤ c i) ∧ (∀ j, c (p j) = 0) ∧
        (∑ i, c i) = 1 ∧ (∑ i, c i • g i) = t)
    (hprim : AddSubgroup.closure (Set.range fun p : Fin n × Fin n => g p.1 - g p.2) = ⊤)
    (hdim : ∀ n' N' : ℕ, 2 ≤ n' → n' < n → 0 < N' → ∀ g' : Fin n' → ZMod N',
      Function.Injective g' → MinModulusMission.ValidTuple g' →
        2 ^ n' - 2 ^ Nat.log 2 n' ≤ N')
    (hmod : ∀ M : ℕ, 0 < M → M < N → ∀ g' : Fin n → ZMod M,
      Function.Injective g' → ¬ MinModulusMission.ValidTuple g') :
    False := by sorry"""

assert PARENT_STMT.count("(hn : 7 ≤ n) (hn145 : n ≤ 144)") == 1
assert PARENT_STMT.count("    (hseven : n = 7 → Even N)\n") == 1
CHILD_STMT = (PARENT_STMT.replace(PARENT, CHILD)
              .replace("(hn : 7 ≤ n) (hn145 : n ≤ 144)", "(hn : 8 ≤ n) (hn145 : n ≤ 144)")
              .replace("    (hseven : n = 7 → Even N)\n", ""))

CHILD_NL = r"""This is [no_minimal_critical_tuple_with_no_large_full_core_below_145](p2m:theorem/5aef247d-4c29-4ad1-890b-0c8e2b93e29b) with the dimension range $7\le n\le 144$ replaced by
$$8\le n\le 144.$$
Every other hypothesis is retained verbatim, except the clause $n=7\Rightarrow 2\mid N$, which is vacuous in this range and is therefore omitted. The conclusion is again that the hypotheses are contradictory.

It is the residual of the parent after its dimension-seven case is closed by the even-modulus exclusion `""" + EVEN + r"""`: when $n=7$, the parent's hypotheses force $N$ even and $N<2^7-2^2=124$, and no valid $7$-tuple exists at such a modulus.

**Status: open.** Removing dimension seven does not change the difficulty of the remaining dimensions."""

RED_EXPL = r"""We reduce the parent, the minimal-critical leaf restricted to $7\le n\le 144$, to its dimension range $8\le n\le 144$.

**Dimension seven.** Here $\lfloor\log_2 7\rfloor=2$, so the hypothesis $N<2^n-2^{\lfloor\log_2 n\rfloor}$ reads
$$N<2^7-2^2=124,$$
and the hypothesis $n=7\Rightarrow 2\mid N$ makes $N$ even. With $N>0$, the theorem `""" + EVEN + r"""` states that no $g:\mathrm{Fin}\,7\to\mathbb Z/N\mathbb Z$ is valid for even $0<N<124$. This contradicts the validity of $g$. That theorem rests on exhaustive searches of all $58$ even moduli $8\le N\le122$, checked by the Lean kernel, together with a uniform soundness proof.

**Dimensions $8\le n\le 144$.** Every hypothesis of the parent except $n=7\Rightarrow 2\mid N$ is passed unchanged to the child `""" + CHILD + r"""`, whose conclusion is the required contradiction.

No other hypothesis is used in dimension seven, so the reduction removes that dimension from the open part of the leaf."""


def main():
    os.makedirs(os.path.join(ROOT, "Theorems"), exist_ok=True)
    slug = lambda s: s.replace(".", "_")
    open(os.path.join(ROOT, "Theorems", f"Thm_{slug(PARENT)}.lean"), "w").write(PRE + "\n" + PARENT_STMT + "\n")
    open(os.path.join(ROOT, "Theorems", f"Thm_{slug(CHILD)}.lean"), "w").write(PRE + "\n" + CHILD_STMT + "\n")
    binders = PARENT_STMT.split(PARENT, 1)[1].rsplit(":= by sorry", 1)[0].rstrip()
    sol = (f"import Theorems.Thm_{slug(CHILD)}\nimport Theorems.Thm_{slug(EVEN)}\n\n"
           f"theorem solution{binders} := by\n"
           "  rcases Nat.lt_or_ge n 8 with h7 | h8\n"
           "  · obtain rfl : n = 7 := by omega\n"
           "    have hlog : Nat.log 2 7 = 2 := by\n"
           "      rw [Nat.log_eq_iff (by norm_num)]; norm_num\n"
           "    rw [hlog] at hsmall\n"
           "    norm_num at hsmall\n"
           f"    exact {EVEN} (hseven rfl) hN hsmall g hvalid\n"
           f"  · exact {CHILD} n N h8 hn145 hN g hdistinct hvalid hsmall hcore\n"
           "      hcompress hfullcore hpath hzero hcycle hcenter hprim hdim hmod\n")
    open(os.path.join(ROOT, "Solutions", f"Sol_{slug(PARENT)}.lean"), "w").write(sol)
    json.dump({"parent": {"theorem_name": PARENT, "theorem_id": PARENT_ID,
                          "solution": f"Solutions/Sol_{slug(PARENT)}.lean", "explanation": RED_EXPL},
               "child": {"theorem_name": CHILD,
                         "theorem_title": r"Minimal critical leaf in dimensions $8\le n\le 144$",
                         "formal_statement": CHILD_STMT, "natural_language_statement": CHILD_NL,
                         "preamble": PRE, "source": SOURCE, "tags": ["additive-combinatorics", "min-modulus"]},
               "requires_public": [EVEN]},
              open(os.path.join(ROOT, "submit", "connect.json"), "w"), ensure_ascii=False, indent=1)
    print("wrote parent/child stubs, reduction and submit/connect.json")


if __name__ == "__main__":
    main()
