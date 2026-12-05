"""Generate the Prove2Me submission of the dimension-seven min-modulus bound.

Writes, inside the Lake workspace (so every file can be compile-checked locally):
  Definitions/Def_MinModulusSevenSearch.lean       the search definition (submit-definition)
  Theorems/Thm_<slug>.lean                         preamble + formal statement (`:= by sorry`)
  Solutions/Sol_<slug>.lean                        the `theorem solution` file sent to /verify
  submit/manifest.json                             every definition / problem / proof, in order

Chunk and part boundaries are computed exactly as in gen2.py, so the kernel computations are the
same ones already checked by the Seven/Cert build.

Usage: python3 tools/gen_platform.py            (run from the workspace root)
"""
import collections, json, math, os, re

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHUNK, PART = 25000, 150000
SOURCE = "https://github.com/Sun16z/min-modulus-gap/tree/main/prove2me"
TAGS = ["additive-combinatorics", "min-modulus"]
EVENS = list(range(8, 123, 2))

DEF = "MinModulusSevenSearch"
SOUND = "MinModulusSeven.not_validTuple_of_search_checks"
EVEN = "MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four"
MAIN = "MinModulusMission.min_modulus_conjecture_through_seven"
SIX = "MinModulusMission.min_modulus_conjecture_through_six"
ODD = "MinModulus.not_validTuple_seven_of_odd_lt_one_hundred_twenty_seven"


def MOD(N): return f"MinModulusSeven.not_validTuple_seven_mod_{N}"
def PARTN(N, k): return f"MinModulusSeven.search_seven_mod_{N}_part{k}"
def slug(name): return name.replace(".", "_")
def thm_mod(name): return "Theorems.Thm_" + slug(name)


def phi(n):
    return sum(1 for k in range(1, n) if math.gcd(k, n) == 1)


def write(rel, text):
    path = os.path.join(ROOT, rel)
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        f.write(text)


# ---------------------------------------------------------------------------------------------
# search data (identical splitting to gen2.py)
# ---------------------------------------------------------------------------------------------
U = collections.defaultdict(lambda: collections.defaultdict(list))
R = collections.defaultdict(lambda: collections.defaultdict(list))
for fn in ["sizes_small.txt", "sizes_all.txt"]:
    for l in open(os.path.join(ROOT, "tools", fn)):
        if l[0] not in "UR":
            continue
        k, N, a, b, n = l.split()
        N, a, b, n = int(N), int(a), int(b), int(n)
        (U if k == "U" else R)[N][a].append((b, n))


def plan(N):
    e = phi(N) - 1
    chunks, ucases, rcases = [], [], []   # chunks: (kind, args, stmt, nodes)
    cs = list(range(2, N - 1))
    cost = {c: sum(n for d, n in U[N][c] if d >= 0) for c in cs}
    i = 0
    while i < len(cs):
        c = cs[i]
        if cost[c] > CHUNK:
            ds = [(d, n) for d, n in U[N][c] if d >= 0]
            groups, cur, cnt = [], [], 0
            for d, n in ds:
                if cur and cnt + n > CHUNK:
                    groups.append((cur, cnt)); cur, cnt = [], 0
                cur.append(d); cnt += n
            groups.append((cur, cnt))
            sub = []
            for gq, cnt in groups:
                idx = len(chunks)
                chunks.append(("unit", (c, gq[0], gq[-1]),
                               f"checkUnit {N} {e} {c} {gq[0]} {gq[-1]} = true", cnt))
                sub.append((gq[0], gq[-1], idx))
            ucases.append(("single", c, sub)); i += 1
        else:
            j, cnt = i, 0
            while j < len(cs) and cost[cs[j]] <= CHUNK and cnt + cost[cs[j]] <= CHUNK:
                cnt += cost[cs[j]]; j += 1
            idx = len(chunks)
            chunks.append(("range", (cs[i], cs[j - 1]),
                           f"checkUnitRange {N} {e} {cs[i]} {cs[j-1]} = true", cnt))
            ucases.append(("range", cs[i], cs[j - 1], idx)); i = j
    for g in range(2, N):
        if N % g:
            continue
        xs = R[N][g]; groups, cur, cnt = [], [], 0
        for x, n in xs:
            if cur and cnt + n > CHUNK:
                groups.append((cur, cnt)); cur, cnt = [], 0
            cur.append(x); cnt += n
        if cur:
            groups.append((cur, cnt))
        sub = []
        for gq, cnt in groups:
            idx = len(chunks)
            chunks.append(("root", (g, gq[0], gq[-1]),
                           f"checkRoot {N} {g} {gq[0]} {gq[-1]} = true", cnt))
            sub.append((gq[0], gq[-1], idx))
        rcases.append((g, sub))
    parts, cur, cnt = [], [], 0
    for idx, ch in enumerate(chunks):
        if cur and cnt + ch[3] > PART:
            parts.append(cur); cur, cnt = [], 0
        cur.append(idx); cnt += ch[3]
    parts.append(cur)
    return dict(N=N, e=e, chunks=chunks, ucases=ucases, rcases=dict(rcases), parts=parts,
                nodes=sum(c[3] for c in chunks))


PLANS = {N: plan(N) for N in EVENS}

# ---------------------------------------------------------------------------------------------
# Lean text
# ---------------------------------------------------------------------------------------------
HDR = "set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\n"
OPEN_DEFS = "open MinModulusSeven.C7Defs"

PRE_DEF_ONLY = "import Definitions.Def_MinModulusSevenSearch\n\n" + OPEN_DEFS
PRE_SOUND = ("import Definitions.Def_MinModulusValidTuple\nimport Definitions.Def_MinModulusSevenSearch\n\n"
             + OPEN_DEFS)
PRE_VALID = "import Definitions.Def_MinModulusValidTuple"

SOUND_BINDERS = """{N : ℕ} (hN8 : 8 ≤ N) (e : ℕ)
    (hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < N →
      ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit N e c dlo dhi = true)
    (hR : ∀ r x : ℕ, 1 < r → r < x → x < N → r ∣ N →
      ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot N r lo hi = true)
    (g : Fin 7 → ZMod N) : ¬ MinModulusMission.ValidTuple g"""

EVEN_BINDERS = """{N : ℕ} (hN : Even N) (hpos : 0 < N) (hsmall : N < 124)
    (g : Fin 7 → ZMod N) : ¬ MinModulusMission.ValidTuple g"""

MAIN_BINDERS = """(n N : ℕ) (hn : 2 ≤ n) (hsmall : n ≤ 7) (hN : 0 < N)
    (g : Fin n → ZMod N) (hdistinct : Function.Injective g)
    (hvalid : MinModulusMission.ValidTuple g) :
    2 ^ n - 2 ^ Nat.log 2 n ≤ N"""

INJ_LEMMA = """/-- A valid tuple has distinct entries: if `g i = g j` with `i ≠ j`, moving the multiplicity of
`j` onto `i` gives a second multiplicity vector with the same size and sum. -/
theorem injective_of_validTuple {n : ℕ} {G : Type*} [AddCommGroup G] {g : Fin n → G}
    (hg : MinModulusMission.ValidTuple g) : Function.Injective g := by
  classical
  intro i j hij
  by_contra hne
  let k : Fin n → ℕ := fun t => if t = i then 2 else if t = j then 0 else 1
  have hk : ∀ t, k t + (if t = j then 1 else 0) = 1 + (if t = i then 1 else 0) := by
    intro t
    by_cases hti : t = i
    · subst hti; simp [k, hne]
    · by_cases htj : t = j
      · subst htj; simp [k, hti]
      · simp [k, hti, htj]
  have hsum : ∑ t, k t = n := by
    have := congrArg (fun f : Fin n → ℕ => ∑ t, f t) (funext hk)
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  have hws : ∑ t, k t • g t = ∑ t, g t := by
    have := congrArg (fun f : Fin n → ℕ => ∑ t, f t • g t) (funext hk)
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    rw [hij] at this
    exact add_right_cancel this
  have := hg k hsum hws j
  simp [k, Ne.symm hne] at this
"""


def stmt(name, binders):
    return f"theorem {name} {binders} := by sorry"


def conj(P, idxs):
    return " ∧\n    ".join(P["chunks"][i][2] for i in idxs)


def chunk_lemmas(P, p, ns):
    """Kernel-checked chunk lemmas of part `p`, plus their conjunction `ns.part{p}`."""
    N, idxs = P["N"], P["parts"][p]
    L = []
    for pos, idx in enumerate(idxs):
        L.append(HDR + f"theorem {ns}.P{p}_c{pos} : {P['chunks'][idx][2]} := by decide +kernel\n")
    proof = ("⟨" + ", ".join(f"{ns}.P{p}_c{pos}" for pos in range(len(idxs))) + "⟩"
             if len(idxs) > 1 else f"{ns}.P{p}_c0")
    return L, proof


def cover_proofs(P, partname):
    """hU / hR for modulus N; `partname(p)` names the conjunction of part p."""
    N, e = P["N"], P["e"]
    where = {}
    for p, idxs in enumerate(P["parts"]):
        for pos, idx in enumerate(idxs):
            where[idx] = (p, pos, len(idxs))

    def ref(idx):
        p, pos, size = where[idx]
        name = partname(p)
        if size == 1:
            return name
        return "(" + name + ".2" * pos + (".1" if pos < size - 1 else "") + ")"

    L = [f"theorem hU : ∀ c d : ℕ, 2 ≤ c → c < d → d < {N} →\n"
         f"    ∃ dlo dhi : ℕ, dlo ≤ d ∧ d ≤ dhi ∧ checkUnit {N} {e} c dlo dhi = true := by\n"
         "  intro c d hc hcd hd"]
    for k, cse in enumerate(P["ucases"]):
        if cse[0] == "range":
            _, lo, hi, idx = cse
            L.append(f"  by_cases h{k} : c ≤ {hi}\n"
                     f"  · exact ⟨c + 1, {N} - 1, by omega, by omega, "
                     f"unitRange_spec {ref(idx)} c (by omega) h{k}⟩")
        else:
            _, c0, sub = cse
            L.append(f"  by_cases h{k} : c ≤ {c0}\n  · obtain rfl : c = {c0} := by omega")
            for kk, (dlo, dhi, idx) in enumerate(sub):
                L.append(f"    by_cases hd{kk} : d ≤ {dhi}\n"
                         f"    · exact ⟨{dlo}, {dhi}, by omega, hd{kk}, {ref(idx)}⟩")
            L.append("    exfalso; omega")
    L.append("  exfalso; omega\n")
    L.append(f"theorem hR : ∀ r x : ℕ, 1 < r → r < x → x < {N} → r ∣ {N} →\n"
             f"    ∃ lo hi : ℕ, lo ≤ x ∧ x ≤ hi ∧ checkRoot {N} r lo hi = true := by\n"
             f"  intro r x hr hrx hx hdvd\n  have hrN : r < {N} := by omega\n  interval_cases r")
    for r in range(2, N):
        sub = P["rcases"].get(r)
        if not sub:
            L.append("  · exfalso; omega"); continue
        first = True
        for kk, (lo, hi, idx) in enumerate(sub):
            line = (f"by_cases hx{kk} : x ≤ {hi}\n"
                    f"    · exact ⟨{lo}, {hi}, by omega, hx{kk}, {ref(idx)}⟩")
            L.append(("  · " if first else "    ") + line); first = False
        L.append("    exfalso; omega")
    L.append("")
    return L


# ---------------------------------------------------------------------------------------------
# natural-language text (single backslashes here; json.dumps escapes them)
# ---------------------------------------------------------------------------------------------
VALID_DEF = (r"Here a tuple $g:\mathrm{Fin}\,7\to\mathbb Z/N\mathbb Z$ is *valid* when the all-ones "
             r"vector is the only $k\in\mathbb N^7$ with $\sum_i k_i=7$ and "
             r"$\sum_i k_ig_i=\sum_i g_i$ in $\mathbb Z/N\mathbb Z$.")


def describe_chunk(P, idx):
    kind, args, _, nodes = P["chunks"][idx]
    if kind == "range":
        return (rf"unit-root sets $\{{0,1,c,\dots\}}$ with ${args[0]}\le c\le {args[1]}$ "
                rf"({nodes:,} search nodes)")
    if kind == "unit":
        c, lo, hi = args
        return (rf"unit-root sets $\{{0,1,{c},d,\dots\}}$ with ${lo}\le d\le {hi}$ "
                rf"({nodes:,} search nodes)")
    r, lo, hi = args
    return (rf"non-unit-root sets $\{{0,{r},x,\dots\}}$ with ${lo}\le x\le {hi}$ "
            rf"({nodes:,} search nodes)")


DEF_NL = r"""This file defines a finite, kernel-evaluable search for valid $7$-subsets of $\mathbb Z/N\mathbb Z$. Residues are represented by natural numbers in $[0,N)$ and a candidate set is built in increasing order. For a prefix $P$, the table `sig` stores for each $j\le 7$ an $N$-bit set whose bit $r$ is set when some $j$-element multiset drawn from $P$ (repetitions allowed) has sum $\equiv r\pmod N$.

1. `rival N m T x sig` tests whether adjoining $x$ to a prefix of size $m$ and sum $T$ creates a second multiset of size $m+1$ and sum $T+x$, namely $t\ne 1$ copies of $x$ together with an $(m+1-t)$-element multiset of the prefix.
2. `nonCanon` and `gcdBad` reject prefixes that violate the affine normal form below.
3. `search` and `searchTop` explore all increasing extensions of a prefix up to seven elements; they return `true` only when every branch is rejected.
4. `checkUnit N e c dlo dhi` runs the search from the prefix $\{0,1,c\}$ with fourth element in $[d_{lo},d_{hi}]$, `checkUnitRange N e clo chi` runs `checkUnit` for every $c\in[c_{lo},c_{hi}]$ with the fourth element unrestricted, and `checkRoot N g lo hi` runs the search from the prefix $\{0,g\}$ with third element in $[lo,hi]$.

The normal form is the following. A valid $7$-subset can be moved by an affine map $y\mapsto u(y-a)$, $u$ a unit, to a set $0=s_0<s_1<\dots<s_6<N$ such that either $s_1=1$ and $s_2$ is the least third point over all affine maps sending two of its points to $0,1$ (unit root), or $G=s_1>1$ divides $N$ and $G=\min_{i\ne j}\gcd(s_j-s_i,N)$ (non-unit root). The exponent $e$ is used to compute inverses as $d^e \bmod N$; every inverse is rechecked, so any $e$ is safe.

The definitions use only `Nat`, `List` and `Bool` recursion, so `decide +kernel` evaluates them with the kernel's GMP-accelerated natural-number arithmetic. The file also contains the one-line structural lemma `unitRange_spec`, which unfolds `checkUnitRange` to `checkUnit`. The definitions assert nothing by themselves; soundness is the separate theorem `MinModulusSeven.not_validTuple_of_search_checks`."""

SOUND_NL = r"""Let $N\ge 8$ and $e\in\mathbb N$. Assume the two coverage conditions

1. for all $2\le c<d<N$ there are $d_{lo}\le d\le d_{hi}$ with `checkUnit N e c dlo dhi = true`;
2. for every divisor $r$ of $N$ with $r>1$ and every $r<x<N$ there are $lo\le x\le hi$ with `checkRoot N r lo hi = true`.

Then no $g:\mathrm{Fin}\,7\to\mathbb Z/N\mathbb Z$ is valid:
$$\neg\,\mathrm{Valid}(g).$$
""" + VALID_DEF + r"""

This is the soundness theorem for the search of the definition `MinModulusSevenSearch`: for each fixed $N$ it turns a finite computation, checked by the Lean kernel, into the nonexistence of valid $7$-tuples modulo $N$. Conditions 1 and 2 say that the search blocks cover every normalized candidate. Validity is not assumed to come with distinct entries; distinctness follows from validity.

**Formalization Note** The functions `checkUnit` and `checkRoot` come from `MinModulusSevenSearch`, and validity is `MinModulusMission.ValidTuple`."""


def part_nl(P, p):
    N = P["N"]
    items = "\n".join(f"{i+1}. {describe_chunk(P, idx)};" for i, idx in enumerate(P["parts"][p]))
    items = items[:-1] + "."
    return (rf"For $N={N}$ the following bounded searches of the definition `MinModulusSevenSearch` "
            rf"all return `true`, so none of these candidate sets extends to a valid $7$-subset of "
            rf"$\mathbb Z/{N}\mathbb Z$ in affine normal form:" + "\n\n" + items + "\n\n"
            + rf"Here a unit-root set starts $0,1$ and a non-unit-root set starts $0,r$ with $r>1$ the "
            rf"least $\gcd$ of a difference with $N$. This is part {p+1} of {len(P['parts'])} of the "
            rf"exhaustive search for $N={N}$; together the parts give the coverage hypotheses of "
            rf"`MinModulusSeven.not_validTuple_of_search_checks` for this modulus."
            + "\n\n" + r"**Formalization Note** The statement is the conjunction of the Boolean "
            r"identities, with $e=\varphi(N)-1$ the exponent used for modular inverses.")


def mod_nl(N):
    return (rf"No tuple $g:\mathrm{{Fin}}\,7\to\mathbb Z/{N}\mathbb Z$ is valid:" + "\n"
            + r"$$\neg\,\mathrm{Valid}(g)." + "$$\n" + VALID_DEF + "\n\n"
            + rf"This is one of the even moduli $8\le N\le 122$ in the dimension-seven case of the "
            rf"min-modulus conjecture; the odd moduli below $127$ are covered by "
            rf"`{ODD}`. The search for $N={N}$ visits {PLANS[N]['nodes']:,} nodes.")


EVEN_NL = r"""For every even $N$ with $0<N<124$ and every $g:\mathrm{Fin}\,7\to\mathbb Z/N\mathbb Z$, the tuple $g$ is not valid:
$$\neg\,\mathrm{Valid}(g).$$
""" + VALID_DEF + r"""

This is the even half of the dimension-seven case of the min-modulus conjecture. Together with the odd half, `""" + ODD + r"""`, it shows that a valid $7$-tuple modulo $N$ forces $N\ge 124=2^7-2^{\lfloor\log_2 7\rfloor}$. It also supplies the clause $n=7\Rightarrow 2\mid N$ that appears among the hypotheses of the open leaf `MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core`."""

MAIN_NL = r"""Let $2\le n\le 7$ and $N>0$, and let $g:\mathrm{Fin}\,n\to\mathbb Z/N\mathbb Z$ be injective and valid: the all-ones vector is the only $k\in\mathbb N^n$ with $\sum_i k_i=n$ and $\sum_i k_ig_i=\sum_i g_i$. Then
$$N\ \ge\ 2^n-2^{\lfloor\log_2 n\rfloor}.$$

This extends `""" + SIX + r"""` to dimension seven, where the bound reads $N\ge 124$. It is the mission statement `MinModulusMission.min_modulus_conjecture` restricted to $n\le 7$."""

SOUND_EXPL = r"""We prove

$$N\ge 8,\ \text{(coverage 1)},\ \text{(coverage 2)}\ \Longrightarrow\ \neg\,\mathrm{Valid}(g)\quad\text{for every } g:\mathrm{Fin}\,7\to\mathbb Z/N\mathbb Z.$$

**Idea.** Validity is invariant under affine maps $y\mapsto u(y-a)$ with $u$ a unit, under reordering, and it passes to sub-multisets: if a prefix of a valid set has two different multisets of the same size and sum, adding the remaining elements once each gives two different multisets of size $7$ with the same sum. So a valid set, put in normal form and listed in increasing order, would be a branch of the search on which no pruning test fires. The coverage hypotheses say that every such branch is pruned, which is a contradiction.

**Step 1 (distinct entries).** If $g_i=g_j$ with $i\ne j$, the vector equal to $2$ at $i$, $0$ at $j$ and $1$ elsewhere has total $7$ and the same weighted sum as the all-ones vector, so validity forces $g$ to be injective.

**Step 2 (normal form).** Let $G$ be the least value of $\gcd(g_j-g_i,N)$ over $i\ne j$. If $G=1$, some difference $d$ is a unit; translating by one endpoint, multiplying by $d^{-1}$ and choosing, among all such normalizations, one with the least third point gives $0=s_0<1=s_1<s_2<\dots<s_6$ with the minimality property tested by `nonCanon`. If $G>1$, multiplying by a unit sends a difference of gcd $G$ to $G$ itself (`exists_unit_mul_eq_gcd`), giving $0=s_0<G=s_1<\dots$ with $G\mid N$ and every difference of gcd at least $G$, which is the property tested by `gcdBad`. Both maps preserve validity.

**Step 3 (soundness of the tables).** By induction along `extend`, every bit set in `sig` is witnessed by an actual multiset of the prefix with that size and residue (`sound_sig0`, `sound_extend`). Hence `rival` returning `true` exhibits a rival multiset of the prefix (`rival_spec`), which lifts to the whole set and contradicts validity (`not_rival_full`). The tests `nonCanon` and `gcdBad` only fire on prefixes that contradict the minimality in Step 2.

**Step 4 (walking the search).** Write $v_i=s_i\in[0,N)$. In the unit-root case coverage 1 with $c=v_2$, $d=v_3$ gives a block of `checkUnit` that contains the branch $0,1,v_2,v_3$; in the other case coverage 2 with $r=v_1$, $x=v_2$ gives a block of `checkRoot` containing $0,v_1,v_2$. By Step 3 no pruning test fires along the branch $v_0,\dots,v_6$, so the lemmas `walkTop`, `walk` and `walkLast` follow it down to depth $7$, where `search` has no fuel left and returns `false`, contradicting the value `true` given by the coverage hypothesis.

**Formalization Note** The proof is a direct Lean proof using only Mathlib and the two imported definition files; no theorem is imported. All search facts enter only through the two coverage hypotheses."""


def part_expl(P, p):
    nodes = sum(P["chunks"][i][3] for i in P["parts"][p])
    return (rf"Each conjunct is a closed Boolean computation from `MinModulusSevenSearch`, so the "
            rf"statement is decidable and is proved by evaluation in the Lean kernel "
            rf"(`decide +kernel`), one lemma per conjunct. No `native_decide` and no additional "
            rf"axioms are used." + "\n\n"
            + rf"Together the {len(P['parts'][p])} searches of this part visit {nodes:,} nodes "
            rf"(counted by an independent C implementation of the same search). The meaning of a "
            rf"`true` value is given by the soundness theorem "
            rf"`MinModulusSeven.not_validTuple_of_search_checks`.")


def mod_expl(P, inline):
    N, e = P["N"], P["e"]
    src = ("the search lemmas proved in this file by `decide +kernel`" if inline else
           f"the {len(P['parts'])} part theorems `MinModulusSeven.search_seven_mod_{N}_part0`, …, "
           f"`part{len(P['parts'])-1}`")
    divs = [r for r in range(2, N) if N % r == 0]
    return (rf"We apply `MinModulusSeven.not_validTuple_of_search_checks` with $N={N}$ and "
            rf"$e=\varphi({N})-1={e}$, so it remains to check its two coverage hypotheses using "
            + src + "." + "\n\n"
            + rf"**Coverage 1.** The range $2\le c\le {N-2}$ is split into the consecutive blocks of "
            rf"the search. For a block $c_{{lo}}\le c\le c_{{hi}}$ covered by "
            rf"`checkUnitRange {N} {e} clo chi`, the lemma `unitRange_spec` gives "
            rf"`checkUnit {N} {e} c (c+1) {N-1}`, whose interval contains every $c<d<{N}$. A single "
            rf"$c$ with a large search tree is instead split by its fourth point $d$ into intervals "
            rf"$[d_{{lo}},d_{{hi}}]$, each a separate `checkUnit` fact. A case split on $c$ (and $d$) "
            rf"with `omega` selects the right fact." + "\n\n"
            + rf"**Coverage 2.** For $1<r<{N}$ we split on $r$; non-divisors are excluded by "
            rf"`omega`, and for each divisor $r\in\{{{', '.join(map(str, divs))}\}}$ the interval "
            rf"$r<x<{N}$ is covered by `checkRoot` facts." + "\n\n"
            + rf"In total the search for $N={N}$ visits {P['nodes']:,} nodes.")


EVEN_EXPL = r"""We prove that for even $N$ with $0<N<124$ no $g:\mathrm{Fin}\,7\to\mathbb Z/N\mathbb Z$ is valid.

**Small moduli.** A valid tuple has distinct entries: if $g_i=g_j$ with $i\ne j$, the vector equal to $2$ at $i$, $0$ at $j$ and $1$ elsewhere is a second solution. Hence a valid $g$ is injective and $7\le |\mathbb Z/N\mathbb Z|=N$, which excludes $N=2,4,6$.

**Remaining moduli.** For even $N$ with $8\le N\le 122$ we split into the $58$ cases $N=8,10,\dots,122$ by a linear chain of comparisons with `omega`, and close each case with the corresponding child theorem `MinModulusSeven.not_validTuple_seven_mod_N`. Each child is an exhaustive, kernel-checked search, reduced to the common soundness theorem `MinModulusSeven.not_validTuple_of_search_checks`.

Over all $58$ moduli the searches visit about $16.5$ million nodes; the largest is $N=120$ with $2{,}298{,}629$ nodes, split into $17$ parts."""

MAIN_EXPL = r"""We prove, for $2\le n\le 7$, $N>0$ and $g:\mathrm{Fin}\,n\to\mathbb Z/N\mathbb Z$ injective and valid,
$$N\ \ge\ 2^n-2^{\lfloor\log_2 n\rfloor}.$$

**Dimensions $2\le n\le 6$.** This is exactly `""" + SIX + r"""`.

**Dimension $7$.** Here $\lfloor\log_2 7\rfloor=2$ and the bound is $2^7-2^2=124$. Suppose $N<124$. If $N$ is even, `""" + EVEN + r"""` says that $g$ is not valid. If $N$ is odd then $N<127$, and `""" + ODD + r"""` says that $g$ is not valid; that theorem is stated with `MinModulus.ValidTuple`, whose definition is literally the same formula as `MinModulusMission.ValidTuple`, so the hypothesis transfers by unfolding. Either way we contradict validity.

**Formalization Note** The odd case is an existing Proved theorem of the mission; the even case is new and rests on exhaustive searches checked by the Lean kernel."""


# ---------------------------------------------------------------------------------------------
# build everything
# ---------------------------------------------------------------------------------------------
def main():
    manifest = {"definition": None, "problems": [], "proofs": []}

    # definition file = Seven/Defs.lean + unitRange_spec
    defs = open(os.path.join(ROOT, "Seven", "Defs.lean")).read()
    spec = '''
/-- `checkUnitRange` unfolds to `checkUnit` at each third point of its range. -/
theorem unitRange_spec {N e clo chi : Nat} (h : checkUnitRange N e clo chi = true) (c : Nat)
    (h1 : clo ≤ c) (h2 : c ≤ chi) : checkUnit N e c (c + 1) (N - 1) = true := by
  simp only [checkUnitRange, List.all_eq_true, List.mem_range] at h
  have := h (c - clo) (by omega)
  rwa [show clo + (c - clo) = c by omega] at this

end MinModulusSeven.C7Defs
'''
    defs = defs.rstrip()
    assert defs.endswith("end MinModulusSeven.C7Defs")
    defs = defs[: -len("end MinModulusSeven.C7Defs")].rstrip() + "\n" + spec
    write(f"Definitions/Def_{DEF}.lean", defs)
    manifest["definition"] = dict(
        definition_name=DEF,
        definition_title=r"Kernel-evaluable search for valid seven-subsets of $\mathbb Z/N\mathbb Z$",
        definition=defs, natural_language_statement=DEF_NL, source=SOURCE, tags=TAGS)

    def add_problem(name, title, pre, binders, nl):
        fs = stmt(name, binders)
        write(f"Theorems/Thm_{slug(name)}.lean", pre + "\n\n" + fs + "\n")
        manifest["problems"].append(dict(
            theorem_name=name, theorem_title=title, formal_statement=fs,
            natural_language_statement=nl, preamble=pre, source=SOURCE, tags=TAGS))

    def add_proof(name, sol, expl, kind):
        write(f"Solutions/Sol_{slug(name)}.lean", sol)
        manifest["proofs"].append(dict(theorem_name=name, solution=f"Solutions/Sol_{slug(name)}.lean",
                                       explanation=expl, kind=kind))

    # soundness
    add_problem(SOUND, "Soundness of the kernel search for valid seven-subsets modulo $N$",
                PRE_SOUND, SOUND_BINDERS, SOUND_NL)
    core = open(os.path.join(ROOT, "Seven", "Core.lean")).read()
    core = core.replace("import Definitions.PlatformValidTuple",
                        "import Definitions.Def_MinModulusValidTuple")
    core = core.replace("import Seven.Defs", "import Definitions.Def_MinModulusSevenSearch")
    core = re.sub(r"theorem unitRange_spec .*?\n\n", "", core, flags=re.S)
    assert "unitRange_spec" not in core
    core = core.rstrip() + "\n\nnamespace MinModulusSeven\n\n" + INJ_LEMMA + "\nend MinModulusSeven\n\n"
    core += (f"{OPEN_DEFS} in\ntheorem solution {SOUND_BINDERS} := by\n"
             "  have : NeZero N := ⟨by omega⟩\n  intro hg\n"
             "  exact MinModulusSeven.C7Core.not_validTuple_of_checks hN8 e hU hR g\n"
             "    (MinModulusSeven.injective_of_validTuple hg) hg\n")
    add_proof(SOUND, core, SOUND_EXPL, "soundness")

    # parts and moduli
    for N in EVENS:
        P = PLANS[N]
        inline = len(P["parts"]) == 1
        ns = f"MinModulusSeven.Cert{N}"
        if not inline:
            for p in range(len(P["parts"])):
                name = PARTN(N, p)
                add_problem(name,
                            rf"Search blocks for valid seven-subsets modulo ${N}$, part {p+1} of {len(P['parts'])}",
                            PRE_DEF_ONLY, ":\n    " + conj(P, P["parts"][p]), part_nl(P, p))
                L, proof = chunk_lemmas(P, p, ns)
                sol = (PRE_DEF_ONLY + "\n\n" + "\n".join(L) + "\n"
                       + f"theorem solution :\n    {conj(P, P['parts'][p])} :=\n  {proof}\n")
                add_proof(name, sol, part_expl(P, p), "part")
        name = MOD(N)
        add_problem(name, rf"No valid seven-tuple modulo ${N}$", PRE_VALID,
                    f"(g : Fin 7 → ZMod {N}) : ¬ MinModulusMission.ValidTuple g", mod_nl(N))
        imports = [f"import {thm_mod(SOUND)}"]
        body = []
        if inline:
            L, proof = chunk_lemmas(P, 0, ns)
            body += L
            body.append(f"theorem {ns}.part0 :\n    {conj(P, P['parts'][0])} :=\n  {proof}\n")
            partname = lambda p: f"{ns}.part{p}"
        else:
            imports += [f"import {thm_mod(PARTN(N, p))}" for p in range(len(P["parts"]))]
            partname = lambda p: PARTN(N, p)
        body.append(f"namespace {ns}\n")
        body += cover_proofs(P, partname)
        body.append(f"end {ns}\n")
        body.append(f"theorem solution (g : Fin 7 → ZMod {N}) : ¬ MinModulusMission.ValidTuple g :=\n"
                    f"  MinModulusSeven.not_validTuple_of_search_checks (by norm_num) {P['e']}\n"
                    f"    {ns}.hU {ns}.hR g\n")
        sol = "\n".join(imports) + "\n\n" + OPEN_DEFS + "\n\n" + "\n".join(body)
        add_proof(name, sol, mod_expl(P, inline), "modulus")

    # even assembly
    add_problem(EVEN, "No valid seven-tuple modulo an even $N$ below $124$", PRE_VALID,
                EVEN_BINDERS, EVEN_NL)
    L = [f"import {thm_mod(MOD(N))}" for N in EVENS]
    L += ["", "namespace MinModulusSeven.EvenAux", "", INJ_LEMMA, "end MinModulusSeven.EvenAux", ""]
    L.append(f"theorem solution {EVEN_BINDERS} := by\n  intro hvalid\n"
             "  have hinj := MinModulusSeven.EvenAux.injective_of_validTuple hvalid\n"
             "  have : NeZero N := ⟨by omega⟩\n"
             "  have h7 : 7 ≤ N := by\n"
             "    have := Fintype.card_le_of_injective g hinj\n"
             "    simpa [ZMod.card] using this\n"
             "  obtain ⟨k, hk⟩ := hN")
    for N in EVENS[:-1]:
        L.append(f"  rcases Nat.lt_or_ge N {N + 2} with hc | hc\n"
                 f"  · obtain rfl : N = {N} := by omega\n"
                 f"    exact {MOD(N)} g hvalid")
    L.append(f"  obtain rfl : N = 122 := by omega\n  exact {MOD(122)} g hvalid\n")
    add_proof(EVEN, "\n".join(L), EVEN_EXPL, "even")

    # main
    add_problem(MAIN, "The min-modulus conjecture through dimension seven", PRE_VALID, MAIN_BINDERS,
                MAIN_NL)
    sol = (f"import {thm_mod(SIX)}\nimport {thm_mod(ODD)}\nimport {thm_mod(EVEN)}\n\n"
           f"theorem solution {MAIN_BINDERS} := by\n"
           "  rcases Nat.lt_or_ge n 7 with h6 | h7\n"
           f"  · exact {SIX} n N hn (by omega) hN g hdistinct hvalid\n"
           "  obtain rfl : n = 7 := by omega\n"
           "  have hlog : Nat.log 2 7 = 2 := by\n"
           "    rw [Nat.log_eq_iff (by norm_num)]; norm_num\n"
           "  rw [hlog]\n  norm_num\n  by_contra hlt\n  rw [not_le] at hlt\n"
           "  rcases Nat.even_or_odd N with he | ho\n"
           f"  · exact {EVEN} he hN (by omega) g hvalid\n"
           f"  · exact {ODD} ho (by omega) g\n"
           "      (fun k hk hs => hvalid k hk hs)\n")
    add_proof(MAIN, sol, MAIN_EXPL, "main")

    # local mirrors of the two existing platform theorems (statements copied from the site)
    write(f"Theorems/Thm_{slug(SIX)}.lean",
          "import Definitions.Def_MinModulusValidTuple\n\n" + stmt(SIX, """(n N : ℕ) (hn : 2 ≤ n) (hsmall : n ≤ 6) (hN : 0 < N)
    (g : Fin n → ZMod N) (hdistinct : Function.Injective g)
    (hvalid : MinModulusMission.ValidTuple g) :
    2 ^ n - 2 ^ Nat.log 2 n ≤ N""") + "\n")
    write(f"Theorems/Thm_{slug(ODD)}.lean",
          "import Definitions.Def_MinModulusOddThreeSums\n\nopen MinModulus\n\n" + stmt(ODD, """{N : ℕ}
    (hN : Odd N) (hsmall : N < 127) (g : Fin 7 → ZMod N) : ¬ ValidTuple g""") + "\n")

    with open(os.path.join(ROOT, "submit", "manifest.json"), "w") as f:
        json.dump(manifest, f, ensure_ascii=False, indent=1)
    print("definition: 1")
    print("problems:", len(manifest["problems"]))
    print("proofs:", collections.Counter(p["kind"] for p in manifest["proofs"]))


if __name__ == "__main__":
    main()
