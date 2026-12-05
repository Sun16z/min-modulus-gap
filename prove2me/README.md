# Dimension seven on Prove2Me

This directory is the source of the Prove2Me submission of

```lean
theorem MinModulusMission.min_modulus_conjecture_through_seven
    (n N : ℕ) (hn : 2 ≤ n) (hsmall : n ≤ 7) (hN : 0 < N)
    (g : Fin n → ZMod N) (hdistinct : Function.Injective g)
    (hvalid : MinModulusMission.ValidTuple g) :
    2 ^ n - 2 ^ Nat.log 2 n ≤ N
```

for the mission *The min-modulus conjecture for unique multiset sums*. For `n = 7` the bound is
`N ≥ 124`.

## How the proof is split

| Platform object | Count | What it says |
|---|---|---|
| definition `MinModulusSevenSearch` | 1 | the search, in plain `Nat`/`List`/`Bool` (no Mathlib) |
| `MinModulusSeven.not_validTuple_of_search_checks` | 1 | soundness: coverage facts for `N ≥ 8` ⇒ no valid 7-tuple mod `N` |
| `MinModulusSeven.search_seven_mod_N_partK` | 102 | search blocks for `N = 84, 88, …, 122`, each proved by `decide +kernel` |
| `MinModulusSeven.not_validTuple_seven_mod_N` | 58 | no valid 7-tuple mod `N`, for every even `8 ≤ N ≤ 122` |
| `MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four` | 1 | even `0 < N < 124` |
| `MinModulusMission.min_modulus_conjecture_through_seven` | 1 | the statement above |

The odd moduli `N < 127` come from the existing Proved platform theorem
`MinModulus.not_validTuple_seven_of_odd_lt_one_hundred_twenty_seven`, and `n ≤ 6` from
`MinModulusMission.min_modulus_conjecture_through_six`.

Moduli up to 82 and `N = 86` have small searches, so their search lemmas sit inside the
modulus file. Larger moduli are split into parts of at most 150,000 search nodes. Locally the
slowest part takes about 75 s (single job), against the platform's 300 s limit. Over all 58 even
moduli the search visits about 16.5 million nodes; `N = 120` alone visits 2,298,629, in 17 parts.

All proofs are checked by the Lean kernel. Nothing uses `native_decide`. `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for the soundness theorem and `[propext]` for a search
part.

## Connecting to the mission tree

`tools/gen_connect.py` prepares one more step for after the main theorem is public. The Open node
`MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core_below_145` (the `n ≤ 144`
residual of the minimal-critical leaf) assumes `n = 7 → Even N` and
`N < 2^n - 2^⌊log₂ n⌋`. So for `n = 7` it has `N` even and `N < 124`, which the even-modulus
theorem excludes. The reduction
`Solutions/Sol_MinModulusMission_no_minimal_critical_tuple_with_no_large_full_core_below_145.lean`
closes dimension seven and leaves the new child `…_from_eight_below_145` (`8 ≤ n ≤ 144`, every
other hypothesis verbatim). It is submitted with `submit/prove2me_submit.py --connect`, which
refuses to run until the even theorem is public.

## Files

* `Definitions/Def_MinModulusSevenSearch.lean` is the new definition. `Def_MinModulusValidTuple.lean`
  is a copy of the platform's file. `Def_MinModulusOddThreeSums.lean` is a **local stand-in**: it
  contains only `MinModulus.ValidTuple`, copied from jarfo/min-modulus `MinModulus/AbelianMin.lean`,
  which is all our solutions use from the platform file.
* `Theorems/Thm_*.lean` hold each statement exactly as submitted: preamble, then
  `theorem … := by sorry`.
* `Solutions/Sol_*.lean` hold the `theorem solution` files sent to `/verify`.
* `Seven/Defs.lean` and `Seven/Core.lean` are the sources the generator reads.
* `tools/gen_platform.py` writes `Definitions/`, `Theorems/`, `Solutions/` and `submit/manifest.json`.
* `tools/sizes.c` is an independent C implementation of the same search. It counts the nodes of
  every block, and it reports `FOUND` if it ever reaches a valid set. The outputs are
  `tools/sizes_small.txt` (`./sizes 8 63`) and `tools/sizes_all.txt` (`./sizes 64 123`). Neither
  contains `FOUND`.
* `submit/prove2me_submit.py` uploads everything as private and can resume after an interruption.
  `--make-public` is the separate, final step.

## Rebuilding locally

```bash
lake exe cache get
lake build Definitions Theorems
lake build Solutions.Sol_MinModulusMission_min_modulus_conjecture_through_seven
```

Building every file in `Solutions/` repeats the full kernel search: about two hours of CPU time.
