# Relation-level W: reproducible runs, commit fcfbe89

Source definition: https://github.com/Sun16z/min-modulus-gap/blob/fcfbe89/RESEARCH_NOTES.md (§6.19–6.23). All groups in the optimization are finite abelian of odd order, with no modulus cap. No changes to the GitHub repository.

## Results

| n | candidates | lower numerator / 2^n | upper numerator / 2^n | status |
|---|---:|---:|---:|---|
| 1 | 24 | 21/2 | 21/2 | verified certificate |
| 2 | 81 | 50/4 | 50/4 | verified certificate |
| 3 | 255 | 100/8 | 100/8 | verified certificate |
| 4 | 786 | 202/16 | 368/16 | incomplete search; upper is the integer search bound, no independent completed certificate for it |

`witnesses.json` gives complete positive-weight relation families, exact rational weights, cyclic witnesses, and individual anchor contributions. `check_witnesses.py` independently checks all s-multisets and the direct W count. `random.json` contains 1,000 accepted distinct random sets each at s=6,7,8; no counterexample. This is not exhaustive sampling; the n=3 certificate covers every odd modulus including those <=300.

## Dependencies
Python 3 with NumPy, SymPy, SciPy (only the optional MILP driver requires SciPy); C++17 compiler (g++, supports __int128). Run from this directory. Candidate IDs and all proof indices are zero-based. Integer weight = rational W contribution times 2^n. All lattice arithmetic is exact; C++ checked subtraction uses __int128 intermediates. No floating solver bound is used as an exact certificate.

```
python -m pip install numpy sympy scipy
python check_witnesses.py
python search.py
for n in 1 2 3 4; do python input_fast.py "$n"; done
g++ -O3 -std=c++17 fast_cert.cpp -o fast_cert
for n in 1 2 3; do
  ./fast_cert 999 "cert$n.txt" < "input$n.txt"
  python verify_certificate.py "$n" "cert$n.txt"
done
python verify_certificate.py 1 cert1.txt --minimal
python verify_certificate.py 2 cert2.txt --minimal
# n=3 optional independent minimality audit; slower, not run in the recorded run:
python verify_certificate.py 3 cert3.txt --minimal
# Pure MILP + inclusion-minimal cuts (symmetry closure); n=1 finished, n=2 timed out in recorded run:
python milp_cuts.py 1 10
python milp_cuts.py 2 12
# Partial n=4 solver. Time-limited results depend on hardware.
g++ -O3 -std=c++17 fast_orbit.cpp -o fast_orbit
./fast_orbit 18 < input4.txt
```

## Candidate generation and exact oracle

`solve_w.py` uses all 21 terms of §6.22. For each anchor a in the distinguished triple, the other two coefficient slots are minus the shift (p,q); choose each external coordinate in {-1,0,1}; the anchor slot is p+q-sum(u). Weight is h*2^(n-support(u)), summed after identifying z and -z. Discard a relation if its 2-primitive is a nonzero forbidden vector. The HNF of the first s-1 coordinates represents the lattice in the basis e_i-e_last. Repeated mod-2 dependence of HNF basis columns yields a new integral half-sum until the columns are independent mod 2. Test every nonzero Delta point for exact membership. Symmetry permutes the first three and the other n coordinates independently.

## Certificate format (integer-scaled, rational dual covers)

This is an integer branch-and-cut certificate, not a single global continuous LP dual. `TARGET n B` specifies the claimed upper bound B/2^n. `R i` starts a symmetry-representative root. Each `B i` branches on including i (then its recursive subtree) and excludes i from the remainder. `X i witness k j1 ... jk` certifies that inclusion is impossible: the listed inclusion-minimal subfamily of selected relations plus i generates the forbidden vector at index `witness` in Delta after 2-saturation. `U v b k ...` terminates a branch: selected integer weight v plus remaining upper bound b <= B; for each of k conflict classes the line contains its integer multiplier, size and members. Each class consists of pairwise incompatible relations and therefore has a valid inequality sum x <= 1. Its multiplier divided by 2^n is rational and covers all member weights; the sum of the multipliers divided by 2^n gives the dual bound for that branch. The verifier checks complete coverage, all conflict classes, every X witness and root orbit representatives. `END nodes cuts leaves` proves full exhaustion. A `B` branch need not be feasible for the upper proof to be valid; the feasible lower-bound witnesses are verified separately. Optional `--minimal` checks inclusion-minimality of all cuts, which the C++ generator obtains by deletion; independent minimality audit completed for n=1,2, not for n=3. All three certificate upper bounds independently checked with Python/SymPy, with no tolerance or floating-point proof step.

The n=4 recorded output `fast4_orbit.txt` is a partial exact-search interval, not a completed branch certificate. A longer attempt was interrupted; no extra result is claimed. `milp2.json` last timed-out feasible solver point is not the best known solution. The exact n=2 optimum comes from the independently verified certificate, not the MILP status.
