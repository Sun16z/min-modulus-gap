import MinModulusGap
import MinModulusGapHighMult
import MinModulusGapN5
import MinModulusGapN6

/-!
# Fonollosa Upper-Bound Constructions (`2^n - 4`, `2^n - 8`) & Exact Minimum-Modulus Equalities

This file establishes the matching **upper bounds** for Conjecture 1 of J. A. R. Fonollosa
(`arXiv:2607.08366`, 2026) for **all** `n`, and combines them with our lower bounds to prove
**exact equality (`IsLeast`)** for `n = 3, 4, 5, 6` in `ZMod N` and for `n = 2, 3, 4, 5` across
all non-elementary-2 finite abelian groups.

## Main Results (0 `sorry`, 0 `native_decide`, standard axioms only)

1. **Carry-Weight Invariant (`binWeight`)**:
   Defining `binWeight n S = 2 * (S / 2^n) + pop2 (S % 2^n)`, we prove `binWeight` is
   subadditive (`binWeight n (a + b) ≤ binWeight n a + binWeight n b`) and satisfies
   `binWeight n (2^i) = 1` for `i < n`, giving `binWeight n (∑ i, k i * 2^i) ≤ ∑ i, k i`.
2. **Universal Fonollosa Upper Bounds**:
   - `fonollosa_upper_bound_three`: `∃ A : Finset (ZMod 6), #A = 3 ∧ IsValidMod A`.
   - `fonollosa_upper_bound_sub_four`: for every `n ≥ 4`,
     `∃ A : Finset (ZMod (2^n - 4)), #A = n ∧ IsValidMod A`.
   - `fonollosa_upper_bound_sub_eight`: for every `n ≥ 8`,
     `∃ A : Finset (ZMod (2^n - 8)), #A = n ∧ IsValidMod A`.
3. **Exact Minimum Modulus Equalities (`IsLeast`, zero `native_decide`)**:
   - `exact_min_modulus_three` (`= 6`)
   - `exact_min_modulus_four` (`= 12`)
   - `exact_min_modulus_five` (`= 28`)
   - `exact_min_modulus_six` (`= 60`)
4. **Exact Minimum Non-Elementary-2 Finite Abelian Group Order (`n = 2..5`)**:
   - `exact_non_elem2_min_order_le_five`: for `2 ≤ n ≤ 5`, every non-elementary-2 finite abelian
     group carrying a valid `n`-tuple has `|G| ≥ 3 * 2^(n - 2)`, and this bound is attained by
     `ZMod 3 × (Fin (n - 2) → ZMod 2)`.
-/

open Finset
open scoped BigOperators

namespace MinModulusGap

section BinaryCarryWeight

/-- Self-contained binary popcount `pop2 n` (number of 1-bits in the binary expansion of `n`). -/
def pop2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + pop2 ((n + 1) / 2)

private lemma pop2_zero : pop2 0 = 0 := by simp [pop2]

private lemma pop2_one : pop2 1 = 1 := by simp [pop2]

private lemma pop2_eq_mod_add_div (n : ℕ) : pop2 n = n % 2 + pop2 (n / 2) := by
  cases n with
  | zero => simp [pop2]
  | succ k => rw [pop2]

private lemma pop2_two_mul_add (q r : ℕ) (hr : r < 2) : pop2 (2 * q + r) = r + pop2 q := by
  rw [pop2_eq_mod_add_div]
  have hmod : (2 * q + r) % 2 = r := by omega
  have hdiv : (2 * q + r) / 2 = q := by omega
  rw [hmod, hdiv]

private lemma pop2_two_pow (i : ℕ) : pop2 (2 ^ i) = 1 := by
  induction i with
  | zero => simpa using pop2_one
  | succ k ih =>
    rw [pow_succ', pop2_eq_mod_add_div]
    have hmod : (2 * 2 ^ k) % 2 = 0 := by omega
    have hdiv : (2 * 2 ^ k) / 2 = 2 ^ k := by omega
    rw [hmod, hdiv, zero_add, ih]

private lemma pop2_le_self : ∀ n : ℕ, pop2 n ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [pop2_zero]
    | succ k =>
      rw [pop2_eq_mod_add_div]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by decide)
      have hle := ih ((k + 1) / 2) hdiv
      omega

private lemma pop2_add_le : ∀ s a b : ℕ, a + b = s → pop2 (a + b) ≤ pop2 a + pop2 b := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hab
    cases s with
    | zero =>
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp [pop2_zero]
    | succ s' =>
      have hpa : pop2 a = a % 2 + pop2 (a / 2) := pop2_eq_mod_add_div a
      have hpb : pop2 b = b % 2 + pop2 (b / 2) := pop2_eq_mod_add_div b
      by_cases hcarry : a % 2 + b % 2 < 2
      · have hsum : a + b = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by omega
        rw [hsum, pop2_two_mul_add _ _ hcarry]
        have hlt : a / 2 + b / 2 < s' + 1 := by omega
        have hrec := ih (a / 2 + b / 2) hlt (a / 2) (b / 2) rfl
        omega
      · have hmod1 : a % 2 = 1 ∧ b % 2 = 1 := by omega
        have hsum : a + b = 2 * (a / 2 + b / 2 + 1) + 0 := by omega
        rw [hsum, pop2_two_mul_add _ _ (by decide), zero_add]
        have hlt1 : a / 2 + b / 2 < s' + 1 := by omega
        have h1 := ih (a / 2 + b / 2) hlt1 (a / 2) (b / 2) rfl
        have hlt2 : (a / 2 + b / 2) + 1 < s' + 1 := by omega
        have h2 := ih ((a / 2 + b / 2) + 1) hlt2 (a / 2 + b / 2) 1 rfl
        have hp1 : pop2 1 = 1 := pop2_one
        omega

/-- If `a, b < 2^n` and `a + b ≥ 2^n`, binary addition produces at least one carry, so
`pop2 (a + b) + 1 ≤ pop2 a + pop2 b`. -/
private lemma pop2_add_carry_le : ∀ n a b : ℕ, a < 2 ^ n → b < 2 ^ n → 2 ^ n ≤ a + b →
    pop2 (a + b) + 1 ≤ pop2 a + pop2 b := by
  intro n
  induction n with
  | zero => intro a b ha hb hge; simp at ha hb hge; omega
  | succ k ih =>
    intro a b ha hb hge
    have hpa : pop2 a = a % 2 + pop2 (a / 2) := pop2_eq_mod_add_div a
    have hpb : pop2 b = b % 2 + pop2 (b / 2) := pop2_eq_mod_add_div b
    by_cases hcarry : a % 2 + b % 2 < 2
    · have hsum : a + b = 2 * (a / 2 + b / 2) + (a % 2 + b % 2) := by omega
      rw [hsum, pop2_two_mul_add _ _ hcarry]
      have ha' : a / 2 < 2 ^ k := by rw [pow_succ'] at ha; omega
      have hb' : b / 2 < 2 ^ k := by rw [pow_succ'] at hb; omega
      have hge' : 2 ^ k ≤ a / 2 + b / 2 := by rw [pow_succ'] at hge; omega
      have hrec := ih (a / 2) (b / 2) ha' hb' hge'
      omega
    · have hmod1 : a % 2 = 1 ∧ b % 2 = 1 := by omega
      have hsum : a + b = 2 * (a / 2 + b / 2 + 1) + 0 := by omega
      rw [hsum, pop2_two_mul_add _ _ (by decide), zero_add]
      have h1 := pop2_add_le _ (a / 2) (b / 2) rfl
      have h2 := pop2_add_le _ (a / 2 + b / 2) 1 rfl
      have hp1 : pop2 1 = 1 := pop2_one
      omega

private lemma pop2_two_pow_add : ∀ n s : ℕ, s < 2 ^ n → pop2 (2 ^ n + s) = 1 + pop2 s := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0; simp [pop2_zero, pop2_one]
  | succ k ih =>
    intro s hs
    have hsum : 2 ^ (k + 1) + s = 2 * (2 ^ k + s / 2) + s % 2 := by
      rw [pow_succ']; omega
    rw [hsum, pop2_two_mul_add _ _ (Nat.mod_lt s (by decide))]
    have hs' : s / 2 < 2 ^ k := by rw [pow_succ'] at hs; omega
    rw [ih (s / 2) hs', pop2_eq_mod_add_div s]
    omega

private lemma pop2_two_pow_mul (k x : ℕ) : pop2 (2 ^ k * x) = pop2 x := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    have h := pop2_two_mul_add (2 ^ j * x) 0 (by decide)
    simpa [ih] using h

private lemma pop2_compl_two_pow_sub_one : ∀ n x : ℕ, x ≤ 2 ^ n - 1 →
    pop2 (2 ^ n - 1 - x) + pop2 x = n := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by omega
    subst hx0; simp [pop2_zero]
  | succ k ih =>
    intro x hx
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hx' : x / 2 ≤ 2 ^ k - 1 := by omega
    have hsub : 2 ^ (k + 1) - 1 - x = 2 * (2 ^ k - 1 - x / 2) + (1 - x % 2) := by omega
    rw [hsub, pop2_two_mul_add _ _ (by omega), pop2_eq_mod_add_div x]
    have hrec := ih (x / 2) hx'
    have hmod : x % 2 < 2 := Nat.mod_lt x (by decide)
    omega

/-- Carry-weight invariant `binWeight n S = 2 * (S / 2^n) + pop2 (S % 2^n)`. -/
def binWeight (n S : ℕ) : ℕ := 2 * (S / 2 ^ n) + pop2 (S % 2 ^ n)

private lemma binWeight_zero (n : ℕ) : binWeight n 0 = 0 := by
  simp [binWeight, pop2_zero]

private lemma binWeight_two_pow {n i : ℕ} (hi : i < n) : binWeight n (2 ^ i) = 1 := by
  have hlt : 2 ^ i < 2 ^ n := Nat.pow_lt_pow_right (by decide) hi
  simp [binWeight, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, pop2_two_pow]

/-- Subadditivity of `binWeight n`: `binWeight n (a + b) ≤ binWeight n a + binWeight n b`. -/
private lemma binWeight_add_le (n a b : ℕ) :
    binWeight n (a + b) ≤ binWeight n a + binWeight n b := by
  have hpow_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  set qa := a / 2 ^ n
  set ra := a % 2 ^ n
  set qb := b / 2 ^ n
  set rb := b % 2 ^ n
  have hra : ra < 2 ^ n := Nat.mod_lt a hpow_pos
  have hrb : rb < 2 ^ n := Nat.mod_lt b hpow_pos
  have ha : a = 2 ^ n * qa + ra := (Nat.div_add_mod a (2 ^ n)).symm
  have hb : b = 2 ^ n * qb + rb := (Nat.div_add_mod b (2 ^ n)).symm
  dsimp only [binWeight]
  change 2 * ((a + b) / 2 ^ n) + pop2 ((a + b) % 2 ^ n) ≤
    (2 * qa + pop2 ra) + (2 * qb + pop2 rb)
  by_cases hsum : ra + rb < 2 ^ n
  · have hdiv : (a + b) / 2 ^ n = qa + qb := by
      have : a + b = (ra + rb) + 2 ^ n * (qa + qb) := by linarith
      rw [this, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hsum, zero_add]
    have hmod : (a + b) % 2 ^ n = ra + rb := by
      have : a + b = (ra + rb) + 2 ^ n * (qa + qb) := by linarith
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
    rw [hdiv, hmod]
    have hpop := pop2_add_le _ ra rb rfl
    omega
  · push Not at hsum
    set s := ra + rb - 2 ^ n
    have hs_lt : s < 2 ^ n := by omega
    have hab_eq : a + b = s + 2 ^ n * (qa + qb + 1) := by
      have hs_add : s + 2 ^ n = ra + rb := Nat.sub_add_cancel hsum
      linarith
    have hdiv : (a + b) / 2 ^ n = qa + qb + 1 := by
      rw [hab_eq, Nat.add_mul_div_left _ _ hpow_pos, Nat.div_eq_of_lt hs_lt, zero_add]
    have hmod : (a + b) % 2 ^ n = s := by
      rw [hab_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
    rw [hdiv, hmod]
    have hcarry := pop2_add_carry_le n ra rb hra hrb hsum
    have h2pow : pop2 (ra + rb) = 1 + pop2 s := by
      have : ra + rb = 2 ^ n + s := by dsimp [s]; omega
      rw [this, pop2_two_pow_add n s hs_lt]
    omega

private lemma binWeight_mul_two_pow_le {n i : ℕ} (hi : i < n) (c : ℕ) :
    binWeight n (c * 2 ^ i) ≤ c := by
  induction c with
  | zero => simp [binWeight_zero]
  | succ k ih =>
    rw [Nat.succ_mul]
    calc binWeight n (k * 2 ^ i + 2 ^ i)
        ≤ binWeight n (k * 2 ^ i) + binWeight n (2 ^ i) := binWeight_add_le n _ _
      _ ≤ k + 1 := by rw [binWeight_two_pow hi]; omega

private lemma binWeight_sum_two_pow_le {n : ℕ} (k : Fin n → ℕ) :
    binWeight n (∑ i : Fin n, k i * 2 ^ i.val) ≤ ∑ i : Fin n, k i := by
  suffices ∀ (s : Finset (Fin n)),
      binWeight n (∑ i ∈ s, k i * 2 ^ i.val) ≤ ∑ i ∈ s, k i from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [binWeight_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    calc binWeight n (k a * 2 ^ a.val + ∑ i ∈ s, k i * 2 ^ i.val)
        ≤ binWeight n (k a * 2 ^ a.val) + binWeight n (∑ i ∈ s, k i * 2 ^ i.val) :=
          binWeight_add_le n _ _
      _ ≤ k a + ∑ i ∈ s, k i := Nat.add_le_add (binWeight_mul_two_pow_le a.isLt (k a)) ih

/-- Uniqueness of the `n`-term binary representation of `2^n - 1`:
if `∑ i : Fin n, k i = n` and `∑ i : Fin n, k i * 2^i = 2^n - 1`, then `∀ i, k i = 1`. -/
private lemma unique_rep_two_pow_sub_one : ∀ n : ℕ, ∀ k : Fin n → ℕ,
    ∑ i : Fin n, k i = n → ∑ i : Fin n, k i * 2 ^ i.val = 2 ^ n - 1 → ∀ i : Fin n, k i = 1 := by
  intro n
  induction n with
  | zero => intro k _ _ i; exact Fin.elim0 i
  | succ m ih =>
    intro k hsum hval
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hsplit_sum : k 0 + ∑ i : Fin m, k i.succ = m + 1 := by
      simpa [Fin.sum_univ_succ] using hsum
    have hsplit_val : k 0 + 2 * ∑ i : Fin m, k i.succ * 2 ^ i.val = 2 * 2 ^ m - 1 := by
      have h1 := hval
      rw [Fin.sum_univ_succ] at h1
      simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at h1
      have hmul : ∑ i : Fin m, k i.succ * (2 * 2 ^ i.val) =
          2 * ∑ i : Fin m, k i.succ * 2 ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul] at h1
      exact h1
    have hk0_odd : k 0 % 2 = 1 := by omega
    set t := k 0 / 2
    have hk0_eq : k 0 = 2 * t + 1 := by omega
    have hrem_val : t + ∑ i : Fin m, k i.succ * 2 ^ i.val = 2 ^ m - 1 := by omega
    have hbw_rem : binWeight m (t + ∑ i : Fin m, k i.succ * 2 ^ i.val) = m := by
      rw [hrem_val]
      have hlt : 2 ^ m - 1 < 2 ^ m := by omega
      have hcomp := pop2_compl_two_pow_sub_one m 0 (by omega)
      simp only [Nat.sub_zero, pop2_zero, add_zero] at hcomp
      simp [binWeight, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, hcomp]
    have hbw_t : binWeight m t ≤ t := by
      dsimp only [binWeight]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [pow_zero, Nat.div_one, Nat.mod_one, pop2_zero, add_zero]
        have ht0 : t = 0 := by omega
        omega
      · have h2m : 2 ≤ 2 ^ m := by
          obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
          rw [pow_succ']; have := Nat.one_le_pow r 2 (by decide); omega
        have hpop := pop2_le_self (t % 2 ^ m)
        have hdiv := Nat.div_add_mod t (2 ^ m)
        have hmul_le : 2 * (t / 2 ^ m) ≤ 2 ^ m * (t / 2 ^ m) :=
          Nat.mul_le_mul_right (t / 2 ^ m) h2m
        omega
    have hbw_le : binWeight m (t + ∑ i : Fin m, k i.succ * 2 ^ i.val) ≤
        t + ∑ i : Fin m, k i.succ := by
      calc binWeight m (t + ∑ i : Fin m, k i.succ * 2 ^ i.val)
          ≤ binWeight m t + binWeight m (∑ i : Fin m, k i.succ * 2 ^ i.val) :=
            binWeight_add_le m _ _
        _ ≤ t + ∑ i : Fin m, k i.succ := Nat.add_le_add hbw_t (binWeight_sum_two_pow_le _)
    have ht0 : t = 0 := by omega
    have hk0_1 : k 0 = 1 := by omega
    have hsucc_sum : ∑ i : Fin m, k i.succ = m := by omega
    have hsucc_val : ∑ i : Fin m, k i.succ * 2 ^ i.val = 2 ^ m - 1 := by omega
    have hsucc_all := ih (fun i => k i.succ) hsucc_sum hsucc_val
    intro i
    refine Fin.cases hk0_1 hsucc_all i

end BinaryCarryWeight

section FonollosaUpperBounds

/-- Master validity lemma for Fonollosa's set `{2^i - 1 : i < n}` modulo `N = 2^n - 2^c`:
whenever `c ≥ 1`, `2^c ≤ n`, and `2^(n - c) * (2^n - 2^c) > n * 2^(n - 1)`,
the set `{2^i - 1 : i < n}` is a valid `n`-element subset of `ZMod (2^n - 2^c)`. -/
private lemma fonollosa_valid_sub_two_pow {n c : ℕ} (_hc : 1 ≤ c) (hcn : 2 ^ c ≤ n)
    (hbig : n * 2 ^ (n - 1) < 2 ^ (n - c) * (2 ^ n - 2 ^ c)) :
    ∃ A : Finset (ZMod (2 ^ n - 2 ^ c)), #A = n ∧ IsValidMod A := by
  have h2c_lt : 2 ^ c < 2 ^ n := by
    have hcn_lt : c < n := by
      have : c < 2 ^ c := Nat.lt_two_pow_self
      omega
    exact Nat.pow_lt_pow_right (by decide) hcn_lt
  set N : ℕ := 2 ^ n - 2 ^ c
  have hN_pos : 0 < N := by omega
  have : NeZero N := ⟨Nat.ne_of_gt hN_pos⟩
  have hn_pos : 1 ≤ n := by
    have : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
    omega
  have hlt_N : ∀ i : Fin n, 2 ^ i.val - 1 < N := by
    intro i
    have hi_le : i.val ≤ n - 1 := by omega
    have hpow_le : 2 ^ i.val ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hi_le
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    have h2c_le : 2 ^ c ≤ 2 ^ (n - 1) := by
      have hc_le : c ≤ n - 1 := by
        have : c < 2 ^ c := Nat.lt_two_pow_self
        omega
      exact Nat.pow_le_pow_right (by decide) hc_le
    omega
  let f : Fin n → ZMod N := fun i => ((2 ^ i.val - 1 : ℕ) : ZMod N)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval := congrArg ZMod.val hij
    simp only [f, ZMod.val_natCast, Nat.mod_eq_of_lt (hlt_N i), Nat.mod_eq_of_lt (hlt_N j)] at hval
    have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_pow _ 2 (by decide)
    have h2 : 1 ≤ 2 ^ j.val := Nat.one_le_pow _ 2 (by decide)
    have hpow_eq : 2 ^ i.val = 2 ^ j.val := by omega
    exact Fin.ext (Nat.pow_right_injective (by decide : 1 < 2) hpow_eq)
  let A : Finset (ZMod N) := Finset.univ.image f
  have hA_card : #A = n := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨A, hA_card, ?_⟩
  intro m hm_sum hm_val
  let k : Fin n → ℕ := fun i => m (f i)
  have hk_sum : ∑ i : Fin n, k i = n := by
    have h1 : ∑ a ∈ A, m a = ∑ i : Fin n, k i :=
      Finset.sum_image (fun i _ j _ h => hf_inj h)
    omega
  have hk_mod : ((∑ i : Fin n, k i * 2 ^ i.val : ℕ) : ZMod N) = ((2 ^ n - 1 : ℕ) : ZMod N) := by
    have hA_lhs : ∑ a ∈ A, (m a : ZMod N) * a =
        ∑ i : Fin n, (k i : ZMod N) * ((2 ^ i.val : ℕ) : ZMod N) - (n : ZMod N) := by
      rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
      have hterm : ∀ i : Fin n, (m (f i) : ZMod N) * f i =
          (k i : ZMod N) * ((2 ^ i.val : ℕ) : ZMod N) - (k i : ZMod N) := by
        intro i
        have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_pow _ 2 (by decide)
        dsimp [k, f]
        rw [Nat.cast_sub h1, Nat.cast_one, mul_sub, mul_one]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Nat.cast_sum, hk_sum]
    have hA_rhs : ∑ a ∈ A, a = ((2 ^ n - 1 : ℕ) : ZMod N) - (n : ZMod N) := by
      rw [Finset.sum_image (fun i _ j _ h => hf_inj h)]
      have hterm : ∀ i : Fin n, f i = ((2 ^ i.val : ℕ) : ZMod N) - 1 := by
        intro i
        have h1 : 1 ≤ 2 ^ i.val := Nat.one_le_pow _ 2 (by decide)
        dsimp [f]; rw [Nat.cast_sub h1, Nat.cast_one]
      rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib]
      have hgeom : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ j)]
        have := Nat.geomSum_eq (by decide : 2 ≤ 2) n
        simpa using this
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← Nat.cast_sum, hgeom]
    rw [hA_lhs, hA_rhs] at hm_val
    have hcancel := sub_left_inj.mp hm_val
    simpa [Nat.cast_sum, Nat.cast_mul] using hcancel
  set S : ℕ := ∑ i : Fin n, k i * 2 ^ i.val
  have hS_ge : n ≤ S := by
    calc n = ∑ i : Fin n, k i := hk_sum.symm
      _ ≤ ∑ i : Fin n, k i * 2 ^ i.val :=
          Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hS_le : S ≤ n * 2 ^ (n - 1) := by
    calc S = ∑ i : Fin n, k i * 2 ^ i.val := rfl
      _ ≤ ∑ i : Fin n, k i * 2 ^ (n - 1) :=
          Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (∑ i : Fin n, k i) * 2 ^ (n - 1) := (Finset.sum_mul ..).symm
      _ = n * 2 ^ (n - 1) := by rw [hk_sum]
  have hS_eq : S = 2 ^ n - 1 := by
    rcases lt_trichotomy S (2 ^ n - 1) with hlt | heq | hgt
    · exfalso
      have hdvd : N ∣ (2 ^ n - 1) - S := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (le_of_lt hlt), hk_mod, sub_self]
      have hpos : 0 < (2 ^ n - 1) - S := by omega
      have hle : N ≤ (2 ^ n - 1) - S := Nat.le_of_dvd hpos hdvd
      omega
    · exact heq
    · exfalso
      have hdvd : N ∣ S - (2 ^ n - 1) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (le_of_lt hgt), hk_mod, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      rw [mul_comm N q] at hq
      have hq_pos : 1 ≤ q := by
        by_contra h0
        have hq0 : q = 0 := by omega
        rw [hq0, zero_mul] at hq
        omega
      have hS_form : S = (2 ^ n - 1) + q * N := by omega
      have hq_lt : q < 2 ^ (n - c) := by
        by_contra hge
        push Not at hge
        have h1 : 2 ^ (n - c) * N ≤ q * N := Nat.mul_le_mul_right N hge
        omega
      have hq_2c_lt : q * 2 ^ c < 2 ^ n := by
        have h1 : q * 2 ^ c < 2 ^ (n - c) * 2 ^ c := Nat.mul_lt_mul_of_pos_right hq_lt (Nat.two_pow_pos c)
        have h2 : 2 ^ (n - c) * 2 ^ c = 2 ^ n := by
          rw [← pow_add, Nat.sub_add_cancel (by
            have : c < 2 ^ c := Nat.lt_two_pow_self; omega)]
        omega
      have hS_split : S = (2 ^ n - 1 - q * 2 ^ c) + 2 ^ n * q := by
        have h1 : q * N + q * 2 ^ c = 2 ^ n * q := by
          dsimp [N]; rw [← mul_add, Nat.sub_add_cancel (le_of_lt h2c_lt), mul_comm]
        omega
      have hrem_lt : 2 ^ n - 1 - q * 2 ^ c < 2 ^ n := by omega
      have hdiv : S / 2 ^ n = q := by
        rw [hS_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hrem_lt, zero_add]
      have hmod : S % 2 ^ n = 2 ^ n - 1 - q * 2 ^ c := by
        rw [hS_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrem_lt]
      have hbw_eq : binWeight n S = 2 * q + (n - pop2 q) := by
        dsimp only [binWeight]
        rw [hdiv, hmod]
        have hcompl := pop2_compl_two_pow_sub_one n (q * 2 ^ c) (by omega)
        have hmul_pop : pop2 (q * 2 ^ c) = pop2 q := by
          rw [mul_comm, pop2_two_pow_mul]
        rw [hmul_pop] at hcompl
        omega
      have hpop_le : pop2 q ≤ q := pop2_le_self q
      have hbw_le : binWeight n S ≤ n := by
        calc binWeight n S ≤ ∑ i : Fin n, k i := binWeight_sum_two_pow_le k
          _ = n := hk_sum
      omega
  have hall_k : ∀ i : Fin n, k i = 1 := unique_rep_two_pow_sub_one n k hk_sum hS_eq
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
  exact hall_k i

/-- **Fonollosa Upper Bound at `n = 3` (`N = 6`)**: `{0, 1, 3} ⊆ ZMod 6` is valid. -/
theorem fonollosa_upper_bound_three :
    ∃ A : Finset (ZMod 6), #A = 3 ∧ IsValidMod A := by
  have h := fonollosa_valid_sub_two_pow (n := 3) (c := 1) (by decide) (by decide) (by norm_num)
  simpa using h

/-- **HEADLINE THEOREM (Universal Fonollosa Upper Bound `N_min(n) ≤ 2^n - 4` for `n ≥ 4`)**:
For every `n ≥ 4`, `{0, 1, 3, …, 2^(n-1) - 1}` is a valid `n`-element subset of `ZMod (2^n - 4)`. -/
theorem fonollosa_upper_bound_sub_four (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Finset (ZMod (2 ^ n - 4)), #A = n ∧ IsValidMod A := by
  have hbig : n * 2 ^ (n - 1) < 2 ^ (n - 2) * (2 ^ n - 2 ^ 2) := by
    have hpow_ge : ∀ d : ℕ, 4 ≤ d → 2 * d < 2 ^ d - 4 := by
      intro d hd
      induction d with
      | zero => omega
      | succ k ih =>
        by_cases hk4 : k < 4
        · have hk3 : k = 3 := by omega
          subst hk3; norm_num
        · have hrec := ih (by omega)
          rw [pow_succ']
          omega
    have h2n : 2 * n < 2 ^ n - 4 := hpow_ge n hn
    have h1 : 2 ^ (n - 2) * (2 * n) < 2 ^ (n - 2) * (2 ^ n - 4) :=
      Nat.mul_lt_mul_of_pos_left h2n (Nat.two_pow_pos _)
    have h2 : 2 * 2 ^ (n - 2) = 2 ^ (n - 1) := by
      rw [← pow_succ', show (n - 2) + 1 = n - 1 by omega]
    have h3 : n * 2 ^ (n - 1) = 2 ^ (n - 2) * (2 * n) := by
      rw [← h2]; ring
    have h22 : 2 ^ 2 = 4 := by norm_num
    rw [h22, h3]
    exact h1
  have h := fonollosa_valid_sub_two_pow (n := n) (c := 2) (by decide) (by omega) hbig
  simpa using h

/-- **HEADLINE THEOREM (Universal Fonollosa Upper Bound `N_min(n) ≤ 2^n - 8` for `n ≥ 8`)**:
For every `n ≥ 8`, `{0, 1, 3, …, 2^(n-1) - 1}` is a valid `n`-element subset of `ZMod (2^n - 8)`. -/
theorem fonollosa_upper_bound_sub_eight (n : ℕ) (hn : 8 ≤ n) :
    ∃ A : Finset (ZMod (2 ^ n - 8)), #A = n ∧ IsValidMod A := by
  have hbig : n * 2 ^ (n - 1) < 2 ^ (n - 3) * (2 ^ n - 2 ^ 3) := by
    have hpow_ge : ∀ d : ℕ, 8 ≤ d → 4 * d < 2 ^ d - 8 := by
      intro d hd
      induction d with
      | zero => omega
      | succ k ih =>
        by_cases hk8 : k < 8
        · have hk7 : k = 7 := by omega
          subst hk7; norm_num
        · have hrec := ih (by omega)
          rw [pow_succ']
          omega
    have h4n : 4 * n < 2 ^ n - 8 := hpow_ge n hn
    have h1 : 2 ^ (n - 3) * (4 * n) < 2 ^ (n - 3) * (2 ^ n - 8) :=
      Nat.mul_lt_mul_of_pos_left h4n (Nat.two_pow_pos _)
    have h2 : 4 * 2 ^ (n - 3) = 2 ^ (n - 1) := by
      have : 2 ^ (n - 1) = 2 ^ ((n - 3) + 2) := by congr 1; omega
      rw [this, pow_add]; ring
    have h3 : n * 2 ^ (n - 1) = 2 ^ (n - 3) * (4 * n) := by
      rw [← h2]; ring
    have h23 : 2 ^ 3 = 8 := by norm_num
    rw [h23, h3]
    exact h1
  have h := fonollosa_valid_sub_two_pow (n := n) (c := 3) (by decide) (by omega) hbig
  simpa using h

end FonollosaUpperBounds

section ExactEqualities

/-- The set of valid positive moduli for a given `n`. -/
def ValidModuli (n : ℕ) : Set ℕ :=
  {N : ℕ | 0 < N ∧ ∃ A : Finset (ZMod N), #A = n ∧ IsValidMod A}

/-- **Exact Minimum Modulus at `n = 3`**: `N_min(3) = 6`. -/
theorem exact_min_modulus_three : IsLeast (ValidModuli 3) 6 := by
  refine ⟨⟨by decide, fonollosa_upper_bound_three⟩, ?_⟩
  rintro N ⟨hN, A, hcard, hval⟩
  exact cyclic_min_modulus_three N hN A hcard hval

/-- **Exact Minimum Modulus at `n = 4`**: `N_min(4) = 12`. -/
theorem exact_min_modulus_four : IsLeast (ValidModuli 4) 12 := by
  refine ⟨⟨by decide, by simpa using fonollosa_upper_bound_sub_four 4 (by decide)⟩, ?_⟩
  rintro N ⟨hN, A, hcard, hval⟩
  exact cyclic_min_modulus_four N hN A hcard hval

/-- **Exact Minimum Modulus at `n = 5`**: `N_min(5) = 28`. -/
theorem exact_min_modulus_five : IsLeast (ValidModuli 5) 28 := by
  refine ⟨⟨by decide, by simpa using fonollosa_upper_bound_sub_four 5 (by decide)⟩, ?_⟩
  rintro N ⟨hN, A, hcard, hval⟩
  exact cyclic_min_modulus_five N hN A hcard hval

/-- **Exact Minimum Modulus at `n = 6`** (zero `native_decide`): `N_min(6) = 60`. -/
theorem exact_min_modulus_six : IsLeast (ValidModuli 6) 60 := by
  refine ⟨⟨by decide, by simpa using fonollosa_upper_bound_sub_four 6 (by decide)⟩, ?_⟩
  rintro N ⟨hN, A, hcard, hval⟩
  exact cyclic_min_modulus_six N hN A hcard hval

/-- **Exact Minimum Non-Elementary-2 Finite Abelian Group Order for `n = 2, 3, 4, 5`**:
For every `2 ≤ n ≤ 5`, every non-elementary-2 finite abelian group `G` carrying a valid `n`-tuple
satisfies `3 * 2^(n - 2) ≤ |G|` (`3, 6, 12, 24`), and this minimum is attained by
`ZMod 3 × (Fin (n - 2) → ZMod 2)`. -/
theorem exact_non_elem2_min_order_le_five (n : ℕ) (hn2 : 2 ≤ n) (hn5 : n ≤ 5) :
    (∀ {G : Type*} [AddCommGroup G] [Fintype G] (g : Fin n → G),
      ValidTuple g → (∃ x : G, 2 • x ≠ 0) → 3 * 2 ^ (n - 2) ≤ Fintype.card G) ∧
    (Fintype.card (ZMod 3 × (Fin (n - 2) → ZMod 2)) = 3 * 2 ^ (n - 2) ∧
      (∃ x : ZMod 3 × (Fin (n - 2) → ZMod 2), 2 • x ≠ 0) ∧
      ValidTuple (threeHalvesTuple n hn2)) := by
  refine ⟨?_, sharp_three_halves_non_elem2 n hn2⟩
  intro G _ _ g hg hnot2
  by_cases hn2_eq : n = 2
  · subst hn2_eq
    rcases hnot2 with ⟨x, hx⟩
    by_cases hdiff2 : 2 • (g 0 - g 1) = 0
    · have hge2 : 2 ≤ Fintype.card G := by
        simpa using card_ge_two_pow (m := 1) g hg
      have hne2 : Fintype.card G ≠ 2 := by
        intro h2
        have h0 : 2 • x = 0 := by
          obtain ⟨q, hq⟩ := addOrderOf_dvd_card (x := x)
          rw [h2] at hq
          calc 2 • x = (addOrderOf x * q) • x := by rw [hq]
            _ = q • (addOrderOf x • x) := by rw [mul_nsmul]
            _ = 0 := by rw [addOrderOf_nsmul_eq_zero, smul_zero]
        exact hx h0
      omega
    · have hno2 : ∀ i j : Fin 2, i ≠ j → 2 • (g i - g j) ≠ 0 := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hdiff2
        · intro h
          change 2 • (g 1 - g 0) = 0 at h
          apply hdiff2
          have : g 0 - g 1 = -(g 1 - g 0) := by abel
          rw [this, smul_neg, h, neg_zero]
        · exact absurd rfl hij
      simpa using no_two_torsion_diff_two_ge_three g hg hno2
  · have hn3 : 3 ≤ n := by omega
    rcases non_elem2_abelian_gap n hn3 g hg with ⟨_, hall2⟩ | hmin
    · rcases hnot2 with ⟨x, hx⟩
      exact absurd (hall2 x) hx
    · have hmin_eq : min (3 * 2 ^ (n - 2)) (2 ^ (n - 1) + 2 * (n - 1)) = 3 * 2 ^ (n - 2) := by
        interval_cases n <;> norm_num
      rwa [hmin_eq] at hmin

end ExactEqualities

end MinModulusGap
