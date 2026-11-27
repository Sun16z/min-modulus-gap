import MinModulusGap
import MinModulusGapN5

/-!
# Conjecture 1 at `n = 6`: no valid 6-subset of `ZMod N` for `0 < N < 60`

`non_elem2_abelian_gap` gives `42 ≤ N`. The 18 moduli `N = 42, …, 59` are closed by the
pruned checker `check N` below, together with the soundness theorem `not_isValidMod_six`.

**Trust note.** Unlike `MinModulusGapN5.lean`, the 18 facts `check N = true` are proved with
`native_decide`: the checker is compiled and run, rather than evaluated by the kernel (about
7.2 million search nodes make kernel evaluation impractical). `#print axioms` therefore also lists
one auxiliary axiom per `native_decide` call (`check_N._native.native_decide.ax_…`), so these
facts trust the Lean compiler as well as the kernel. The soundness
theorem `not_isValidMod_six` itself uses only the standard axioms.

A valid 6-subset of `ZMod N`, sorted and translated so its least element is `0`, gives
`0 < b₁ < ⋯ < b₅ < N`. The checker `search` builds these tuples one entry at a time and prunes
a prefix as soon as it is already *invalid in its own size* (`Inv`): invalidity is hereditary,
since a witness can be padded with one copy of each later entry (`Inv.cons`).

Prefixes are stored newest-first, so `x :: l` is `l` extended by `x`.
-/

open Finset

namespace MinModulusGap.N6

open MinModulusGap.N5 (exLT allLT exLT_eq_true allLT_eq_true validTuple_comp_perm)

/-- `dot ks bs = ∑ kᵢ bᵢ` (zip, truncated to the shorter list). -/
def dot : List ℕ → List ℕ → ℕ
  | k :: ks, b :: bs => k * b + dot ks bs
  | _, _ => 0

/-- `l` (an `m`-element difference list) is invalid in its own size: some multiplicities `ks`
with `∑ ks ≤ m + 1`, not all ones, give `∑ kᵢ bᵢ ≡ ∑ bᵢ (mod N)`. -/
def Inv (N : ℕ) (l : List ℕ) : Prop :=
  ∃ ks : List ℕ, ks.length = l.length ∧ ks.sum ≤ l.length + 1 ∧ (∃ k ∈ ks, k ≠ 1) ∧
    dot ks l % N = l.sum % N

/-- Invalidity is hereditary: pad the witness with multiplicity `1` for the new entry. -/
theorem Inv.cons {N : ℕ} {l : List ℕ} (y : ℕ) (h : Inv N l) : Inv N (y :: l) := by
  obtain ⟨ks, hlen, hsum, ⟨k, hk, hk1⟩, hmod⟩ := h
  refine ⟨1 :: ks, by simp [hlen], by simp; omega, ⟨k, List.mem_cons_of_mem _ hk, hk1⟩, ?_⟩
  show (1 * y + dot ks l) % N = (y + l.sum) % N
  rw [one_mul]
  exact Nat.ModEq.add_left y hmod

/-- Search over multiplicities of the entries of `l`, total at most `B`, accumulating
`acc + ∑ kᵢ bᵢ`, for one that hits `t` mod `N`. -/
def invAux (N : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, acc, t => acc % N == t
  | b :: rest, B, acc, t => exLT (B + 1) fun k => invAux N rest (B - k) (acc + k * b) t

theorem invAux_spec {N t : ℕ} {l : List ℕ} {B acc : ℕ} (h : invAux N l B acc t = true) :
    ∃ ks : List ℕ, ks.length = l.length ∧ ks.sum ≤ B ∧ (acc + dot ks l) % N = t := by
  induction l generalizing B acc with
  | nil =>
    refine ⟨[], rfl, by simp, ?_⟩
    simpa [invAux, dot] using h
  | cons b rest ih =>
    simp only [invAux, exLT_eq_true] at h
    obtain ⟨k, hk, h⟩ := h
    obtain ⟨ks, hl, hs, hm⟩ := ih h
    refine ⟨k :: ks, by simp [hl], by simp; omega, ?_⟩
    show (acc + (k * b + dot ks rest)) % N = t
    rw [← add_assoc]
    exact hm

/-- Is `x :: l` invalid in its own size? Only multiplicities `k ≠ 1` are tried for the new
entry `x`: with `k = 1` the rest would already witness that `l` is invalid. -/
def inv (N x : ℕ) (l : List ℕ) : Bool :=
  exLT (l.length + 3) fun k =>
    (k != 1) && invAux N l (l.length + 2 - k) (k * x) ((x + l.sum) % N)

theorem inv_spec {N x : ℕ} {l : List ℕ} (h : inv N x l = true) : Inv N (x :: l) := by
  simp only [inv, exLT_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨k, hk, hk1, h⟩ := h
  obtain ⟨ks, hl, hs, hm⟩ := invAux_spec h
  refine ⟨k :: ks, by simp [hl], by simp; omega, ⟨k, List.mem_cons_self, hk1⟩, ?_⟩
  show (k * x + dot ks l) % N = (x + l.sum) % N
  exact hm

/-- Every extension of the prefix `l` by `d + 1` increasing entries in `[lo, N)` is invalid,
pruning as soon as a prefix is. -/
def search (N : ℕ) : ℕ → List ℕ → ℕ → Bool
  | 0, l, lo => allLT N fun x => decide (x < lo) || inv N x l
  | d + 1, l, lo => allLT N fun x => decide (x < lo) || inv N x l || search N d (x :: l) (x + 1)

theorem search_zero {N lo : ℕ} {l : List ℕ} (h : search N 0 l lo = true)
    (x : ℕ) (hx : lo ≤ x) (hxN : x < N) : Inv N (x :: l) := by
  simp only [search, allLT_eq_true] at h
  have := h x hxN
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with h' | h'
  · omega
  · exact inv_spec h'

theorem search_succ {N lo d : ℕ} {l : List ℕ} (h : search N (d + 1) l lo = true)
    (x : ℕ) (hx : lo ≤ x) (hxN : x < N) :
    Inv N (x :: l) ∨ search N d (x :: l) (x + 1) = true := by
  simp only [search, allLT_eq_true] at h
  have := h x hxN
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this with (h' | h') | h'
  · omega
  · exact Or.inl (inv_spec h')
  · exact Or.inr h'

/-- The checker for one modulus: all sorted `0 < b₁ < ⋯ < b₅ < N` are invalid. -/
def check (N : ℕ) : Bool := search N 4 [] 1

/-- Every sorted 5-tuple of positive differences below `N` is invalid in size 6. -/
theorem check_spec {N : ℕ} (hc : check N = true) {b1 b2 b3 b4 b5 : ℕ}
    (h0 : 0 < b1) (h12 : b1 < b2) (h23 : b2 < b3) (h34 : b3 < b4) (h45 : b4 < b5)
    (h5 : b5 < N) : Inv N [b5, b4, b3, b2, b1] := by
  rcases search_succ hc b1 (by omega) (by omega) with h | h
  · exact (((h.cons b2).cons b3).cons b4).cons b5
  rcases search_succ h b2 (by omega) (by omega) with h | h
  · exact ((h.cons b3).cons b4).cons b5
  rcases search_succ h b3 (by omega) (by omega) with h | h
  · exact (h.cons b4).cons b5
  rcases search_succ h b4 (by omega) (by omega) with h | h
  · exact h.cons b5
  exact search_zero h b5 (by omega) (by omega)

/-- **Soundness.** If `check N` holds, no 6-subset of `ZMod N` is valid. -/
theorem not_isValidMod_six {N : ℕ} (hN : 0 < N) (hc : check N = true)
    (A : Finset (ZMod N)) (hA : #A = 6) : ¬ IsValidMod A := by
  intro hval
  have : NeZero N := ⟨Nat.pos_iff_ne_zero.mp hN⟩
  obtain ⟨g0, hinj0, hg0⟩ := isValidMod_to_validTuple hA hval
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Tuple.sort (fun i => (g0 i).val) := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : Fin 6 → ZMod N, g = g0 ∘ σ := ⟨_, rfl⟩
  have hg : ValidTuple g := hgdef ▸ validTuple_comp_perm hg0 σ
  obtain ⟨v, hv⟩ : ∃ v : Fin 6 → ℕ, v = fun i => (g i).val := ⟨_, rfl⟩
  have hmono : Monotone v := by
    subst hv hgdef hσ
    exact Tuple.monotone_sort (fun i => (g0 i).val)
  have hinj : Function.Injective v := by
    intro i j hij
    subst hv hgdef
    exact σ.injective (hinj0 (ZMod.val_injective N hij))
  have hsm : StrictMono v := hmono.strictMono_of_injective hinj
  have hcast : ∀ i, g i = ((v i : ℕ) : ZMod N) := by
    intro i; subst hv; exact (ZMod.natCast_zmod_val (g i)).symm
  have v01 := hsm (show (0 : Fin 6) < 1 by decide)
  have v12 := hsm (show (1 : Fin 6) < 2 by decide)
  have v23 := hsm (show (2 : Fin 6) < 3 by decide)
  have v34 := hsm (show (3 : Fin 6) < 4 by decide)
  have v45 := hsm (show (4 : Fin 6) < 5 by decide)
  have v5 : v 5 < N := by subst hv; exact ZMod.val_lt (g 5)
  obtain ⟨b1, hb1⟩ : ∃ b, v 1 = v 0 + b := ⟨v 1 - v 0, by omega⟩
  obtain ⟨b2, hb2⟩ : ∃ b, v 2 = v 0 + b := ⟨v 2 - v 0, by omega⟩
  obtain ⟨b3, hb3⟩ : ∃ b, v 3 = v 0 + b := ⟨v 3 - v 0, by omega⟩
  obtain ⟨b4, hb4⟩ : ∃ b, v 4 = v 0 + b := ⟨v 4 - v 0, by omega⟩
  obtain ⟨b5, hb5⟩ : ∃ b, v 5 = v 0 + b := ⟨v 5 - v 0, by omega⟩
  obtain ⟨ks, hlen, hsum, ⟨k, hkmem, hk1⟩, hmod⟩ :=
    check_spec hc (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4) (b5 := b5)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨c5, c4, c3, c2, c1, rfl⟩ : ∃ c5 c4 c3 c2 c1, ks = [c5, c4, c3, c2, c1] := by
    match ks, hlen with
    | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩
  simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hsum
  simp only [dot, List.sum_cons, List.sum_nil] at hmod
  -- the competing multiset
  obtain ⟨K, hK⟩ : ∃ K : Fin 6 → ℕ,
      K = ![6 - (c1 + c2 + c3 + c4 + c5), c1, c2, c3, c4, c5] := ⟨_, rfl⟩
  have K0 : K 0 = 6 - (c1 + c2 + c3 + c4 + c5) := by rw [hK]; rfl
  have K1 : K 1 = c1 := by rw [hK]; rfl
  have K2 : K 2 = c2 := by rw [hK]; rfl
  have K3 : K 3 = c3 := by rw [hK]; rfl
  have K4 : K 4 = c4 := by rw [hK]; rfl
  have K5 : K 5 = c5 := by rw [hK]; rfl
  have hle : c1 + c2 + c3 + c4 + c5 ≤ 6 := by omega
  have hKsum : ∑ i, K i = 6 := by
    rw [Fin.sum_univ_six, K0, K1, K2, K3, K4, K5]
    omega
  have hc' : ((c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 : ℕ) : ZMod N) =
      ((b1 + b2 + b3 + b4 + b5 : ℕ) : ZMod N) := by
    rw [ZMod.natCast_eq_natCast_iff']
    have e1 : c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4 + c5 * b5 =
        c5 * b5 + (c4 * b4 + (c3 * b3 + (c2 * b2 + (c1 * b1 + 0)))) := by ring
    have e2 : b1 + b2 + b3 + b4 + b5 = b5 + (b4 + (b3 + (b2 + (b1 + 0)))) := by ring
    rw [e1, e2]
    exact hmod
  have hK0 : ((6 - (c1 + c2 + c3 + c4 + c5) : ℕ) : ZMod N) = 6 - (c1 + c2 + c3 + c4 + c5) := by
    push_cast [Nat.cast_sub hle]
    ring
  have hKval : ∑ i, K i • g i = ∑ i, g i := by
    rw [Fin.sum_univ_six, Fin.sum_univ_six, K0, K1, K2, K3, K4, K5]
    simp only [hcast, nsmul_eq_mul]
    rw [hb1, hb2, hb3, hb4, hb5, hK0]
    push_cast at hc' ⊢
    linear_combination hc'
  have hall := hg K hKsum hKval
  have e1 : c1 = 1 := K1 ▸ hall 1
  have e2 : c2 = 1 := K2 ▸ hall 2
  have e3 : c3 = 1 := K3 ▸ hall 3
  have e4 : c4 = 1 := K4 ▸ hall 4
  have e5 : c5 = 1 := K5 ▸ hall 5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
  rcases hkmem with rfl | rfl | rfl | rfl | rfl <;> omega

end MinModulusGap.N6

namespace MinModulusGap.N6

theorem check_42 : check 42 = true := by native_decide
theorem check_43 : check 43 = true := by native_decide
theorem check_44 : check 44 = true := by native_decide
theorem check_45 : check 45 = true := by native_decide
theorem check_46 : check 46 = true := by native_decide
theorem check_47 : check 47 = true := by native_decide
theorem check_48 : check 48 = true := by native_decide
theorem check_49 : check 49 = true := by native_decide
theorem check_50 : check 50 = true := by native_decide
theorem check_51 : check 51 = true := by native_decide
theorem check_52 : check 52 = true := by native_decide
theorem check_53 : check 53 = true := by native_decide
theorem check_54 : check 54 = true := by native_decide
theorem check_55 : check 55 = true := by native_decide
theorem check_56 : check 56 = true := by native_decide
theorem check_57 : check 57 = true := by native_decide
theorem check_58 : check 58 = true := by native_decide
theorem check_59 : check 59 = true := by native_decide

end MinModulusGap.N6

namespace MinModulusGap

open N6 in
/-- **Conjecture 1 at `n = 6`**: a valid 6-subset of `ZMod N` (`N > 0`) forces `N ≥ 60`.
The bound is attained by `{0, 1, 3, 7, 15, 31} ⊆ ZMod 60` (Fonollosa's Main Theorem).
Uses `native_decide`; see the trust note at the top of this file. -/
theorem cyclic_min_modulus_six (N : ℕ) (hN : 0 < N)
    (A : Finset (ZMod N)) (hcard : #A = 6) (hval : IsValidMod A) : 60 ≤ N := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have h42 : 42 ≤ N := by
    obtain ⟨g, _, hg⟩ := isValidMod_to_validTuple hcard hval
    rcases non_elem2_abelian_gap 6 (by decide) g hg with ⟨hcard32, hexp2⟩ | hmin
    · exfalso
      rw [ZMod.card] at hcard32
      subst hcard32
      have h1 := hexp2 (1 : ZMod 32)
      revert h1; decide
    · simpa [ZMod.card] using hmin
  refine le_of_not_gt fun hlt => ?_
  interval_cases N
  · exact not_isValidMod_six (by norm_num) check_42 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_43 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_44 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_45 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_46 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_47 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_48 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_49 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_50 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_51 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_52 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_53 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_54 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_55 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_56 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_57 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_58 A hcard hval
  · exact not_isValidMod_six (by norm_num) check_59 A hcard hval

end MinModulusGap
