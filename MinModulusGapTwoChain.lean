import MinModulusGap

/-!
# The two-chain construction

For `m ≥ 2` the set `{2, 4} ∪ 5·{1, 2, …, 2^(m−1)}` is a valid `(m + 2)`-subset of
`Z/5(2^m − 1)` (`chainSet_valid`). Up to the affine map `x ↦ 5 − x` this is
`{0, 1, 3} ∪ {−5(2^k − 1) : 1 ≤ k ≤ m − 1}`. Exhaustive searches find this set as the
unique valid `s`-set (`s = m + 2`) at the first odd modulus `5(2^(s−2) − 1)` after the
Mersenne modulus `2^s − 1` for `s = 7, 8`, with no valid `s`-set at any odd modulus
strictly between (see `RESEARCH_NOTES.md` §6.3, §6.7).

The proof reduces the multiplicities of `2` and `4` modulo 5 and then controls the chain
part with a cyclic binary-carry lemma in `Z/(2^m − 1)` (`merge`): a multiset of `T` powers
of two can be merged, pair by pair, into a set of at most `T` distinct powers with the
same residue, and the size stays `T` only if there was nothing to merge.
-/

open Finset

namespace MinModulusGap.TwoChain

/-- `2 ^ m = 1` in `ZMod (2 ^ m - 1)`. -/
theorem two_pow_eq_one (m : ℕ) : (2 : ZMod (2 ^ m - 1)) ^ m = 1 := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h0 : ((2 ^ m - 1 : ℕ) : ZMod (2 ^ m - 1)) = 0 := ZMod.natCast_self _
  have h2 : ((2 ^ m : ℕ) : ZMod (2 ^ m - 1))
      = ((2 ^ m - 1 : ℕ) : ZMod (2 ^ m - 1)) + ((1 : ℕ) : ZMod (2 ^ m - 1)) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel h1]
  rw [h0, zero_add, Nat.cast_one] at h2
  exact_mod_cast h2

/-- `∑_{k<m} 2^k + 1 = 2^m`. -/
theorem geom_two (m : ℕ) : ∑ k ∈ range m, 2 ^ k + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, pow_succ]; omega

/-- A finite set of exponents `U` has `2 ^ #U ≤ ∑_{k ∈ U} 2^k + 1`. -/
theorem two_pow_card_le (U : Finset ℕ) : 2 ^ U.card ≤ ∑ k ∈ U, 2 ^ k + 1 := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a U hlt ih =>
    have ha : a ∉ U := fun h => lt_irrefl a (hlt a h)
    have hsub : U ⊆ range a := fun x hx => mem_range.2 (hlt x hx)
    have hc : U.card ≤ a := by simpa using card_le_card hsub
    have hp : 2 ^ U.card ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hc
    rw [card_insert_of_notMem ha, sum_insert ha, pow_succ]
    omega

/-- **Cyclic merging.** A multiset of `T` powers `2^k` (`k < m`, multiplicities `t k`) has, in
`ZMod (2^m − 1)`, the same sum as some set `S` of distinct powers with `#S ≤ T`; `S` is
nonempty when `T > 0`, and `#S = T` only if every multiplicity is at most one. -/
theorem merge (m : ℕ) (hm : 2 ≤ m) : ∀ T (t : ℕ → ℕ), ∑ k ∈ range m, t k = T →
    ∃ S ⊆ range m, S.card ≤ T ∧ (0 < T → S.Nonempty) ∧
      (S.card = T → ∀ k ∈ range m, t k ≤ 1) ∧
      (∑ k ∈ range m, (t k : ZMod (2 ^ m - 1)) * 2 ^ k) = ∑ k ∈ S, (2 : ZMod (2 ^ m - 1)) ^ k := by
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro t ht
  by_cases hall : ∀ k ∈ range m, t k ≤ 1
  · have hcard : ((range m).filter (fun k => t k = 1)).card = T := by
      rw [card_filter, ← ht]
      refine sum_congr rfl fun k hk => ?_
      have := hall k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
    refine ⟨(range m).filter (fun k => t k = 1), filter_subset _ _, hcard.le, ?_,
      fun _ => hall, ?_⟩
    · intro hT
      rw [← card_pos, hcard]; exact hT
    · rw [sum_filter]
      refine sum_congr rfl fun k hk => ?_
      have := hall k hk
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [h]
  · push Not at hall
    obtain ⟨k, hk, h2⟩ := hall
    have hkm : k < m := mem_range.1 hk
    obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = if k + 1 < m then k + 1 else 0 := ⟨_, rfl⟩
    have hk'm : k' < m := by rw [hk']; split_ifs <;> omega
    have hne : k' ≠ k := by rw [hk']; split_ifs <;> omega
    obtain ⟨t', ht'⟩ : ∃ t' : ℕ → ℕ,
        t' = fun i => if i = k then t k - 2 else if i = k' then t i + 1 else t i := ⟨_, rfl⟩
    have hk'mem : k' ∈ (range m).erase k := mem_erase.2 ⟨hne, mem_range.2 hk'm⟩
    have hrest : ∀ i ∈ ((range m).erase k).erase k', t' i = t i := by
      intro i hi
      have h1 := ne_of_mem_erase hi
      have h2 := ne_of_mem_erase (mem_of_mem_erase hi)
      simp [ht', h1, h2]
    have ht'k : t' k = t k - 2 := by simp [ht']
    have ht'k' : t' k' = t k' + 1 := by simp [ht', hne]
    -- the count drops by one
    have e1 : ∑ i ∈ range m, t' i = t' k + (t' k' + ∑ i ∈ ((range m).erase k).erase k', t' i) := by
      rw [add_sum_erase _ _ hk'mem, add_sum_erase _ _ hk]
    have e2 : ∑ i ∈ range m, t i = t k + (t k' + ∑ i ∈ ((range m).erase k).erase k', t i) := by
      rw [add_sum_erase _ _ hk'mem, add_sum_erase _ _ hk]
    have e3 : ∑ i ∈ ((range m).erase k).erase k', t' i = ∑ i ∈ ((range m).erase k).erase k', t i :=
      sum_congr rfl hrest
    have hsum' : ∑ i ∈ range m, t' i = T - 1 := by omega
    have hTpos : 0 < T - 1 := by
      have : t' k' ≤ ∑ i ∈ range m, t' i :=
        single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hk'm)
      rw [ht'k'] at this; omega
    -- the residue is unchanged
    have hpow : (2 : ZMod (2 ^ m - 1)) ^ k' = 2 * 2 ^ k := by
      rw [hk']
      split_ifs with h
      · ring
      · have : k = m - 1 := by omega
        rw [this, pow_zero, ← pow_succ', Nat.sub_add_cancel (by omega), two_pow_eq_one]
    have hres : (∑ i ∈ range m, (t' i : ZMod (2 ^ m - 1)) * 2 ^ i)
        = ∑ i ∈ range m, (t i : ZMod (2 ^ m - 1)) * 2 ^ i := by
      rw [← add_sum_erase _ _ hk, ← add_sum_erase _ _ hk'mem,
        ← add_sum_erase _ _ hk, ← add_sum_erase _ _ hk'mem,
        sum_congr rfl (fun i hi => by rw [hrest i hi]), ht'k, ht'k', hpow]
      push_cast [Nat.cast_sub h2]
      ring
    obtain ⟨S, hS, hcard, hne', _, hsumS⟩ := ih (T - 1) (by omega) t' hsum'
    refine ⟨S, hS, by omega, fun _ => hne' hTpos, fun h => by omega, ?_⟩
    rw [← hres, hsumS]

/-- If a multiset of `T` powers (`1 ≤ T ≤ m`) sums to `0` in `ZMod (2^m − 1)`, it is exactly
`{1, 2, …, 2^(m−1)}`. -/
theorem zero_case (m : ℕ) (hm : 2 ≤ m) (t : ℕ → ℕ) (T : ℕ) (ht : ∑ k ∈ range m, t k = T)
    (h1 : 1 ≤ T) (hTm : T ≤ m)
    (h0 : (∑ k ∈ range m, (t k : ZMod (2 ^ m - 1)) * 2 ^ k) = 0) :
    T = m ∧ ∀ k ∈ range m, t k = 1 := by
  obtain ⟨S, hS, hcard, hne, hall, hsumS⟩ := merge m hm T t ht
  have hv : ((∑ k ∈ S, 2 ^ k : ℕ) : ZMod (2 ^ m - 1)) = 0 := by
    push_cast; rw [← hsumS, h0]
  have hdvd : 2 ^ m - 1 ∣ ∑ k ∈ S, 2 ^ k := (ZMod.natCast_eq_zero_iff _ _).1 hv
  have hsplit : ∑ k ∈ S, 2 ^ k + ∑ k ∈ range m \ S, 2 ^ k = 2 ^ m - 1 := by
    rw [add_comm, sum_sdiff hS]; have := geom_two m; omega
  have hpos : 0 < ∑ k ∈ S, 2 ^ k := sum_pos (fun _ _ => by positivity) (hne (by omega))
  have hle := Nat.le_of_dvd hpos hdvd
  have hzero : ∑ k ∈ range m \ S, 2 ^ k = 0 := by omega
  have hemp : range m \ S = ∅ := by
    by_contra h
    obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.1 h
    have : 2 ^ j ≤ ∑ k ∈ range m \ S, 2 ^ k := single_le_sum (fun _ _ => Nat.zero_le _) hj
    have : 0 < 2 ^ j := by positivity
    omega
  have hSeq : S = range m := Subset.antisymm hS (sdiff_eq_empty_iff_subset.1 hemp)
  have hcm : S.card = m := by rw [hSeq, card_range]
  have hT : T = m := by omega
  refine ⟨hT, ?_⟩
  have hle1 := hall (by omega)
  have hsum1 : ∑ k ∈ range m, t k = ∑ k ∈ range m, 1 := by simp [ht, hT]
  exact (sum_eq_sum_iff_of_le hle1).1 hsum1

/-- If `K > 0` and `K + (sum of T powers) = 0` in `ZMod (2^m − 1)`, then `2^(m − T) ≤ K + 1`. -/
theorem pos_case (m : ℕ) (hm : 2 ≤ m) (t : ℕ → ℕ) (T : ℕ) (ht : ∑ k ∈ range m, t k = T)
    (K : ℕ) (hK : 0 < K)
    (h0 : (K : ZMod (2 ^ m - 1)) + ∑ k ∈ range m, (t k : ZMod (2 ^ m - 1)) * 2 ^ k = 0) :
    2 ^ (m - T) ≤ K + 1 := by
  obtain ⟨S, hS, hcard, -, -, hsumS⟩ := merge m hm T t ht
  have hv : ((K + ∑ k ∈ S, 2 ^ k : ℕ) : ZMod (2 ^ m - 1)) = 0 := by
    push_cast; rw [← hsumS, h0]
  have hdvd : 2 ^ m - 1 ∣ K + ∑ k ∈ S, 2 ^ k := (ZMod.natCast_eq_zero_iff _ _).1 hv
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hsplit : ∑ k ∈ S, 2 ^ k + ∑ k ∈ range m \ S, 2 ^ k = 2 ^ m - 1 := by
    rw [add_comm, sum_sdiff hS]; have := geom_two m; omega
  have hc : m - T ≤ (range m \ S).card := by
    rw [card_sdiff_of_subset hS, card_range]; omega
  have h2 := two_pow_card_le (range m \ S)
  have h3 : 2 ^ (m - T) ≤ 2 ^ (range m \ S).card := Nat.pow_le_pow_right (by norm_num) hc
  omega

/-- **Arithmetic core.** Multiplicities `n₂, n₄` of `2, 4` and `t k` of `5·2^k` with total
`m + 2` and the right sum modulo `5(2^m − 1)` must all be `1`. -/
theorem core (m : ℕ) (hm : 2 ≤ m) (n₂ n₄ : ℕ) (t : ℕ → ℕ)
    (hc : n₂ + n₄ + ∑ k ∈ range m, t k = m + 2)
    (hs : 2 * n₂ + 4 * n₄ + 5 * ∑ k ∈ range m, t k * 2 ^ k ≡ 6 + 5 * (2 ^ m - 1)
      [MOD 5 * (2 ^ m - 1)]) :
    n₂ = 1 ∧ n₄ = 1 ∧ ∀ k ∈ range m, t k = 1 := by
  set W := ∑ k ∈ range m, t k * 2 ^ k with hW
  set T := ∑ k ∈ range m, t k with hT
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have h5 : 2 * n₂ + 4 * n₄ + 5 * W ≡ 6 + 5 * (2 ^ m - 1) [MOD 5] := Nat.ModEq.of_mul_right _ hs
  obtain ⟨K, hK⟩ : ∃ K, 2 * n₂ + 4 * n₄ = 6 + 5 * K := by
    refine ⟨(2 * n₂ + 4 * n₄ - 6) / 5, ?_⟩
    unfold Nat.ModEq at h5; omega
  have hs' : 5 * (K + W) ≡ 5 * (2 ^ m - 1) [MOD 5 * (2 ^ m - 1)] := by
    have : 6 + 5 * (K + W) ≡ 6 + 5 * (2 ^ m - 1) [MOD 5 * (2 ^ m - 1)] := by
      have e : 6 + 5 * (K + W) = 2 * n₂ + 4 * n₄ + 5 * W := by omega
      rw [e]; exact hs
    exact Nat.ModEq.add_left_cancel' 6 this
  have hKW : K + W ≡ 2 ^ m - 1 [MOD 2 ^ m - 1] := Nat.ModEq.mul_left_cancel' (by norm_num) hs'
  have hz : ((K + W : ℕ) : ZMod (2 ^ m - 1)) = 0 := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hKW, ZMod.natCast_self]
  have hzW : (K : ZMod (2 ^ m - 1)) + ∑ k ∈ range m, (t k : ZMod (2 ^ m - 1)) * 2 ^ k = 0 := by
    rw [← hz, hW]; push_cast; ring
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · subst hK0
    have hW0 : (∑ k ∈ range m, (t k : ZMod (2 ^ m - 1)) * 2 ^ k) = 0 := by
      simpa using hzW
    rcases (by omega : (n₂ = 1 ∧ n₄ = 1) ∨ (n₂ = 3 ∧ n₄ = 0)) with ⟨h₂, h₄⟩ | ⟨h₂, h₄⟩
    · have := zero_case m hm t T rfl (by omega) (by omega) hW0
      exact ⟨h₂, h₄, this.2⟩
    · have := zero_case m hm t T rfl (by omega) (by omega) hW0
      omega
  · have hp := pos_case m hm t T rfl K hKpos hzW
    have hmT : m - T = n₂ + n₄ - 2 := by omega
    rw [hmT] at hp
    have hlt : n₂ + n₄ - 2 < 2 ^ (n₂ + n₄ - 2) := Nat.lt_two_pow_self
    have hn4 : n₂ + n₄ ≤ 4 := by omega
    have hn3 : 3 ≤ n₂ + n₄ := by omega
    rcases (by omega : n₂ + n₄ = 3 ∨ n₂ + n₄ = 4) with h | h
    · rw [h] at hp; norm_num at hp; omega
    · rw [h] at hp; norm_num at hp; omega

/-- The two-chain set `{2, 4} ∪ 5·{1, 2, …, 2^(m−1)}` in `ZMod (5 (2^m − 1))`. -/
def chainSet (m : ℕ) : Finset (ZMod (5 * (2 ^ m - 1))) :=
  insert 2 (insert 4 ((range m).image fun k => (5 * 2 ^ k : ZMod (5 * (2 ^ m - 1)))))

theorem natCast_inj_of_lt {M a b : ℕ} (ha : a < M) (hb : b < M) :
    ((a : ZMod M) = b) ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem chain_lt (m : ℕ) (hm : 2 ≤ m) {k : ℕ} (hk : k < m) : 5 * 2 ^ k < 5 * (2 ^ m - 1) := by
  have h1 : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hk
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  rw [pow_succ] at h1
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp; omega
  · have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h
    omega

theorem chainSet_sum {R : Type*} [AddCommMonoid R] (m : ℕ) (hm : 2 ≤ m)
    (g : ZMod (5 * (2 ^ m - 1)) → R) :
    ∑ a ∈ chainSet m, g a
      = g 2 + (g 4 + ∑ k ∈ range m, g (5 * 2 ^ k)) ∧ (chainSet m).card = m + 2 := by
  have hM : 15 ≤ 5 * (2 ^ m - 1) := by
    have : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  have hcast : ∀ k, (5 * 2 ^ k : ZMod (5 * (2 ^ m - 1))) = ((5 * 2 ^ k : ℕ) : ZMod _) := by
    intro k; push_cast; ring
  have hinj : Set.InjOn (fun k => (5 * 2 ^ k : ZMod (5 * (2 ^ m - 1)))) (range m) := by
    intro i hi j hj hij
    simp only [hcast] at hij
    rw [natCast_inj_of_lt (chain_lt m hm (mem_range.1 hi)) (chain_lt m hm (mem_range.1 hj))] at hij
    exact Nat.pow_right_injective le_rfl (by omega : 2 ^ i = 2 ^ j)
  have h4 : (4 : ZMod (5 * (2 ^ m - 1))) ∉ (range m).image fun k => (5 * 2 ^ k : ZMod _) := by
    simp only [mem_image, not_exists, not_and]
    intro k hk h
    rw [hcast, show (4 : ZMod (5 * (2 ^ m - 1))) = ((4 : ℕ) : ZMod _) by norm_cast,
      natCast_inj_of_lt (chain_lt m hm (mem_range.1 hk)) (by omega)] at h
    omega
  have h2 : (2 : ZMod (5 * (2 ^ m - 1))) ∉ insert 4 ((range m).image fun k => (5 * 2 ^ k : ZMod _)) := by
    simp only [mem_insert, mem_image, not_or, not_exists, not_and]
    refine ⟨?_, ?_⟩
    · rw [show (2 : ZMod (5 * (2 ^ m - 1))) = ((2 : ℕ) : ZMod _) by norm_cast,
        show (4 : ZMod (5 * (2 ^ m - 1))) = ((4 : ℕ) : ZMod _) by norm_cast,
        natCast_inj_of_lt (by omega) (by omega)]
      omega
    · intro k hk h
      rw [hcast, show (2 : ZMod (5 * (2 ^ m - 1))) = ((2 : ℕ) : ZMod _) by norm_cast,
        natCast_inj_of_lt (chain_lt m hm (mem_range.1 hk)) (by omega)] at h
      omega
  refine ⟨?_, ?_⟩
  · rw [chainSet, sum_insert h2, sum_insert h4, sum_image hinj]
  · rw [chainSet, card_insert_of_notMem h2, card_insert_of_notMem h4, card_image_of_injOn hinj,
      card_range]

/-- **The two-chain set is valid.** For `m ≥ 2`, `{2, 4} ∪ 5·{1, 2, …, 2^(m−1)}` is a valid
`(m + 2)`-subset of `ZMod (5 (2^m − 1))`. -/
theorem chainSet_valid (m : ℕ) (hm : 2 ≤ m) :
    (chainSet m).card = m + 2 ∧ IsValidMod (chainSet m) := by
  refine ⟨(chainSet_sum m hm (fun _ => (0 : ℕ))).2, ?_⟩
  intro f hf hsum a ha
  have hcardA := (chainSet_sum m hm (fun _ => (0 : ℕ))).2
  rw [(chainSet_sum m hm f).1, hcardA] at hf
  rw [(chainSet_sum m hm (fun a => (f a : ZMod (5 * (2 ^ m - 1))) * a)).1,
    (chainSet_sum m hm (fun a => a)).1] at hsum
  have hgeom : ∑ k ∈ range m, 2 ^ k = 2 ^ m - 1 := by have := geom_two m; omega
  have hmod : 2 * f 2 + 4 * f 4 + 5 * ∑ k ∈ range m, f (5 * 2 ^ k) * 2 ^ k ≡ 6 + 5 * (2 ^ m - 1)
      [MOD 5 * (2 ^ m - 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have e : ((6 + 5 * (2 ^ m - 1) : ℕ) : ZMod (5 * (2 ^ m - 1)))
        = ((6 + 5 * ∑ k ∈ range m, 2 ^ k : ℕ) : ZMod (5 * (2 ^ m - 1))) := by rw [hgeom]
    rw [e]
    push_cast
    have hA : (5 : ZMod (5 * (2 ^ m - 1))) * ∑ k ∈ range m, (f (5 * 2 ^ k) : ZMod _) * 2 ^ k
        = ∑ k ∈ range m, (f (5 * 2 ^ k) : ZMod _) * (5 * 2 ^ k) := by
      rw [mul_sum]; exact sum_congr rfl (fun k _ => by ring)
    have hB : (5 : ZMod (5 * (2 ^ m - 1))) * ∑ k ∈ range m, (2 : ZMod _) ^ k
        = ∑ k ∈ range m, 5 * 2 ^ k := mul_sum _ _ _
    linear_combination hsum + hA - hB
  obtain ⟨h₂, h₄, hch⟩ := core m hm (f 2) (f 4) (fun k => f (5 * 2 ^ k))
    (by rw [add_assoc]; exact hf) hmod
  simp only [chainSet, mem_insert, mem_image] at ha
  rcases ha with rfl | rfl | ⟨k, hk, rfl⟩
  · exact h₂
  · exact h₄
  · exact hch k hk

end MinModulusGap.TwoChain
