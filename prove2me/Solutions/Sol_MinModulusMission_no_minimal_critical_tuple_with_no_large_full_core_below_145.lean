import Theorems.Thm_MinModulusMission_no_minimal_critical_tuple_with_no_large_full_core_from_eight_below_145
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_of_even_lt_one_hundred_twenty_four

theorem solution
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
    False := by
  rcases Nat.lt_or_ge n 8 with h7 | h8
  · obtain rfl : n = 7 := by omega
    have hlog : Nat.log 2 7 = 2 := by
      rw [Nat.log_eq_iff (by norm_num)]; norm_num
    rw [hlog] at hsmall
    norm_num at hsmall
    exact MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four (hseven rfl) hN hsmall g hvalid
  · exact MinModulusMission.no_minimal_critical_tuple_with_no_large_full_core_from_eight_below_145 n N h8 hn145 hN g hdistinct hvalid hsmall hcore
      hcompress hfullcore hpath hzero hcycle hcenter hprim hdim hmod
