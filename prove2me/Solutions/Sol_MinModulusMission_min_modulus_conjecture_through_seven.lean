import Theorems.Thm_MinModulusMission_min_modulus_conjecture_through_six
import Theorems.Thm_MinModulus_not_validTuple_seven_of_odd_lt_one_hundred_twenty_seven
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_of_even_lt_one_hundred_twenty_four

theorem solution (n N : ℕ) (hn : 2 ≤ n) (hsmall : n ≤ 7) (hN : 0 < N)
    (g : Fin n → ZMod N) (hdistinct : Function.Injective g)
    (hvalid : MinModulusMission.ValidTuple g) :
    2 ^ n - 2 ^ Nat.log 2 n ≤ N := by
  rcases Nat.lt_or_ge n 7 with h6 | h7
  · exact MinModulusMission.min_modulus_conjecture_through_six n N hn (by omega) hN g hdistinct hvalid
  obtain rfl : n = 7 := by omega
  have hlog : Nat.log 2 7 = 2 := by
    rw [Nat.log_eq_iff (by norm_num)]; norm_num
  rw [hlog]
  norm_num
  by_contra hlt
  rw [not_le] at hlt
  rcases Nat.even_or_odd N with he | ho
  · exact MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four he hN (by omega) g hvalid
  · exact MinModulus.not_validTuple_seven_of_odd_lt_one_hundred_twenty_seven ho (by omega) g
      (fun k hk hs => hvalid k hk hs)
