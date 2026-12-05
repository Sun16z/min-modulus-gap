import Definitions.Def_MinModulusOddThreeSums

open MinModulus

theorem MinModulus.not_validTuple_seven_of_odd_lt_one_hundred_twenty_seven {N : ℕ}
    (hN : Odd N) (hsmall : N < 127) (g : Fin 7 → ZMod N) : ¬ ValidTuple g := by sorry
