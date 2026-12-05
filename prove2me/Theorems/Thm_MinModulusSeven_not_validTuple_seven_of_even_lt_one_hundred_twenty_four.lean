import Definitions.Def_MinModulusValidTuple

theorem MinModulusSeven.not_validTuple_seven_of_even_lt_one_hundred_twenty_four {N : ℕ} (hN : Even N) (hpos : 0 < N) (hsmall : N < 124)
    (g : Fin 7 → ZMod N) : ¬ MinModulusMission.ValidTuple g := by sorry
