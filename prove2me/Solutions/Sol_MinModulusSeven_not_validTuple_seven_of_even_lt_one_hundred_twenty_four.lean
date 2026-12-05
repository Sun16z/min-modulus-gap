import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_8
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_10
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_12
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_14
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_16
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_18
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_20
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_22
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_24
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_26
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_28
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_30
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_32
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_34
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_36
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_38
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_40
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_42
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_44
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_46
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_48
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_50
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_52
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_54
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_56
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_58
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_60
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_62
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_64
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_66
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_68
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_70
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_72
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_74
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_76
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_78
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_80
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_82
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_84
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_86
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_88
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_90
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_92
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_94
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_96
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_98
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_100
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_102
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_104
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_106
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_108
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_110
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_112
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_114
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_116
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_118
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_120
import Theorems.Thm_MinModulusSeven_not_validTuple_seven_mod_122

namespace MinModulusSeven.EvenAux

/-- A valid tuple has distinct entries: if `g i = g j` with `i ≠ j`, moving the multiplicity of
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

end MinModulusSeven.EvenAux

theorem solution {N : ℕ} (hN : Even N) (hpos : 0 < N) (hsmall : N < 124)
    (g : Fin 7 → ZMod N) : ¬ MinModulusMission.ValidTuple g := by
  intro hvalid
  have hinj := MinModulusSeven.EvenAux.injective_of_validTuple hvalid
  have : NeZero N := ⟨by omega⟩
  have h7 : 7 ≤ N := by
    have := Fintype.card_le_of_injective g hinj
    simpa [ZMod.card] using this
  obtain ⟨k, hk⟩ := hN
  rcases Nat.lt_or_ge N 10 with hc | hc
  · obtain rfl : N = 8 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_8 g hvalid
  rcases Nat.lt_or_ge N 12 with hc | hc
  · obtain rfl : N = 10 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_10 g hvalid
  rcases Nat.lt_or_ge N 14 with hc | hc
  · obtain rfl : N = 12 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_12 g hvalid
  rcases Nat.lt_or_ge N 16 with hc | hc
  · obtain rfl : N = 14 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_14 g hvalid
  rcases Nat.lt_or_ge N 18 with hc | hc
  · obtain rfl : N = 16 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_16 g hvalid
  rcases Nat.lt_or_ge N 20 with hc | hc
  · obtain rfl : N = 18 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_18 g hvalid
  rcases Nat.lt_or_ge N 22 with hc | hc
  · obtain rfl : N = 20 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_20 g hvalid
  rcases Nat.lt_or_ge N 24 with hc | hc
  · obtain rfl : N = 22 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_22 g hvalid
  rcases Nat.lt_or_ge N 26 with hc | hc
  · obtain rfl : N = 24 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_24 g hvalid
  rcases Nat.lt_or_ge N 28 with hc | hc
  · obtain rfl : N = 26 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_26 g hvalid
  rcases Nat.lt_or_ge N 30 with hc | hc
  · obtain rfl : N = 28 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_28 g hvalid
  rcases Nat.lt_or_ge N 32 with hc | hc
  · obtain rfl : N = 30 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_30 g hvalid
  rcases Nat.lt_or_ge N 34 with hc | hc
  · obtain rfl : N = 32 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_32 g hvalid
  rcases Nat.lt_or_ge N 36 with hc | hc
  · obtain rfl : N = 34 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_34 g hvalid
  rcases Nat.lt_or_ge N 38 with hc | hc
  · obtain rfl : N = 36 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_36 g hvalid
  rcases Nat.lt_or_ge N 40 with hc | hc
  · obtain rfl : N = 38 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_38 g hvalid
  rcases Nat.lt_or_ge N 42 with hc | hc
  · obtain rfl : N = 40 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_40 g hvalid
  rcases Nat.lt_or_ge N 44 with hc | hc
  · obtain rfl : N = 42 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_42 g hvalid
  rcases Nat.lt_or_ge N 46 with hc | hc
  · obtain rfl : N = 44 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_44 g hvalid
  rcases Nat.lt_or_ge N 48 with hc | hc
  · obtain rfl : N = 46 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_46 g hvalid
  rcases Nat.lt_or_ge N 50 with hc | hc
  · obtain rfl : N = 48 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_48 g hvalid
  rcases Nat.lt_or_ge N 52 with hc | hc
  · obtain rfl : N = 50 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_50 g hvalid
  rcases Nat.lt_or_ge N 54 with hc | hc
  · obtain rfl : N = 52 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_52 g hvalid
  rcases Nat.lt_or_ge N 56 with hc | hc
  · obtain rfl : N = 54 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_54 g hvalid
  rcases Nat.lt_or_ge N 58 with hc | hc
  · obtain rfl : N = 56 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_56 g hvalid
  rcases Nat.lt_or_ge N 60 with hc | hc
  · obtain rfl : N = 58 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_58 g hvalid
  rcases Nat.lt_or_ge N 62 with hc | hc
  · obtain rfl : N = 60 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_60 g hvalid
  rcases Nat.lt_or_ge N 64 with hc | hc
  · obtain rfl : N = 62 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_62 g hvalid
  rcases Nat.lt_or_ge N 66 with hc | hc
  · obtain rfl : N = 64 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_64 g hvalid
  rcases Nat.lt_or_ge N 68 with hc | hc
  · obtain rfl : N = 66 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_66 g hvalid
  rcases Nat.lt_or_ge N 70 with hc | hc
  · obtain rfl : N = 68 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_68 g hvalid
  rcases Nat.lt_or_ge N 72 with hc | hc
  · obtain rfl : N = 70 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_70 g hvalid
  rcases Nat.lt_or_ge N 74 with hc | hc
  · obtain rfl : N = 72 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_72 g hvalid
  rcases Nat.lt_or_ge N 76 with hc | hc
  · obtain rfl : N = 74 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_74 g hvalid
  rcases Nat.lt_or_ge N 78 with hc | hc
  · obtain rfl : N = 76 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_76 g hvalid
  rcases Nat.lt_or_ge N 80 with hc | hc
  · obtain rfl : N = 78 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_78 g hvalid
  rcases Nat.lt_or_ge N 82 with hc | hc
  · obtain rfl : N = 80 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_80 g hvalid
  rcases Nat.lt_or_ge N 84 with hc | hc
  · obtain rfl : N = 82 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_82 g hvalid
  rcases Nat.lt_or_ge N 86 with hc | hc
  · obtain rfl : N = 84 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_84 g hvalid
  rcases Nat.lt_or_ge N 88 with hc | hc
  · obtain rfl : N = 86 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_86 g hvalid
  rcases Nat.lt_or_ge N 90 with hc | hc
  · obtain rfl : N = 88 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_88 g hvalid
  rcases Nat.lt_or_ge N 92 with hc | hc
  · obtain rfl : N = 90 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_90 g hvalid
  rcases Nat.lt_or_ge N 94 with hc | hc
  · obtain rfl : N = 92 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_92 g hvalid
  rcases Nat.lt_or_ge N 96 with hc | hc
  · obtain rfl : N = 94 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_94 g hvalid
  rcases Nat.lt_or_ge N 98 with hc | hc
  · obtain rfl : N = 96 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_96 g hvalid
  rcases Nat.lt_or_ge N 100 with hc | hc
  · obtain rfl : N = 98 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_98 g hvalid
  rcases Nat.lt_or_ge N 102 with hc | hc
  · obtain rfl : N = 100 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_100 g hvalid
  rcases Nat.lt_or_ge N 104 with hc | hc
  · obtain rfl : N = 102 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_102 g hvalid
  rcases Nat.lt_or_ge N 106 with hc | hc
  · obtain rfl : N = 104 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_104 g hvalid
  rcases Nat.lt_or_ge N 108 with hc | hc
  · obtain rfl : N = 106 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_106 g hvalid
  rcases Nat.lt_or_ge N 110 with hc | hc
  · obtain rfl : N = 108 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_108 g hvalid
  rcases Nat.lt_or_ge N 112 with hc | hc
  · obtain rfl : N = 110 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_110 g hvalid
  rcases Nat.lt_or_ge N 114 with hc | hc
  · obtain rfl : N = 112 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_112 g hvalid
  rcases Nat.lt_or_ge N 116 with hc | hc
  · obtain rfl : N = 114 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_114 g hvalid
  rcases Nat.lt_or_ge N 118 with hc | hc
  · obtain rfl : N = 116 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_116 g hvalid
  rcases Nat.lt_or_ge N 120 with hc | hc
  · obtain rfl : N = 118 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_118 g hvalid
  rcases Nat.lt_or_ge N 122 with hc | hc
  · obtain rfl : N = 120 := by omega
    exact MinModulusSeven.not_validTuple_seven_mod_120 g hvalid
  obtain rfl : N = 122 := by omega
  exact MinModulusSeven.not_validTuple_seven_mod_122 g hvalid
