import Mathlib

namespace MinModulusMission

/-- The all-ones multiplicity vector is the unique nonnegative vector
of total size n with the same sum as the original tuple. -/
def ValidTuple {n : ℕ} {G : Type*} [AddCommGroup G] (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ,
    (∑ i, k i) = n →
    (∑ i, k i • g i) = (∑ i, g i) →
    ∀ i, k i = 1

end MinModulusMission
