import Mathlib

/-! LOCAL STAND-IN, not the platform file. The platform definition `MinModulusOddThreeSums`
(jarfo) imports a longer chain; the only declaration our solutions touch is `MinModulus.ValidTuple`,
copied verbatim from jarfo/min-modulus `MinModulus/AbelianMin.lean` (line 41). -/

namespace MinModulus

def ValidTuple {n : ℕ} {G : Type*} [AddCommGroup G] (g : Fin n → G) : Prop :=
  ∀ k : Fin n → ℕ, (∑ i, k i = n) → (∑ i, k i • g i = ∑ i, g i) → ∀ i, k i = 1

end MinModulus
