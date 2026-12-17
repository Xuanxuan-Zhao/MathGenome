import Mathlib.Algebra.Algebra.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

namespace ArithmeticShiftLaws

universe u

/-- A local complex algebra with a scalar projection and a distinguished ideal. -/
structure LocalFactor where
  Carrier : Type u
  [commRing : CommRing Carrier]
  [algebra : Algebra ℂ Carrier]
  scalar : Carrier →ₐ[ℂ] ℂ
  ideal : Ideal Carrier
  ideal_eq_ker : ideal = RingHom.ker scalar.toRingHom
  scalar_split : ∀ x : Carrier, ∃! z : ℂ, x - algebraMap ℂ Carrier z ∈ ideal

attribute [instance] LocalFactor.commRing LocalFactor.algebra

/-- The product coordinates, their idempotents in the original algebra, and a common
nilpotence exponent. The inverse image of a single coordinate is the corresponding
summand with identity `idempotent j`. -/
structure LocalFactorDecomposition (W : Type u) [CommRing W] [Algebra ℂ W] where
  count : ℕ
  factor : Fin count → LocalFactor.{u}
  equiv : W ≃ₐ[ℂ] (∀ j, (factor j).Carrier)
  idempotent : Fin count → W
  idempotent_coord : ∀ j k, equiv (idempotent j) k = if k = j then 1 else 0
  idempotent_mul_self : ∀ j, idempotent j * idempotent j = idempotent j
  idempotent_mul_of_ne : ∀ j k, j ≠ k → idempotent j * idempotent k = 0
  sum_idempotent : ∑ j, idempotent j = 1
  include_project : ∀ j w,
    equiv.symm (Pi.single j (equiv w j)) = idempotent j * w
  exponent : ℕ
  exponent_pos : 0 < exponent
  exponent_le : exponent ≤ Module.finrank ℂ W
  ideal_pow_eq_bot : ∀ j, (factor j).ideal ^ exponent = ⊥

namespace LocalFactorDecomposition

variable {W : Type u} [CommRing W] [Algebra ℂ W]

/-- Projection to the factor with unit corresponding to the indicated idempotent. -/
def project (D : LocalFactorDecomposition W) (j : Fin D.count) :
    W →ₐ[ℂ] (D.factor j).Carrier :=
  (Pi.evalAlgHom ℂ _ j).comp D.equiv.toAlgHom

/-- Scalar character of the indicated factor, pulled back to the original algebra. -/
def character (D : LocalFactorDecomposition W) (j : Fin D.count) : W →ₐ[ℂ] ℂ :=
  (D.factor j).scalar.comp (D.project j)

/-- Inclusion of the underlying factor into its idempotent summand in the original algebra. -/
noncomputable def embed (D : LocalFactorDecomposition W) (j : Fin D.count)
    (x : (D.factor j).Carrier) : W :=
  D.equiv.symm (Pi.single j x)

end LocalFactorDecomposition

namespace LocalFactorsSpec

def LocalFactors : Prop :=
  ∀ (W : Type u) [CommRing W] [Algebra ℂ W] [FiniteDimensional ℂ W],
    0 < Module.finrank ℂ W → Nonempty (LocalFactorDecomposition W)

end LocalFactorsSpec
end ArithmeticShiftLaws
