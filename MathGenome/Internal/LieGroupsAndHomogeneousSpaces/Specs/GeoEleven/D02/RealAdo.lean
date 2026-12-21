import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Specs.GeoEleven.D02.RealAdo

universe u

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Every finite-dimensional real Lie algebra embeds in a positive-size real matrix
algebra equipped with the commutator bracket. -/
def realAdoType : Prop :=
  ∀ (L : Type u) [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L],
    ∃ n : ℕ, 0 < n ∧
      ∃ ρ : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ, Function.Injective ρ

end Specs.GeoEleven.D02.RealAdo
