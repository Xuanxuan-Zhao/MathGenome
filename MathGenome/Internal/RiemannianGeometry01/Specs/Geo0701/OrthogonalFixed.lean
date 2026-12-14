import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Determinant

namespace Specs.Geo0701

universe u

/-- The fixed unit normal direction used in the two parity cases of Synge's theorem. -/
def OrthogonalFixed : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (P : E ≃ₗᵢ[ℝ] E),
    LinearMap.det P.toLinearMap = -((-1 : ℝ) ^ Module.finrank ℝ E) →
      ∃ v : E, ‖v‖ = 1 ∧ P v = v

end Specs.Geo0701
