import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridsCore

namespace LocalUniformity.GridsCore

universe u v

/-- The subgroup contains the scaled integer exponential grid, and its logarithmic
coordinates have a common positive denominator in the same basis. -/
def HasLogarithmicGrids {N : NilpotentLieGroup.{u, v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (Γ : Subgroup N.G)
    (outerDenominator innerSpacing : ℕ) : Prop :=
  GridsSpec.HasLogarithmicGrids b Γ outerDenominator innerSpacing

end LocalUniformity.GridsCore
