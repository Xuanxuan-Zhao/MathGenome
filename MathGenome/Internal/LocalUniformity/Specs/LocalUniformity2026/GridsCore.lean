import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Chart

namespace LocalUniformity.GridsSpec

universe u v

/-- The inner exponential grid and outer logarithmic grid in the same basis. -/
def HasLogarithmicGrids {N : NilpotentLieGroup.{u, v}} {d : ℕ}
    (b : Module.Basis (Fin d) ℝ N.Algebra) (Γ : Subgroup N.G)
    (outerDenominator innerSpacing : ℕ) : Prop :=
  0 < outerDenominator ∧ 0 < innerSpacing ∧
    (∀ z : Fin d → ℤ,
      N.exp (ChartSpec.fromCoords b (fun i => (innerSpacing : ℝ) * (z i : ℝ))) ∈ Γ) ∧
    ∀ g : N.G, g ∈ Γ → ∃ z : Fin d → ℤ, ∀ i : Fin d,
      ChartSpec.logCoords b g i = (z i : ℝ) / (outerDenominator : ℝ)

def hasLogarithmicGridsType.{a, b} := type_of% @HasLogarithmicGrids.{a, b}

def hasLogarithmicGridsValue.{a, b} : hasLogarithmicGridsType.{a, b} :=
  @HasLogarithmicGrids.{a, b}

end LocalUniformity.GridsSpec
