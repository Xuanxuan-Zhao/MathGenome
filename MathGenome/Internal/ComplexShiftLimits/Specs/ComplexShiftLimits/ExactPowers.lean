import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ApproximationAlgebra

namespace ComplexShiftLimits.ExactPowersSpec

open ShiftSpec ResidueSpec ApproximationSpec

/-- The signed powers admitting an exact representation form an additive subgroup. -/
def subgroupStatement : Prop := ApproximationAlgebraSpec.ExactPowersSubgroup

/-- For each signed power, the primitive character, admissible residual phase
and real twist are uniquely determined by its exact representation. -/
def uniqueParametersStatement : Prop :=
  ∀ (f : Phase) (a : ℤ) (χ₁ χ₂ : ModelCharacter) (w₁ w₂ : Phase) (t₁ t₂ : ℝ),
    IsExactPretence (f ^ a) χ₁ w₁ t₁ →
    IsExactPretence (f ^ a) χ₂ w₂ t₂ →
    χ₁ = χ₂ ∧ w₁ = w₂ ∧ t₁ = t₂

end ComplexShiftLimits.ExactPowersSpec
