import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Tail

open Filter

namespace OrdinaryV89.RoughDensitySpec

open LocalUniformity (modelLog modelCutoff modelLower modelUpper roughDensity)
open LocalUniformity.TailSpec (smoothTailTerm roughCount)
open LocalUniformity.ModelSpec (IsChoice coefficient)

noncomputable section

/-- The smooth tail past the model divisor cutoff, weighted by two to the number of distinct prime factors divided by the integer. -/
def smoothTailStatement : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop,
      Summable (smoothTailTerm X) ∧
      (∑' d : ℕ, smoothTailTerm X d) ≤ C * modelLog X ^ (-J)

/-- The rough count with its real inclusive endpoint, uniformly on the model window. -/
def roughCountAsymptoticStatement : Prop :=
  ∀ J : ℝ, 0 < J → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ Z : ℝ, modelLower X ≤ Z → Z ≤ modelUpper X →
      |(roughCount (modelCutoff X) Z : ℝ) - roughDensity (modelCutoff X) * Z| ≤
        C * Z * modelLog X ^ (-J)

/-- Two-sided comparison for the model's rough density. -/
def densityScaleStatement : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ X : ℝ in atTop,
      c / Real.log (modelCutoff X) ≤ roughDensity (modelCutoff X) ∧
      roughDensity (modelCutoff X) ≤ C / Real.log (modelCutoff X)

/-- The scalar bound is uniform over inputs and admissible choices, including zero input. -/
def coefficientSizeStatement : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℝ in atTop, ∀ (f : ArithmeticSequence) (a : LocalUniformity.ModelPair),
      OneBounded f → (Multiplicative f ∨ ZeroOnPositive f) → IsChoice f X a →
      ‖coefficient f X a‖ ≤ 1 + ε

end
end OrdinaryV89.RoughDensitySpec
