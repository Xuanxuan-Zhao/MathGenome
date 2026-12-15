import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rough

namespace OrdinaryV89.ScalarDistanceSpec

open Filter
open LocalUniformity (ModelPair modelLog modelCutoff modelHeight roughDistanceSq completeExtension)
open LocalUniformity.ModelSpec (IsChoice coefficient)
open LocalUniformity.RoughSpec (minimumDistance)

noncomputable section

/-- In the central branch the minimum for the completed input is within a uniform
additive constant of the distance for the original input at the selected pair. -/
def minimumDistanceLowerBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → Multiplicative f → IsChoice f X a →
      |a.tau| ≤ modelHeight X / 2 →
      roughDistanceSq X (modelCutoff X) f a.xi.character a.tau - K ≤
        minimumDistance X (modelCutoff X) (completeExtension f) a.xi.character a.tau
          (modelLog X ^ (1 / 50 : ℝ))

/-- The scalar estimate is uniform in the input, including the zero and outer branches. -/
def coefficientBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → (Multiplicative f ∨ ZeroOnPositive f) → IsChoice f X a →
      ‖coefficient f X a‖ ≤
        K * Real.exp (-roughDistanceSq X (modelCutoff X) f a.xi.character a.tau / 2) + ε

/-- A fixed positive lower bound on the scalar forces bounded squared distance. -/
def distanceBoundOfCoefficientStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → (Multiplicative f ∨ ZeroOnPositive f) → IsChoice f X a →
      δ ≤ ‖coefficient f X a‖ →
      roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K

end
end OrdinaryV89.ScalarDistanceSpec
