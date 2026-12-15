import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Scalar

namespace OrdinaryV89.NearTwistsSpec

open Filter Set
open LocalUniformity
open LocalUniformity.ModelSpec (IsMaximizer ZeroOnPositive)
open LocalUniformity.RoughSpec (twistedRoughSum)
open LocalUniformity.ScalarSpec (completeRemainder)

/-- A fixed polynomial frequency range, enlarged by two short frequency
windows, eventually lies in the central half of the model search range. -/
def heightMarginStatement : Prop :=
  ∀ A : ℝ, 1 ≤ A → ∀ᶠ X : ℝ in atTop,
    X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) ≤ modelHeight X / 2

/-- The rough sum at the selected frequency throughout the full stability window. -/
def nearAtCenterStatement : Prop := LocalUniformity.ScalarSpec.nearAtCenterStatement

/-- The rough sum for the selected character at a nearby frequency throughout
the shorter window, with the loss from partial summation. -/
def nearTwistsStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ A : ℝ, 1 ≤ A → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ¬ ZeroOnPositive f →
      IsMaximizer f X a →
      |a.tau| ≤ X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) →
      ∀ v : ℝ, |v - a.tau| ≤ 2 * modelLog X ^ (1 / 50 : ℝ) →
        ∀ Z ∈ Icc (X * Real.exp (-(modelLogLog X ^ 5) / 2)) (modelUpper X),
          ‖twistedRoughSum (modelCutoff X) Z (completeRemainder f X a)
              a.xi.character v‖ ≤
            K * (Z * ((1 + modelLog X ^ (1 / 50 : ℝ)) *
              modelLog X ^ (-(1 / 5 : ℝ)) + (modelLog X ^ 2)⁻¹))

end OrdinaryV89.NearTwistsSpec
