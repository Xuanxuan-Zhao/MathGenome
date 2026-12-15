import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PredictionDefs

namespace OrdinaryV89.PiecePredictionSpec

universe u

/-- The mixed affine correlation test implies the piecewise assertion of
the continuous prediction theorem. -/
def eToPiecewisePredictionStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → E b →
    PiecewisePrediction.{u} b

end OrdinaryV89.PiecePredictionSpec
