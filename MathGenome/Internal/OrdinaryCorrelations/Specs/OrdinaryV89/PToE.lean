import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PredictionDefs

namespace OrdinaryV89.PToESpec

/-- The single-target continuous prediction test implies mixed affine cancellation. -/
def pToEStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → P b → E b

end OrdinaryV89.PToESpec
