import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Integral
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace PC2D1.FND05.D02_08
open MetricNames RationalCodes

def statement : Prop :=
  Integral.integralSpec ∧
  ∃ f : ℝ → ℝ, ComputableMap center center ∅ f ∧ ContDiff ℝ 1 f ∧
    ¬ ∃ p : Name, Computable p ∧ FunctionName center center p (deriv f)

end PC2D1.FND05.D02_08
