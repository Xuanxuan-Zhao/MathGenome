import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.MetricNames
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace PC2D1.FND05.Integral
open MetricNames RationalCodes

/-- Only the restriction to the closed unit interval is supplied to the machine. -/
def integralSpec : Prop :=
  ∃ e, ∀ (f : ℝ → ℝ) (p : Name),
    FunctionName unitCenter center p (fun x => f x.val) →
    ∃ q, Oracle.computes e (graph p) q ∧ (Computable p → Computable q) ∧
      Valid center q (∫ x in (0 : ℝ)..1, f x)

end PC2D1.FND05.Integral
