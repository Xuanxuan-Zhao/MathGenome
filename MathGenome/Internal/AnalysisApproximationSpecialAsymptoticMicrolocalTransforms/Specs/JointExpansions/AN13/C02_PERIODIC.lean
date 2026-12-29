import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Periodic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Extrema

namespace Specs.JointExpansions.AN13.Periodic.Expected

def periodicAlternation : Prop :=
  ∀ (n : ℕ) (f : C(Circle, ℝ)),
    (∃! v, IsBest f (realTrigDegree n) v) ∧
    ∀ v ∈ realTrigDegree n, 0 < ‖f - v‖ →
      (IsBest f (realTrigDegree n) v ↔
        _root_.JointExpansions.AN13.HasCircleAlternant (f - v) (2 * n + 2))

end Specs.JointExpansions.AN13.Periodic.Expected
