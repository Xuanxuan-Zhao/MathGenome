import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_RATIONAL_DEFINITION
import Mathlib.Topology.ContinuousMap.Compact

namespace JointExpansions.AN13.Expected

def rationalExistence : Prop :=
  ∀ {a b : ℝ}, a < b → ∀ (m n : ℕ) (f : C(Set.Icc a b, ℝ)),
    ∃ r, Specs.JointExpansions.AN13.IsBest f (rationalClass a b m n) r

end JointExpansions.AN13.Expected
