import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineSupport
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineDerivative
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace JointExpansions.AN13

/-- j precedes the entire run of h equal knots u, with strict gaps on both sides. -/
def splineSmoothSpec : Prop :=
  ∀ {t : List ℝ} {r i : ℕ} {a b : ℝ}, Clamped t r a b → validIndex t r i →
  ∀ (j h : ℕ) (u : ℝ), 1 ≤ h → h ≤ r → j+h+1 < t.length →
    knot t j < u → knot t (j+1) = u → knot t (j+h) = u → u < knot t (j+h+1) →
    ContDiffAt ℝ (↑(r-h)) (bspline t r i) u

def splineRecursionSpec : Prop :=
  (∀ (d : KnotData) (r : ℕ), r ≤ d.p → Clamped d.knots r d.a d.b) ∧
  SupportSpec.basic ∧ SupportSpec.partition ∧ SupportSpec.leftOrder ∧
  SupportSpec.rightOrder ∧ splineDerivativeSpec ∧ splineSmoothSpec

end JointExpansions.AN13
