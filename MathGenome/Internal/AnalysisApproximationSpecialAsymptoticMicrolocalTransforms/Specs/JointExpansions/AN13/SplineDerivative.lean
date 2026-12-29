import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineLimit
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace JointExpansions.AN13

/-- Degree r+1 on an open span of the same nondecreasing knot list.
Real division by zero discards the corresponding child. -/
def splineDerivativeSpec : Prop :=
  ∀ (t : List ℝ) (j r i : ℕ), t.Pairwise (· ≤ ·) → j+1 < t.length →
    validIndex t (r+1) i → ∀ x ∈ Set.Ioo (knot t j) (knot t (j+1)),
    HasDerivAt (bspline t (r+1) i)
      (((r+1 : ℕ) : ℝ) * (bspline t r i x / (knot t (i+r+1) - knot t i) -
        bspline t r (i+1) x / (knot t (i+r+2) - knot t (i+1)))) x

end JointExpansions.AN13
