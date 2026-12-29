import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.CosineSpace

namespace JointExpansions.AN13.Expected
open Specs.JointExpansions.AN13.Periodic

/-- Uniform operator bound, evaluated on arbitrary real inputs and circle points. -/
def averageProjection : Prop :=
  ∀ (n : ℕ) (P : C(CosInterval, ℝ) →L[ℝ] C(CosInterval, ℝ)),
    (∀ g, P g ∈ intervalPoly ℝ (-1) 1 n) →
    (∀ g ∈ intervalPoly ℝ (-1) 1 n, P g = g) →
    ∀ (f : C(AngleCircle, ℝ)) (x : AngleCircle),
      ‖partialSum n (fun t => (f t : ℂ)) x‖ ≤ (2 * ‖P‖ + 1) * ‖f‖

end JointExpansions.AN13.Expected
