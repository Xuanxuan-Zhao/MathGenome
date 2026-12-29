import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16.Expected

def ballFlux : Prop := ∀ {n : ℕ} (f : E n → ℂ), ContDiff ℝ 1 f →
  ∀ (z : E n) (r : ℝ), 0 < r → ∀ i : Fin n,
  (∫ x in Metric.ball z r, fderiv ℝ f x (EuclideanSpace.single i 1) ∂euclideanVolume n) =
    r ^ (n - 1) • ∫ θ : Direction n, θ.val i • f (z + r • θ.val) ∂surfaceMeasure n

end JointExpansions.AN16.Expected
