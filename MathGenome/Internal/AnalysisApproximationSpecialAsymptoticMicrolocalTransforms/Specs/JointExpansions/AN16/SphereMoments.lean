import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RadonData
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16.Expected

def sphereMoments : Prop :=
  ∀ {n : ℕ} [NeZero n] (f : SchwartzMap (E n) ℂ) {A : ℝ}, 0 ≤ A →
    (∀ (z : E n) (r : ℝ), A + ‖z‖ < r →
      (∫ w : Direction n, f (z + r • w.val) ∂surfaceMeasure n) = 0) →
    ∀ (z : E n) (r : ℝ), A + ‖z‖ < r →
      (∫ x in Metric.ball z r, f x ∂euclideanVolume n) = (∫ x, f x ∂euclideanVolume n) ∧
      ∀ x ∈ Metric.sphere z r, f x = 0

end JointExpansions.AN16.Expected
