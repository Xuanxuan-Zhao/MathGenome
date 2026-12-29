import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberPolar

noncomputable section
open MeasureTheory JointExpansions.AN19
namespace JointExpansions.AN16.C05_03.Expected

def adjoint : Prop := Backprojection.Expected.adjoint

def normal : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (f : SchwartzMap (E n) ℂ) (x : E n),
    Integrable (fun v : Direction n => R f v (dot x v.val)) (surfaceMeasure n) ∧
    Integrable (fun y => ‖x - y‖⁻¹ • f y) (euclideanVolume n) ∧
    backprojection (R f) x =
      (FiberPolar.area (n - 1)).toReal •
        ∫ y, ‖x - y‖⁻¹ • f y ∂euclideanVolume n

end JointExpansions.AN16.C05_03.Expected
