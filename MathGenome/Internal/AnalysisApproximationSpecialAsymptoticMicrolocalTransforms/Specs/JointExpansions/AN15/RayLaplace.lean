import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GevreyData
import Mathlib.Analysis.Calculus.Deriv.Basic

open MeasureTheory Set
namespace JointExpansions.AN15.RayLaplaceSpec
open SectorSpec GevreySpec

def statement : Prop :=
  ∀ (B : ℂ → ℂ) (θ C K : ℝ), 0 ≤ K →
    (∀ t : ℝ, 0 ≤ t → DifferentiableAt ℂ B (polarPoint t θ)) →
    (∀ t : ℝ, 0 ≤ t → ‖B (polarPoint t θ)‖ ≤ C * Real.exp (K * t)) →
    ∀ z : ℂ, z ≠ 0 → K < (Complex.exp (Complex.I * θ) / z).re →
    DirectionalSumConverges B θ z ∧
    IntegrableOn (fun t : ℝ => -(t : ℂ) * directionalKernel B θ z t) (Ici 0) volume ∧
    HasDerivAt (directionalSum B θ)
      (((∫ t in Ici (0 : ℝ), directionalKernel B θ z t) +
        (z⁻¹ * Complex.exp (Complex.I * θ)) *
          (∫ t in Ici (0 : ℝ), -(t : ℂ) * directionalKernel B θ z t)) *
        (-(z ^ 2)⁻¹ * Complex.exp (Complex.I * θ))) z

end JointExpansions.AN15.RayLaplaceSpec
