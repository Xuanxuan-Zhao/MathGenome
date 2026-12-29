import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CoshK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaplaceDecay

open MeasureTheory Set
namespace JointExpansions.AN14.Specs

def besselK_integrals : Prop :=
  (∀ ν z : ℂ, 0 < z.re →
    IntegrableOn (coshKernel ν z) (Ioi 0) ∧ besselK ν z = coshSolution ν z) ∧
  (∀ ν z : ℂ, 0 < z.re → -1/2 < ν.re →
    IntegrableOn (laplaceKernel ν z) (Ioi 1) ∧ besselK ν z = laplaceSolution ν z) ∧
  (∀ ν x : ℝ, 0 < x → ∃ y : ℝ, 0 < y ∧ besselK ν x = (y : ℂ))

end JointExpansions.AN14.Specs
