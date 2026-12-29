import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.OrdinaryLaplace
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LaplaceInterior

open MeasureTheory
namespace JointExpansions.AN16.Expected

def separateAbscissas : Prop :=
  let f : ℝ → ℂ := fun t => Real.sin (Real.exp t)
  (∀ s : ℂ, (OrdinaryConvergent f s ↔ -1 < s.re) ∧
    (Integrable (fun t : ℝ => Complex.exp (-s*t) * f t) halfLine ↔ 0 < s.re)) ∧
  laplaceAbscissa f = 0 ∧ ordinaryAbscissa f = -1

end JointExpansions.AN16.Expected
