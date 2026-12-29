import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.HermiteGenerating
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LaguerreGenerating
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LegendreGenerating
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderLaurent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiValues
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiPearson
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

open Polynomial Complex Specs.JointExpansions.AN13 Specs.JointExpansions.AN14
namespace JointExpansions.AN14

def classicalGeneratingType : Prop :=
  Specs.hermitePhys_generating ∧ Specs.hermitePhys_branch ∧
  Specs.laguerre_generating ∧ Specs.laguerre_branch ∧ legendreGeneratingType ∧
  Specs.cylinder_laurent ∧
  HasSumLocallyUniformlyOn (fun (m : ℤ) (p : ℂ × ℂ) => besselJ m p.1 * p.2^m)
    (fun p => exp (p.1/2 * (p.2 - p.2⁻¹))) {p | p.2 ≠ 0} ∧
  HasSumLocallyUniformlyOn (fun (m : ℤ) (p : ℂ × ℂ) => besselI m p.1 * p.2^m)
    (fun p => exp (p.1/2 * (p.2 + p.2⁻¹))) {p | p.2 ≠ 0} ∧
  Specs.hermitePhys_recurrence ∧ Specs.laguerre_recurrence ∧ legendreRecurrenceType ∧
  Specs.hermitePhys_derivative ∧ Specs.laguerre_derivative ∧
  ∀ (a b : ℝ) (n : ℕ), -1 < a → -1 < b → 1 ≤ n →
    derivative (jacobi a b n) =
      C (((n : ℝ) + a + b + 1) / 2) * jacobi (a+1) (b+1) (n-1)

end JointExpansions.AN14
