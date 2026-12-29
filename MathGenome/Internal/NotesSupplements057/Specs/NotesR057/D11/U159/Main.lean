import MathGenome.Internal.RealAnalysis.D11.Ch14.ScalarIntegration
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set D11.Ch14.ScalarIntegration D11.Ch14.TotalVariation
open scoped ENNReal

namespace Specs.NotesR057.D11.U159

/-- R057-D11-159. Extend length on (0,1] by zero to the real line. -/
def zeroDifference : Prop :=
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let η := μ
  let ν : SignedMeasure ℝ := 0
  let f : ℝ → ℝ := fun x => 1 / x
  IsFiniteMeasure μ ∧
  ν = μ.toSignedMeasure - η.toSignedMeasure ∧
  Measurable f ∧
  (∫⁻ x, ‖f x‖ₑ ∂(totalVariation ν)) = 0 ∧
  (∃ h : signedIntegrable ν f, signedIntegral ν f h = 0) ∧
  (∫⁻ x, ‖f x‖ₑ ∂μ) = ∞ ∧
  ¬ Integrable f μ ∧ ¬ Integrable f η

end Specs.NotesR057.D11.U159
