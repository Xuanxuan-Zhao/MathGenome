import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_02
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Trace

open D13Unified FourVolumes.EQ02 MeasureTheory MeasureTheory.Measure
namespace Specs.FourVolumes.EQ02
universe u v

def volumeFlowType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E),
    ContinuousOn D F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (fun y => F.eval z.1.1 y z.2) (D z) z.1.2) →
    ∀ (p : P) (s t : ℝ),
    let div := fun (r : ℝ) (x : E) => LinearMap.trace ℝ E (D ((r,x),p)).toLinearMap
    let φ := timeMap F t s p
    let U := survivingStates F t s p
    (∀ ξ ∈ U, (fderiv ℝ φ ξ).det =
      Real.exp (∫ r in s..t, div r (timeMap F r s p ξ)) ∧
      0 < (fderiv ℝ φ ξ).det) ∧
    ((∀ r x, ((r,x),p) ∈ F.domain → div r x = 0) →
      ∀ [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ],
      ∀ S ⊆ U, NullMeasurableSet S μ →
        NullMeasurableSet (φ '' S) μ ∧ μ (φ '' S) = μ S)

end Specs.FourVolumes.EQ02
