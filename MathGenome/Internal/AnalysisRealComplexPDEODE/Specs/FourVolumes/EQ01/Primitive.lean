import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeDerivative
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
namespace FourVolumes.EQ01.Time

def primitiveRepresentative : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (u g : ℝ → X), Integrable u (timeMeasure T) →
    Integrable g (timeMeasure T) → HasTimeDeriv T u g →
    ∃ c : X, let U := fun t => c + ∫ r in (0 : ℝ)..t, g r
             u =ᵐ[timeMeasure T] U ∧ AbsolutelyContinuousOnInterval U 0 T.val ∧
             ContinuousOn U (Icc 0 T.val) ∧
             ∀ V : ℝ → X, ContinuousOn V (Icc 0 T.val) → u =ᵐ[timeMeasure T] V →
               EqOn V U (Icc 0 T.val)

def integratedProductRule : Prop :=
  ∀ (T : {t : ℝ // 0 < t}) {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) (u g : ℝ → X) (v h : ℝ → Y),
    ContinuousOn u (Icc 0 T.val) → Integrable g (timeMeasure T) → HasTimeDeriv T u g →
    ContinuousOn v (Icc 0 T.val) → Integrable h (timeMeasure T) → HasTimeDeriv T v h →
    AbsolutelyContinuousOnInterval (fun r => B (u r) (v r)) 0 T.val ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T.val →
      B (u t) (v t) - B (u s) (v s) =
        ∫ r in s..t, B (g r) (v r) + B (u r) (h r)

end FourVolumes.EQ01.Time
