import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Primitive
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.DirichletEmbedding

open MeasureTheory Set
namespace FourVolumes.EQ01.Wave
open Spatial.Spec Time

/-- The trace is taken on the continuous representative in the indicated space. -/
def ZeroTrace (T : {t : ℝ // 0 < t}) {X : Type} [NormedAddCommGroup X]
    (u : ℝ → X) : Prop :=
  ∃ U : ℝ → X, ContinuousOn U (Icc 0 T.val) ∧ u =ᵐ[timeMeasure T] U ∧ U 0 = 0

def uniquenessStatement : Prop :=
  ∀ {n : ℕ} (Ω : Domain n), Bornology.IsBounded (Ω : Set (Space n)) →
  ∀ (T : {t : ℝ // 0 < t}) (w : ℝ → H10 ℝ Ω) (v : ℝ → Spatial.Spec.Lp ℝ Ω 2)
    (a : ℝ → Hminus1 ℝ Ω),
    MemLp w 2 (timeMeasure T) → MemLp v 2 (timeMeasure T) → MemLp a 2 (timeMeasure T) →
    HasTimeDeriv T (fun t => P201.hZeroUnderlying Ω (w t)) v →
    HasTimeDeriv T (fun t => P201.pivot Ω (v t)) a →
    (∀ᵐ t ∂timeMeasure T, ∀ z : H10 ℝ Ω, a t z +
      (∑ j : Fin n, inner ℝ (P201.hFirstDerivative (w t).val j)
        (P201.hFirstDerivative z.val j)) = 0) →
    ZeroTrace T (fun t => P201.hZeroUnderlying Ω (w t)) →
    ZeroTrace T (fun t => P201.pivot Ω (v t)) →
    w =ᵐ[timeMeasure T] 0

end FourVolumes.EQ01.Wave
