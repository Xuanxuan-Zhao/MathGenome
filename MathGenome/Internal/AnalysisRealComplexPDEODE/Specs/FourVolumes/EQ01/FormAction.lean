import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple

open MeasureTheory
namespace FourVolumes.EQ01.FormAction.Spec
open Forms.Spec Triple.Spec Time

/-- The action uses only the energy space of the triple. -/
def boundedActionType : Prop :=
  ∀ {𝕜 : Type*} {V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    {T : {t : ℝ // 0 < t}} {a : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜} {M : ℝ},
    0 ≤ M → MeasurableFamily T a M →
    ∃ A : Lp V 2 (timeMeasure T) →L[𝕜] Lp (Antidual 𝕜 V) 2 (timeMeasure T),
      ‖A‖ ≤ M ∧ ∀ u, ⇑(A u) =ᵐ[timeMeasure T] fun t => action a M t (u t)

end FourVolumes.EQ01.FormAction.Spec
