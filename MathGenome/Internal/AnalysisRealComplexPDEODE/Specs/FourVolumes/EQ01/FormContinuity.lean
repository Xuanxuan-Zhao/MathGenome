import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FormResolvent

open MeasureTheory
namespace FourVolumes.EQ01.FormContinuity.Spec
open Forms.Spec Triple.Spec OperatorForm.Spec Time
universe v w

/-- The graph-norm L² condition is expressed in the two pivot coordinates. -/
def continuityType : Prop :=
  ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (a : Form ℝ V V), SymmetricCoercive a →
    ∀ (T : {t : ℝ // 0 < t}) (u f : ℝ → H),
      MemTimeH1 T u → MemLp f 2 (timeMeasure T) →
      (∀ᵐ t ∂timeMeasure T, (u t, f t) ∈ (part i a).graph) →
      ∃ r : ℝ → V, ContinuousOn r (Set.Icc 0 T.val) ∧
        (∀ᵐ t ∂timeMeasure T, i.val (r t) = u t)

end FourVolumes.EQ01.FormContinuity.Spec
