import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeightedNorm

open scoped ContDiff
namespace FourVolumes.EQ01.Weighted.Spec
universe u

def shrinkingCutoffType : Prop :=
  ∀ (q : Params), q.k < theta q →
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (e : E), ‖e‖ = 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < q.b →
      ∃ v : ℝ → E, ContDiff ℝ ∞ v ∧ v 0 = e ∧ (∀ t, δ ≤ t → v t = 0) ∧
        Mem q v ∧ lpNorm q v ≤ C * δ ^ theta q ∧
        seminorm q v ≤ C * δ ^ (theta q - q.k)

end FourVolumes.EQ01.Weighted.Spec
