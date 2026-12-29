import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WeightedOscillation

open Set
namespace FourVolumes.EQ01.Weighted.Spec
universe u

def representative : Prop :=
  ∃ C : ℝ → ℝ → ℝ → ℝ, ∀ q : Params, theta q < q.k →
    0 < C q.p q.k q.μ ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (v : ℝ → E), Mem q v →
      ∃ w : ℝ → E, ContinuousOn w (Icc 0 q.b) ∧ SameAE q v w ∧
        ‖w 0‖ ≤ C q.p q.k q.μ *
          (q.b ^ (-theta q) * lpNorm q v + q.b ^ (q.k - theta q) * seminorm q v) ∧
        ∀ z : ℝ → E, ContinuousOn z (Icc 0 q.b) → SameAE q v z → EqOn z w (Icc 0 q.b)

end FourVolumes.EQ01.Weighted.Spec
