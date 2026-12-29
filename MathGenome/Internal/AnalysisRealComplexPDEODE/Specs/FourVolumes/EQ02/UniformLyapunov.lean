import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Stability
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Set Metric
namespace FourVolumes.EQ02.UniformLyapunov.Types
universe u

/-- EQ02-C05-10, forward direction. The joint differential applied to
(1, f t x) is the sum of the time and state terms, relative at time zero. -/
def uniformLyapunov : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {R : ℝ}
    (ho : RelativelyOpenDomain (Ici 0) U)
    (hf : ContinuousOn (Function.uncurry f) U)
    (hR : 0 < R) (hU : Ici 0 ×ˢ ball (0 : E) R ⊆ U)
    (hz : ∀ t ≥ 0, f t 0 = 0)
    (hlip : LocalStateLipschitzOnTime (Ici 0) (Ici 0 ×ˢ ball 0 R) f)
    (V : ℝ → E → ℝ) (W₁ W₂ W₃ : E → ℝ)
    (hV : ContDiffOn ℝ 1 (Function.uncurry V) (Ici 0 ×ˢ ball 0 R))
    (h₁ : ContinuousOn W₁ (ball 0 R)) (p₁ : PositiveDefiniteNearZero W₁)
    (h₂ : ContinuousOn W₂ (ball 0 R)) (p₂ : PositiveDefiniteNearZero W₂)
    (h₃ : ContinuousOn W₃ (ball 0 R)) (p₃ : PositiveDefiniteNearZero W₃)
    (bounds : ∀ t ≥ 0, ∀ x : E, ‖x‖ < R → W₁ x ≤ V t x ∧ V t x ≤ W₂ x)
    (dec : ∀ t ≥ 0, ∀ x : E, ‖x‖ < R →
      fderivWithin ℝ (Function.uncurry V) (Ici 0 ×ˢ ball 0 R) (t,x) (1,f t x) ≤ -W₃ x),
    UniformlyAsymptoticallyStable U f

end FourVolumes.EQ02.UniformLyapunov.Types
