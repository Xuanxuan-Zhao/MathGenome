import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.RCLike.Basic

open Filter Topology

namespace FourVolumes.EQ01.ImplicitAnalytic.Spec

/-- EQ01-D01-02. The derivative restricted to the second factor is G_w.
The last equivalence identifies the whole local zero set with the branch graph. -/
def branchType : Prop :=
  ∀ {K E W F : Type} [RCLike K]
    [NormedAddCommGroup E] [NormedSpace K E] [CompleteSpace E]
    [NormedAddCommGroup W] [NormedSpace K W] [CompleteSpace W]
    [NormedAddCommGroup F] [NormedSpace K F] [CompleteSpace F]
    (G : E × W → F) (a : E) (b : W),
    AnalyticAt K G (a, b) → G (a, b) = 0 →
    (fderiv K G (a, b) ∘L ContinuousLinearMap.inr K E W).IsInvertible →
    ∃ w : E → W, w a = b ∧ AnalyticAt K w a ∧
      (∀ᶠ z in 𝓝 a, G (z, w z) = 0) ∧
      (∀ᶠ p in 𝓝 (a, b), G p = 0 ↔ w p.1 = p.2)

end FourVolumes.EQ01.ImplicitAnalytic.Spec
