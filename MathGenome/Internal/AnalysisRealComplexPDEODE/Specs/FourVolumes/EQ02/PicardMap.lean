import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.BoxIteration

open Set Filter FourVolumes.EQ02
open scoped Topology

namespace Specs.FourVolumes.EQ02

/-- The same self-map works on every compact subinterval of the box
meeting the time and state bounds. Convergence uses the uniform metric. -/
def picardMap_estimates : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E → E} {s₀ a : ℝ} {c : E} {b M L h : ℝ}
    {J : Set ℝ} [CompactSpace ↥J] {s : J} {ξ : ↥(Metric.closedBall c b)},
    BoxBound f s₀ a c b M → BoxLipschitz f s₀ a c b L →
    SolutionInterval J → J ⊆ Icc (s₀ - a) (s₀ + a) →
    (∀ t ∈ J, |t - (s : ℝ)| ≤ h) → ‖(ξ : E) - c‖ + M * h ≤ b →
    ∃ H : PicardPreserves f s ξ,
      (∀ z w : BallPath J c b, ballPathDist (picardMap f s ξ H z) (picardMap f s ξ H w)
        ≤ L * h * ballPathDist z w) ∧
      (∀ z : BallPath J c b, picardMap f s ξ H z = z ↔
        ClassicalIVP (ClosedBox s₀ a c b) f J (ballPathFun z) s ξ) ∧
      (L * h < 1 → ∃ p : BallPath J c b, picardMap f s ξ H p = p ∧
        (∀ w, picardMap f s ξ H w = w → w = p) ∧
        ClassicalIVP (ClosedBox s₀ a c b) f J (ballPathFun p) s ξ ∧
        ∀ z : BallPath J c b, Tendsto (picardIterate f s ξ H z) atTop (𝓝 p) ∧
          ∀ j : ℕ, ballPathDist (picardIterate f s ξ H z j) p ≤
            (L * h) ^ j * ballPathDist (picardMap f s ξ H z) z / (1 - L * h))

end Specs.FourVolumes.EQ02
