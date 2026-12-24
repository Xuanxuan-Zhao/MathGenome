import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData

namespace Specs.YeChenExp.MotionSobolev

/-- The circle distortion bound is uniform for sufficiently small radii on each
compact set of centers. Comparing all pairs of circle points expresses the
maximum/minimum bound without choosing extrema. -/
def metricDistortion_sobolev_type : Prop :=
  ∀ (h : ℂ ≃ₜ ℂ) (K : ℝ), 1 ≤ K →
    (∀ C : Set ℂ, IsCompact C → ∃ δ > (0 : ℝ),
      ∀ x ∈ C, ∀ r : ℝ, 0 < r → r < δ →
        ∀ y ∈ Metric.sphere x r, ∀ z ∈ Metric.sphere x r,
          dist (h y) (h x) ≤ K * dist (h z) (h x)) →
    WeakData.SobolevOn Set.univ (h : ℂ → ℂ)

end Specs.YeChenExp.MotionSobolev
