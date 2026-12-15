import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare
import Mathlib.Analysis.Convex.Function

/-! The two concavity facts used in the line splitting argument of C04.10. -/

namespace Geo05.KLineConcavitySpec

universe u

def concaveOn_sq_dist_sub_sq : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (c : SegmentSpec.GeodesicLine X) (z : X),
      ConcaveOn ℝ Set.univ (fun t : ℝ => dist z (c.val t) ^ 2 - t ^ 2)

def exists_const_of_concaveOn_affine_lower_bound : Prop :=
  ∀ (f : ℝ → ℝ) (m b : ℝ),
    ConcaveOn ℝ Set.univ f →
    (∀ t : ℝ, m * t + b ≤ f t) →
    ∃ k : ℝ, ∀ t : ℝ, f t = m * t + b + k

end Geo05.KLineConcavitySpec
