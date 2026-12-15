import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! Transfer of the reverse squared-distance comparison in D03.07. -/

namespace Geo05.Specs.MWLower

universe u

/-- Every segment for the quadratic Wasserstein metric satisfies the flat lower
squared-distance inequality when the compact geodesic base satisfies it. -/
def reverseSquaredDistanceComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [Nonempty X],
    SegmentSpec.Geodesic X → KSquareSpec.ReverseSquaredDistanceComparison X →
    ∀ (m : MetricSpace (MCouplings.wassersteinSpaceValue X)),
      letI := m
      (∀ a b : MCouplings.wassersteinSpaceValue X,
        dist a b =
          MCouplings.w2Value (MCouplings.wassersteinEquivValue X a)
            (MCouplings.wassersteinEquivValue X b)) →
      KSquareSpec.ReverseSquaredDistanceComparison (MCouplings.wassersteinSpaceValue X)

end Geo05.Specs.MWLower
