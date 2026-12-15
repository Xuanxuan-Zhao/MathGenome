import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Geometry.CAT0Comparison

/-! Upper and lower squared-distance comparisons on normalized geodesic segments. -/

namespace Geo05

universe u

/-- The CAT(0) squared-distance inequality along every normalized segment. -/
abbrev SquaredDistanceComparison (X : Type u) [MetricSpace X] : Prop :=
  LinearAlgebraicGroups.Geometry.SquaredDistanceComparison X

/-- The CAT(0) squared-distance inequality at segment midpoints. -/
abbrev MidpointComparison (X : Type u) [MetricSpace X] : Prop :=
  LinearAlgebraicGroups.Geometry.MidpointComparison X

/-- The reverse squared-distance inequality along every normalized segment. -/
abbrev ReverseSquaredDistanceComparison (X : Type u) [MetricSpace X] : Prop :=
  KSquareSpec.ReverseSquaredDistanceComparison X

/-- Reverse squared-distance comparison on a domain with ambient distances. -/
abbrev ReverseSquaredDistanceComparisonOn {X : Type u} [MetricSpace X] (U : Set X) : Prop :=
  KSquareSpec.ReverseSquaredDistanceComparisonOn U

end Geo05
