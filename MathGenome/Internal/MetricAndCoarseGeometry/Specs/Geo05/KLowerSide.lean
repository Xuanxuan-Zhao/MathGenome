import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSideLower
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSquare

set_option autoImplicit false

namespace Geo05.LowerSideTheoremSpec

universe u

/-- The ambient four-point comparison implies lower vertex-to-side comparison
on every segment contained in the domain. -/
def lowerSideComparisonOn_of_cbbOn : Prop :=
  ∀ {X : Type u} [MetricSpace X] {k : ℝ} {U : Set X},
    ComparisonSpec.cbbOn k U → SideLowerSpec.lowerSideComparisonOn k U

/-- At curvature zero, the ambient vertex-to-side bound is reverse CN. -/
def lowerSideComparisonOn_zero_iff_reverseSquaredDistanceComparisonOn : Prop :=
  ∀ {X : Type u} [MetricSpace X] (U : Set X),
    SideLowerSpec.lowerSideComparisonOn 0 U ↔ KSquareSpec.ReverseSquaredDistanceComparisonOn U

/-- The flat equivalence on the whole space. -/
def lowerSideComparison_zero_iff_reverseSquaredDistanceComparison : Prop :=
  ∀ (X : Type u) [MetricSpace X],
    SideLowerSpec.lowerSideComparison 0 X ↔ KSquareSpec.ReverseSquaredDistanceComparison X

/-- A global CBB(0) bound gives the reverse squared-distance comparison. -/
def reverseSquaredDistanceComparison_of_cbb_zero : Prop :=
  ∀ {X : Type u} [MetricSpace X], ComparisonSpec.cbb 0 X →
    KSquareSpec.ReverseSquaredDistanceComparison X

end Geo05.LowerSideTheoremSpec
