import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSideLower

set_option autoImplicit false

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

@[inherit_doc SideLowerSpec.lowerSideComparisonOn]
abbrev LowerSideComparisonOn (k : ℝ) (U : Set X) : Prop :=
  SideLowerSpec.lowerSideComparisonOn k U

@[inherit_doc SideLowerSpec.lowerSideComparison]
abbrev LowerSideComparison (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  SideLowerSpec.lowerSideComparison k X

end Geo05
