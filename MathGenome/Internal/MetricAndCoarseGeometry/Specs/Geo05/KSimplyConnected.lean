import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The simply connected case of the metric Cartan–Hadamard theorem. -/

set_option autoImplicit false

namespace Geo05.SimplyConnectedSpec

universe u

/-- A simply connected complete length space that is locally CAT(0) for the
intrinsic neighborhood metrics is CAT(0) for its given metric. -/
def cat_of_locallyCATZero : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [SimplyConnectedSpace X],
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    ComparisonSpec.cat 0 X

end Geo05.SimplyConnectedSpec
