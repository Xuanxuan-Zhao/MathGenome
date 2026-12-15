import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalUpper
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KRectifiableLift
import Mathlib.Topology.Covering.Basic

/-! Surjectivity and the covering property of the endpoint charts in C04.05. -/

namespace Geo05.KRadialCoverSpec

universe u v

def surjective : Prop :=
  ∀ {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X]
    [CompleteSpace L] [Nonempty L] {e : L → X},
    Specs.Geo05.KRectifiableLift.ballLocalIsometryValue e →
    Specs.Geo05.Intrinsic.lengthSpaceValue X → Function.Surjective e

def isCoveringMap : Prop :=
  ∀ {L : Type u} {X : Type v} [MetricSpace L] [MetricSpace X]
    [CompleteSpace L] [Nonempty L] {e : L → X},
    Specs.Geo05.KRectifiableLift.ballLocalIsometryValue e →
    Specs.Geo05.Intrinsic.lengthSpaceValue X → LocalUpperSpec.locallyCATZero X →
    IsCoveringMap e

end Geo05.KRadialCoverSpec
