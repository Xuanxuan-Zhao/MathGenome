import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic
import Mathlib.Topology.MetricSpace.Bounded

/-! The properness conclusion of the metric Hopf–Rinow theorem in C01.03. -/

namespace Specs.Geo05.MetricProperness

universe u

/-- A complete locally compact length space is proper. -/
def Properness : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X],
    Intrinsic.lengthSpaceValue X → ProperSpace X

/-- Every closed bounded subset of a complete locally compact length space is compact. -/
def ClosedBoundedCompact : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X],
    Intrinsic.lengthSpaceValue X → ∀ {s : Set X},
      IsClosed s → Bornology.IsBounded s → IsCompact s

end Specs.Geo05.MetricProperness
