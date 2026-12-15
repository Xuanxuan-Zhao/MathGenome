import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLiftLocal

/-! Completeness of the lifted length metric in C04.05. -/

namespace Specs.Geo05.KLiftComplete

universe u v

/-- A path-connected cover of a complete locally CAT(0) length space carries
a complete metric that induces its covering topology and measures distance
by the infimum of projected path lengths. -/
def LiftedMetricComplete : Prop :=
  ∀ {E : Type u} {Y : Type v} [τ : TopologicalSpace E] [PathConnectedSpace E]
    [MetricSpace Y] [CompleteSpace Y] (p : E → Y),
    IsCoveringMap p → Function.Surjective p →
    Intrinsic.lengthSpaceValue Y → _root_.Geo05.LocalUpperSpec.locallyCATZero Y →
    ∃ m : MetricSpace E,
      m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = τ ∧
      (∀ a b, m.toEDist.edist a b = KLiftDistance.liftedDistanceValue p a b) ∧
      @CompleteSpace E m.toPseudoMetricSpace.toUniformSpace

end Specs.Geo05.KLiftComplete
