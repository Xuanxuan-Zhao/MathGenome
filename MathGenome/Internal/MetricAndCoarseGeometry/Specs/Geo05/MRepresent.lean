import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths

/-! The converse displacement-plan theorem of D03.02. -/

open MeasureTheory unitInterval

namespace Geo05.Specs.MRepresent

universe u

open MCouplings MPaths

/-- Every constant-speed Wasserstein geodesic is the family of time marginals of
one dynamical plan whose endpoint coupling is optimal. -/
def exists_optimalDynamicalPlan : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    SegmentSpec.Geodesic X →
    ∀ (m : MetricSpace (wassersteinSpaceValue X)),
      letI := m
      (∀ a b : wassersteinSpaceValue X,
        dist a b = w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) →
      ∀ {a b : wassersteinSpaceValue X} (p : SegmentSpec.GeodesicSegment a b),
        ∃ P : dynamicalPlanValue X,
          isOptimalDynamicalPlanValue (wassersteinEquivValue X a) (wassersteinEquivValue X b) P ∧
          ∀ t : I, timeMarginalValue t P = wassersteinEquivValue X (p.val t)

end Geo05.Specs.MRepresent
