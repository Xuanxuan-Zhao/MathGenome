import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths

/-! The forward displacement construction of D03.02. -/

open MeasureTheory unitInterval

namespace Geo05.Specs.MDisplacement

open MCouplings MPaths

universe u

/-- Each prescribed optimal endpoint coupling admits a dynamical lift. -/
def exists_dynamical_lift : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    SegmentSpec.Geodesic X →
    ∀ (μ₀ μ₁ : ProbabilityMeasure X) (q : ProbabilityMeasure (X × X)),
      isOptimalCouplingValue μ₀ μ₁ q →
        ∃ plan : dynamicalPlanValue X, endpointLawValue plan = q

/-- The time marginals of every optimal dynamical plan have constant speed.
The distance on the time interval is the absolute difference of the parameters. -/
def w2_timeMarginal_eq : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ∀ (μ₀ μ₁ : ProbabilityMeasure X) (plan : dynamicalPlanValue X),
      isOptimalDynamicalPlanValue μ₀ μ₁ plan →
        ∀ s t : I, w2Value (timeMarginalValue s plan) (timeMarginalValue t plan) =
          dist s t * w2Value μ₀ μ₁

/-- The law copy with distance given by quadratic transport is geodesic. -/
def wasserstein_geodesic : Prop :=
  ∀ (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    SegmentSpec.Geodesic X →
      ∃ m : MetricSpace (wassersteinSpaceValue X),
        (∀ a b : wassersteinSpaceValue X,
          @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
            w2Value (wassersteinEquivValue X a) (wassersteinEquivValue X b)) ∧
        @SegmentSpec.Geodesic (wassersteinSpaceValue X) m

end Geo05.Specs.MDisplacement
