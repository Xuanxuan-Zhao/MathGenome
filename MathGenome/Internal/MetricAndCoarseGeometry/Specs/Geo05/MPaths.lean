import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCouplings

/-! The normalized geodesic path space and dynamical plans of D03.02. -/

open MeasureTheory unitInterval

namespace Geo05.Specs.MPaths

universe u

variable {X : Type u} [MetricSpace X]

def geodesicPathType := ∀ (X : Type u) [MetricSpace X], Type u

/-- Constant-speed geodesics with variable endpoints, including constant paths. -/
abbrev geodesicPathValue (X : Type u) [MetricSpace X] :=
  {γ : C(I, X) // ∀ s t : I, dist (γ s) (γ t) = dist s t * dist (γ 0) (γ 1)}

def geodesicPathMetricType :=
  ∀ (X : Type u) [MetricSpace X], MetricSpace (geodesicPathValue X)

noncomputable abbrev geodesicPathMetricValue (X : Type u) [MetricSpace X] :
    MetricSpace (geodesicPathValue X) :=
  inferInstance

def geodesicPathMeasurableSpaceType :=
  ∀ (X : Type u) [MetricSpace X], MeasurableSpace (geodesicPathValue X)

instance geodesicPathMeasurableSpaceValue (X : Type u) [MetricSpace X] :
    MeasurableSpace (geodesicPathValue X) :=
  borel (geodesicPathValue X)

instance (X : Type u) [MetricSpace X] : BorelSpace (geodesicPathValue X) :=
  ⟨rfl⟩

def evalType := ∀ {X : Type u} [MetricSpace X], I → geodesicPathValue X → X

def evalValue (t : I) (γ : geodesicPathValue X) : X :=
  γ.val t

def endpointsType := ∀ {X : Type u} [MetricSpace X], geodesicPathValue X → X × X

def endpointsValue (γ : geodesicPathValue X) : X × X :=
  (γ.val 0, γ.val 1)

def dynamicalPlanType := ∀ (X : Type u) [MetricSpace X], Type u

abbrev dynamicalPlanValue (X : Type u) [MetricSpace X] :=
  ProbabilityMeasure (geodesicPathValue X)

def timeMarginalType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    I → dynamicalPlanValue X → ProbabilityMeasure X

noncomputable def timeMarginalValue [MeasurableSpace X] [BorelSpace X]
    (t : I) (plan : dynamicalPlanValue X) : ProbabilityMeasure X :=
  plan.map (evalValue t)

def endpointLawType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
    dynamicalPlanValue X → ProbabilityMeasure (X × X)

noncomputable def endpointLawValue [MeasurableSpace X] [BorelSpace X]
    (plan : dynamicalPlanValue X) : ProbabilityMeasure (X × X) :=
  plan.map endpointsValue

def isOptimalDynamicalPlanType :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X],
    ProbabilityMeasure X → ProbabilityMeasure X → dynamicalPlanValue X → Prop

noncomputable def isOptimalDynamicalPlanValue
    [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ₀ μ₁ : ProbabilityMeasure X) (plan : dynamicalPlanValue X) : Prop :=
  MCouplings.isOptimalCouplingValue μ₀ μ₁ (endpointLawValue plan)

def dist_le_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (γ η : geodesicPathValue X) (r : ℝ),
    dist γ η ≤ r ↔ ∀ t : I, dist (evalValue t γ) (evalValue t η) ≤ r

def continuous_eval : Prop :=
  ∀ {X : Type u} [MetricSpace X] (t : I),
    Continuous (evalValue (X := X) t)

def continuous_endpoints : Prop :=
  ∀ {X : Type u} [MetricSpace X], Continuous (endpointsValue (X := X))

def segment_equiv_endpoint_fibre : Prop :=
  ∀ {X : Type u} [MetricSpace X] (x y : X),
    ∃ e : SegmentSpec.GeodesicSegment x y ≃
        {γ : geodesicPathValue X // endpointsValue γ = (x, y)},
      Isometry e ∧ ∀ (p : SegmentSpec.GeodesicSegment x y) (t : I),
        evalValue t (e p).val = p.val t

def endpointLaw_marginals : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (plan : dynamicalPlanValue X),
      (endpointLawValue plan).map Prod.fst = timeMarginalValue 0 plan ∧
      (endpointLawValue plan).map Prod.snd = timeMarginalValue 1 plan

end Geo05.Specs.MPaths
