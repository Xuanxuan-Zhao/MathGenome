import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCouplings
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPaths

/-! Geodesic path space and the laws carried by it. -/

open MeasureTheory unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- Continuous constant-speed geodesics on the unit interval with variable endpoints. -/
abbrev GeodesicPath (X : Type u) [MetricSpace X] :=
  Specs.MPaths.geodesicPathValue X

/-- The restriction of the uniform metric on continuous maps. -/
noncomputable abbrev geodesicPathMetric (X : Type u) [MetricSpace X] :
    MetricSpace (GeodesicPath X) :=
  Specs.MPaths.geodesicPathMetricValue X

/-- The Borel sigma algebra of the uniform metric. -/
abbrev geodesicPathMeasurableSpace (X : Type u) [MetricSpace X] :
    MeasurableSpace (GeodesicPath X) :=
  Specs.MPaths.geodesicPathMeasurableSpaceValue X

/-- Evaluation at a time in the unit interval. -/
def GeodesicPath.eval (t : I) (γ : GeodesicPath X) : X :=
  γ.val t

/-- The ordered endpoints of a geodesic. -/
def GeodesicPath.endpoints (γ : GeodesicPath X) : X × X :=
  (γ.val 0, γ.val 1)

theorem GeodesicPath.dist_le_iff (γ η : GeodesicPath X) (r : ℝ) :
    dist γ η ≤ r ↔ ∀ t : I, dist (GeodesicPath.eval t γ) (GeodesicPath.eval t η) ≤ r :=
  ContinuousMap.dist_le_iff_of_nonempty

theorem GeodesicPath.continuous_eval (t : I) :
    Continuous (GeodesicPath.eval (X := X) t) :=
  (continuous_eval_const t : Continuous (fun f : C(I, X) => f t)).comp continuous_subtype_val

theorem GeodesicPath.continuous_endpoints :
    Continuous (GeodesicPath.endpoints (X := X)) :=
  (GeodesicPath.continuous_eval 0).prodMk (GeodesicPath.continuous_eval 1)

/-- Forgetting fixed endpoints identifies normalized segments with the endpoint fibre. -/
def GeodesicSegment.equivEndpointFibre (x y : X) :
    GeodesicSegment x y ≃ {γ : GeodesicPath X // γ.endpoints = (x, y)} where
  toFun p := ⟨⟨p.val.toContinuousMap, fun s t => by
    change dist (p.val s) (p.val t) = dist s t * dist (p.val 0) (p.val 1)
    rw [p.val.source, p.val.target]
    exact p.property s t⟩, Prod.ext p.val.source p.val.target⟩
  invFun γ := by
    have h₀ : γ.val.val 0 = x := congrArg Prod.fst γ.property
    have h₁ : γ.val.val 1 = y := congrArg Prod.snd γ.property
    refine ⟨⟨γ.val.val, h₀, h₁⟩, fun s t => ?_⟩
    change dist (γ.val.val s) (γ.val.val t) = dist s t * dist x y
    rw [γ.val.property s t, h₀, h₁]
  left_inv p := Subtype.ext (Path.ext rfl)
  right_inv γ := Subtype.ext (Subtype.ext rfl)

theorem segment_equiv_endpoint_fibre (x y : X) :
    ∃ e : GeodesicSegment x y ≃ {γ : GeodesicPath X // γ.endpoints = (x, y)},
      Isometry e ∧ ∀ (p : GeodesicSegment x y) (t : I),
        GeodesicPath.eval t (e p).val = p.val t :=
  ⟨GeodesicSegment.equivEndpointFibre x y, isometry_iff_dist_eq.mpr (fun _ _ => rfl),
    fun _ _ => rfl⟩

/-- A Borel probability law on the geodesic path space. -/
abbrev DynamicalPlan (X : Type u) [MetricSpace X] :=
  ProbabilityMeasure (GeodesicPath X)

section Laws

variable [MeasurableSpace X]

/-- The pushforward under time evaluation. -/
noncomputable def timeMarginal [BorelSpace X] (t : I) (plan : DynamicalPlan X) : ProbabilityMeasure X :=
  plan.map (GeodesicPath.eval t)

/-- The joint pushforward under the two endpoint evaluations. -/
noncomputable def endpointLaw [BorelSpace X] (plan : DynamicalPlan X) : ProbabilityMeasure (X × X) :=
  plan.map GeodesicPath.endpoints

theorem endpointLaw_marginals [BorelSpace X] (plan : DynamicalPlan X) :
    (endpointLaw plan).map Prod.fst = timeMarginal 0 plan ∧
    (endpointLaw plan).map Prod.snd = timeMarginal 1 plan := by
  have hE : Measurable (GeodesicPath.endpoints (X := X)) :=
    (GeodesicPath.continuous_eval 0).measurable.prodMk
      (GeodesicPath.continuous_eval 1).measurable
  constructor
  · apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_fst hE
  · apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map measurable_snd hE

/-- A dynamical plan is optimal when its endpoint law is an optimal coupling. -/
noncomputable def IsOptimalDynamicalPlan [BorelSpace X] [CompactSpace X] (μ₀ μ₁ : ProbabilityMeasure X)
    (plan : DynamicalPlan X) : Prop :=
  IsOptimalCoupling μ₀ μ₁ (endpointLaw plan)

end Laws

end Geo05
