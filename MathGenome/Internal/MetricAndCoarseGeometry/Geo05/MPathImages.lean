import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPathCompact
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MEmbeddingLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPathImages

/-! Isometric embeddings of geodesic path spaces and transport of dynamical plans. -/

open MeasureTheory unitInterval

namespace Geo05.MPathImages

universe u v

section Paths

variable {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z] {i : X → Z}

/-- Compose a constant-speed geodesic with the ambient isometry. -/
def mapPath (hi : Isometry i) (γ : GeodesicPath X) : GeodesicPath Z :=
  Specs.MPathImages.mapPathValue hi γ

@[simp]
theorem eval_mapPath (hi : Isometry i) (t : I) (γ : GeodesicPath X) :
    GeodesicPath.eval t (mapPath hi γ) = i (GeodesicPath.eval t γ) :=
  rfl

@[simp]
theorem endpoints_mapPath (hi : Isometry i) (γ : GeodesicPath X) :
    (mapPath hi γ).endpoints = Prod.map i i γ.endpoints :=
  rfl

theorem mapPath_isometry (hi : Isometry i) : Isometry (mapPath hi) := by
  refine isometry_iff_dist_eq.mpr fun γ η => ?_
  apply le_antisymm
  · apply (GeodesicPath.dist_le_iff _ _ _).mpr
    intro t
    rw [eval_mapPath, eval_mapPath, hi.dist_eq]
    exact (GeodesicPath.dist_le_iff γ η _).mp le_rfl t
  · apply (GeodesicPath.dist_le_iff _ _ _).mpr
    intro t
    have h := (GeodesicPath.dist_le_iff (mapPath hi γ) (mapPath hi η) _).mp le_rfl t
    simpa only [eval_mapPath, hi.dist_eq] using h

private theorem mem_range_mapPath_iff (hi : Isometry i) (γ : GeodesicPath Z) :
    γ ∈ Set.range (mapPath hi) ↔ ∀ t : I, GeodesicPath.eval t γ ∈ Set.range i := by
  constructor
  · rintro ⟨η, rfl⟩ t
    exact ⟨GeodesicPath.eval t η, rfl⟩
  · intro h
    choose f hf using h
    have hf_cont : Continuous f := hi.isEmbedding.continuous_iff.mpr
      (show Continuous (i ∘ f) from by
        have heq : i ∘ f = γ.val := funext hf
        rw [heq]
        exact γ.val.continuous)
    let η : GeodesicPath X := ⟨⟨f, hf_cont⟩, fun s t => by
      change dist (f s) (f t) = dist s t * dist (f 0) (f 1)
      rw [← hi.dist_eq (f s) (f t), ← hi.dist_eq (f 0) (f 1),
        hf s, hf t, hf 0, hf 1]
      exact γ.property s t⟩
    exact ⟨η, Subtype.ext (ContinuousMap.ext hf)⟩

end Paths

section ImageDistance

variable {X : Type u} {Z : Type v} [MetricSpace Z]

/-- The supremum, over times in the unit interval, of the distance to the embedded space. -/
noncomputable def imageDistance (i : X → Z) (γ : GeodesicPath Z) : ℝ :=
  Specs.MPathImages.imageDistanceValue i γ

private theorem bddAbove_range_infDist (i : X → Z) (γ : GeodesicPath Z) :
    BddAbove (Set.range fun t : I => Metric.infDist (γ.eval t) (Set.range i)) :=
  (isCompact_range ((Metric.continuous_infDist_pt (Set.range i)).comp
    γ.val.continuous)).bddAbove

/-- A bound on the path's distance to the image is equivalent to a bound at every time. -/
theorem imageDistance_le_iff (i : X → Z) (γ : GeodesicPath Z) (r : ℝ) :
    imageDistance i γ ≤ r ↔ ∀ t : I, Metric.infDist (γ.eval t) (Set.range i) ≤ r :=
  ciSup_le_iff (bddAbove_range_infDist i γ)

theorem continuous_imageDistance (i : X → Z) : Continuous (imageDistance i) := by
  apply (show LipschitzWith 1 (imageDistance i) from ?_).continuous
  apply LipschitzWith.of_le_add
  intro γ η
  apply (imageDistance_le_iff i γ _).mpr
  intro t
  exact Metric.infDist_le_infDist_add_dist.trans
    (add_le_add (le_ciSup (bddAbove_range_infDist i η) t)
      ((GeodesicPath.dist_le_iff γ η _).mp le_rfl t))

end ImageDistance

theorem range_mapPath {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]
    [CompactSpace X] [Nonempty X]
    {i : X → Z} (hi : Isometry i) :
    Set.range (mapPath hi) = {γ | imageDistance i γ = 0} := by
  ext γ
  change γ ∈ Set.range (mapPath hi) ↔ imageDistance i γ = 0
  rw [mem_range_mapPath_iff hi γ]
  constructor
  · intro h
    apply le_antisymm ((imageDistance_le_iff i γ 0).mpr fun t =>
      (Metric.infDist_zero_of_mem (h t)).le)
    exact Metric.infDist_nonneg.trans (le_ciSup (bddAbove_range_infDist i γ) (0 : I))
  · intro h t
    have hle := (imageDistance_le_iff i γ 0).mp h.le t
    exact (hi.isClosedEmbedding.isClosed_range.mem_iff_infDist_zero
      (Set.range_nonempty i)).mpr (le_antisymm hle Metric.infDist_nonneg)

section Laws

variable {X : Type u} {Z : Type v} [MetricSpace X] [MetricSpace Z]

theorem plan_pullback_iff [CompactSpace X] [Nonempty X] {i : X → Z} (hi : Isometry i)
    (plan : DynamicalPlan Z) :
    plan.toMeasure {γ | imageDistance i γ = 0}ᶜ = 0 ↔
      ∃! π : DynamicalPlan X, π.map (mapPath hi) = plan := by
  let : CompactSpace (GeodesicPath X) := MPathCompact.compactSpace
  rw [← range_mapPath hi]
  exact probabilityMap_existsUnique_iff (mapPath_isometry hi) plan

variable [MeasurableSpace X] [MeasurableSpace Z] [BorelSpace X] [BorelSpace Z]

private theorem measurable_endpoints : Measurable (GeodesicPath.endpoints (X := X)) :=
  (GeodesicPath.continuous_eval 0).measurable.prodMk
    (GeodesicPath.continuous_eval 1).measurable

theorem timeMarginal_map {i : X → Z} (hi : Isometry i) (t : I) (plan : DynamicalPlan X) :
    timeMarginal t (plan.map (mapPath hi)) = (timeMarginal t plan).map i := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [timeMarginal, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (GeodesicPath.continuous_eval t).measurable
      (mapPath_isometry hi).continuous.measurable,
    Measure.map_map hi.continuous.measurable (GeodesicPath.continuous_eval t).measurable]
  rfl

theorem endpointLaw_map {i : X → Z} (hi : Isometry i) (plan : DynamicalPlan X) :
    endpointLaw (plan.map (mapPath hi)) = (endpointLaw plan).map (Prod.map i i) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [endpointLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_endpoints (X := Z))
      (mapPath_isometry hi).continuous.measurable,
    Measure.map_map (hi.continuous.measurable.prodMap hi.continuous.measurable)
      (measurable_endpoints (X := X))]
  rfl

theorem isOptimalDynamicalPlan_map_iff [CompactSpace X] [CompactSpace Z]
    {i : X → Z} (hi : Isometry i) (μ₀ μ₁ : ProbabilityMeasure X) (plan : DynamicalPlan X) :
    IsOptimalDynamicalPlan (μ₀.map i) (μ₁.map i) (plan.map (mapPath hi)) ↔
      IsOptimalDynamicalPlan μ₀ μ₁ plan := by
  unfold IsOptimalDynamicalPlan
  rw [endpointLaw_map hi]
  exact isOptimalCoupling_map_iff hi μ₀ μ₁ (endpointLaw plan)

end Laws

end Geo05.MPathImages
