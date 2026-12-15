import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MWMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDirac

/-! The isometric Dirac embedding into quadratic Wasserstein space. -/

open MeasureTheory unitInterval

universe u

namespace Geo05

/-- The Dirac probability regarded as a point of Wasserstein space. -/
noncomputable def WassersteinSpace.dirac {X : Type u} [MeasurableSpace X] (x : X) :
    WassersteinSpace X :=
  (WassersteinSpace.equivProbabilityMeasure X).symm (diracProba x)

section Couplings

variable {X : Type u} [MeasurableSpace X] [MeasurableSingletonClass X]

private theorem ae_eq_of_map_eq_dirac {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → X} (hf : Measurable f) {x : X} (h : μ.map f = Measure.dirac x) :
    ∀ᵐ a ∂μ, f a = x := by
  refine (ae_map_iff hf.aemeasurable (measurableSet_singleton x)).mp ?_
  rw [h]
  exact (ae_dirac_iff (measurableSet_singleton x)).mpr rfl

end Couplings

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The only coupling of two Dirac probabilities is the Dirac probability on their pair. -/
theorem mem_couplings_dirac_iff (x y : X) (π : ProbabilityMeasure (X × X)) :
    π ∈ couplings (diracProba x) (diracProba y) ↔ π = diracProba (x, y) := by
  constructor
  · intro h
    have hx := ae_eq_of_map_eq_dirac measurable_fst
      (congrArg ProbabilityMeasure.toMeasure h.1)
    have hy := ae_eq_of_map_eq_dirac measurable_snd
      (congrArg ProbabilityMeasure.toMeasure h.2)
    have hxy : id =ᵐ[π.toMeasure] (fun _ ↦ (x, y)) := by
      filter_upwards [hx, hy] with z hz₁ hz₂
      exact Prod.ext hz₁ hz₂
    apply ProbabilityMeasure.toMeasure_injective
    change π.toMeasure = Measure.dirac (x, y)
    calc
      π.toMeasure = π.toMeasure.map id := Measure.map_id.symm
      _ = π.toMeasure.map (fun _ ↦ (x, y)) := Measure.map_congr hxy
      _ = Measure.dirac (x, y) := by simp
  · rintro rfl
    constructor
    · exact ProbabilityMeasure.toMeasure_injective (Measure.map_dirac' measurable_fst (x, y))
    · exact ProbabilityMeasure.toMeasure_injective (Measure.map_dirac' measurable_snd (x, y))

variable [CompactSpace X]

@[simp]
theorem w2_dirac (x y : X) : W2 (diracProba x) (diracProba y) = dist x y := by
  obtain ⟨π, hπ⟩ := exists_optimalCoupling (diracProba x) (diracProba y)
  have hcost := (isOptimalCoupling_iff_cost_eq_w2_sq _ _ π hπ.1).mp hπ
  rw [(mem_couplings_dirac_iff x y π).mp hπ.1] at hcost
  have hδ : transportCost (diracProba (x, y)) = dist x y ^ (2 : ℕ) :=
    integral_dirac (fun z : X × X ↦ dist z.1 z.2 ^ (2 : ℕ)) (x, y)
  exact (sq_eq_sq₀ (w2_nonneg _ _) dist_nonneg).mp (hcost.symm.trans hδ)

theorem isometry_dirac_of_dist_eq_w2 (m : MetricSpace (WassersteinSpace X))
    (hm : ∀ a b : WassersteinSpace X, @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
      W2 (WassersteinSpace.equivProbabilityMeasure X a)
        (WassersteinSpace.equivProbabilityMeasure X b)) :
    letI : MetricSpace (WassersteinSpace X) := m
    Isometry (WassersteinSpace.dirac : X → WassersteinSpace X) := by
  let _ : MetricSpace (WassersteinSpace X) := m
  refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
  rw [hm]
  exact w2_dirac x y

/-- The Dirac map is isometric for the canonical quadratic Wasserstein metric. -/
theorem dirac_isometry : Isometry (WassersteinSpace.dirac : X → WassersteinSpace X) :=
  isometry_dirac_of_dist_eq_w2 inferInstance WassersteinSpace.dist_eq_w2

/-- The Dirac image of a normalized geodesic is a geodesic with identical parameters. -/
theorem exists_dirac_segment (m : MetricSpace (WassersteinSpace X))
    (hm : ∀ a b : WassersteinSpace X, @Dist.dist _ m.toPseudoMetricSpace.toDist a b =
      W2 (WassersteinSpace.equivProbabilityMeasure X a)
        (WassersteinSpace.equivProbabilityMeasure X b)) :
    letI : MetricSpace (WassersteinSpace X) := m
    ∀ {x y : X} (p : GeodesicSegment x y),
      ∃ q : GeodesicSegment (WassersteinSpace.dirac x) (WassersteinSpace.dirac y),
        ∀ t : I, q.val t = WassersteinSpace.dirac (p.val t) := by
  let _ : MetricSpace (WassersteinSpace X) := m
  intro x y p
  have h := isometry_dirac_of_dist_eq_w2 m hm
  exact ⟨LinearAlgebraicGroups.Geometry.GeodesicSegment.mapIsometry h p,
    SegmentLaws.mapIsometry_apply h p⟩

end Geo05
