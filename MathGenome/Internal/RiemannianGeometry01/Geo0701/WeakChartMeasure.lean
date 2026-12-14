import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakChartMeasure
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GreenDivergenceCore

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentBundleData
open SmoothManifolds.BundleOperationsData SmoothManifolds.MetricVolumeData P202.MetricData
open Geo0701.WeakLaplacianSpec
open scoped ENNReal

set_option maxHeartbeats 1000000

namespace Geo0701.WeakChartMeasure

noncomputable section

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩

private theorem map_withDensity_embedding {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) (μ : Measure X) (w : Y → ℝ≥0∞) :
    Measure.map e (μ.withDensity (w ∘ e)) = (Measure.map e μ).withDensity w := by
  ext s hs
  rw [he.map_apply, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
    he.restrict_map, he.lintegral_map]
  rfl

private theorem chartDensity_continuousOn (g : RiemannianMetric S) (c : TangentIndex S) :
    ContinuousOn (chartDensity g c) (chart c).target := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hw := (P202.Geometry.RiemannianVolume.density_properties g).2.2.1
    (tangentStructure S).fiberCoordinates c.val c.property
  convert hw.comp (chart c).toHomeomorphSourceTarget.symm.continuous using 1
  funext x
  exact (P202.Geometry.GreenDivergenceCore.LocalAnalytic.densityCoefficient_rho g c
    ((chart c).symm x.val) ((chart c).map_target x.property)).symm

private theorem chartDensity_positive (g : RiemannianMetric S) (c : TangentIndex S)
    {x : P201Specs.Space n} (hx : x ∈ (chart c).target) : 0 < chartDensity g c x := by
  have hp : (chart c).symm x ∈ (P202.ConnectionData.tangentBundle S).baseSet c := by
    rw [(tangentRealization S).baseSet]
    exact (chart c).map_target hx
  exact P202.Geometry.ScalarCalculus.rho_positive g c ⟨_, hp⟩

private theorem map_full_chart (g : RiemannianMetric S) (c : TangentIndex S) :
    Measure.map (chart c) ((P202.CutNullData.volume g).restrict (chart c).source) =
      (volume.restrict (chart c).target).withDensity
        (fun x => ENNReal.ofReal (chartDensity g c x)) := by
  let μ := P202.CutNullData.volume g
  let : μ.Regular := (P202.Geometry.PolarVolumeIntegration.volume_properties g).1
  let i : (chart c).source → M := Subtype.val
  let e : (chart c).source → P201Specs.Space n := fun p => chart c p.val
  let e₀ : (chart c).source → Euclidean n := fun p => (c.val p.val).val
  let L : (Fin n → ℝ) ≃ᵐ P201Specs.Space n := MeasurableEquiv.toLp 2 _
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe (chart c).open_source.measurableSet
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtype_coe (chart c).open_target.measurableSet).comp
      (chart c).toHomeomorphSourceTarget.measurableEmbedding
  have hrange : range e = (chart c).target := by
    rw [← (chart c).image_source_eq_target]
    ext x
    exact ⟨fun ⟨p, hp⟩ => ⟨p.val, p.property, hp⟩,
      fun ⟨p, hp, heq⟩ => ⟨⟨p, hp⟩, heq⟩⟩
  have hcomap : (volume.comap e₀ : Measure (chart c).source) = volume.comap e := by
    have hL : Measure.map L volume = volume := (PiLp.volume_preserving_toLp (Fin n)).map_eq
    have he₀ : MeasurableEmbedding e₀ := L.symm.measurableEmbedding.comp he
    ext s hs
    rw [he₀.comap_apply, he.comap_apply, ← hL, L.measurableEmbedding.map_apply]
    congr 1
    rw [← L.injective.preimage_image (e₀ '' s), image_image]
    rfl
  have hlocal := P202.Geometry.PolarVolumeDensity.riemannianMeasure_chart_comap g μ
    (P202.Geometry.PolarVolumeIntegration.volume_properties g).2.2
    (tangentStructure S).fiberCoordinates c.val c.property
  change μ.comap i = (volume.comap e₀).withDensity _ at hlocal
  rw [hcomap] at hlocal
  have hweight :
      (fun p : (chart c).source => ENNReal.ofReal (densityCoefficient
        (tangentStructure S).fiberCoordinates c.val c.property p (P202.VolumeData.density g p.val))) =
      (fun x => ENNReal.ofReal (chartDensity g c x)) ∘ e := by
    funext p
    apply congrArg ENNReal.ofReal
    calc
      _ = P202.ScalarData.rho g c p.val :=
        P202.Geometry.GreenDivergenceCore.LocalAnalytic.densityCoefficient_rho g c p.val p.property
      _ = P202.ScalarData.rho g c ((chart c).symm (chart c p.val)) :=
        congrArg (P202.ScalarData.rho g c) ((chart c).left_inv p.property).symm
  have hlocal' : μ.comap i = (volume.comap e).withDensity
      ((fun x => ENNReal.ofReal (chartDensity g c x)) ∘ e) :=
    hlocal.trans (congrArg ((volume.comap e).withDensity) hweight)
  change Measure.map (chart c) (μ.restrict (chart c).source) = _
  have hiMap : Measure.map i (μ.comap i) = μ.restrict (chart c).source := by
    simpa only [i, Subtype.range_coe] using hi.map_comap μ
  have hcMeas : AEMeasurable (chart c) (Measure.map i (μ.comap i)) := by
    rw [hiMap]
    exact aemeasurable_restrict_of_measurable_subtype (chart c).open_source.measurableSet he.measurable
  calc
    Measure.map (chart c) (μ.restrict (chart c).source) =
        Measure.map (chart c) (Measure.map i (μ.comap i)) :=
      congrArg (Measure.map (chart c)) hiMap.symm
    _ = Measure.map e (μ.comap i) :=
      AEMeasurable.map_map_of_aemeasurable hcMeas hi.measurable.aemeasurable
    _ = Measure.map e ((volume.comap e).withDensity
        ((fun x => ENNReal.ofReal (chartDensity g c x)) ∘ e)) :=
      congrArg (Measure.map e) hlocal'
    _ = _ := by rw [map_withDensity_embedding he, he.map_comap, hrange]

/-- The pushforward of the restricted Riemannian volume is the Euclidean
measure weighted by the metric density on the coordinate domain. -/
theorem map_volume : WeakChartMeasureSpec.map_volumeType.{u} := by
  intro n M _ S g c U
  let W : Set (P201Specs.Space n) := (chartDomain c U : Set (P201Specs.Space n))
  have hW : MeasurableSet W := (chartDomain c U).isOpen.measurableSet
  have hpre : (chart c) ⁻¹' W ∩ (chart c).source = (chart c).source ∩ (U : Set M) := by
    ext p
    constructor
    · rintro ⟨hp, hs⟩
      refine ⟨hs, ?_⟩
      have hU : (chart c).symm (chart c p) ∈ (U : Set M) := hp.2
      rwa [(chart c).left_inv hs] at hU
    · rintro ⟨hs, hp⟩
      refine ⟨⟨(chart c).map_source hs, ?_⟩, hs⟩
      change (chart c).symm (chart c p) ∈ (U : Set M)
      rwa [(chart c).left_inv hs]
  have hmeas : AEMeasurable (chart c)
      ((P202.CutNullData.volume g).restrict (chart c).source) :=
    aemeasurable_restrict_of_measurable_subtype (chart c).open_source.measurableSet
      ((chart c).continuousOn.domRestrict.measurable)
  change Measure.map (chart c) ((P202.CutNullData.volume g).restrict
    ((chart c).source ∩ (U : Set M))) = _
  have hmap := Measure.restrict_map_of_aemeasurable hmeas hW
  rw [Measure.restrict_restrict' (chart c).open_source.measurableSet, hpre, map_full_chart,
    restrict_withDensity hW, Measure.restrict_restrict hW,
    inter_eq_left.mpr (show W ⊆ (chart c).target from inter_subset_left)] at hmap
  exact hmap.symm

private abbrev sourceMeasure (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M) :=
  (P202.CutNullData.volume g).restrict ((chart c).source ∩ (U : Set M))

private abbrev coordinateMeasure (c : TangentIndex S) (U : Opens M) :=
  (P201Specs.spatialMeasure n).restrict (chartDomain c U)

private abbrev weight (g : RiemannianMetric S) (c : TangentIndex S) (x : P201Specs.Space n) :=
  ENNReal.ofReal (chartDensity g c x)

private theorem chart_measures (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M) :
    let μ := sourceMeasure g c U
    let ν := (coordinateMeasure c U).withDensity (weight g c)
    AEMeasurable (chart c) μ ∧ AEMeasurable (chart c).symm ν ∧
      Measure.map (chart c) μ = ν ∧ Measure.map (chart c).symm ν = μ := by
  dsimp only
  have hsource : MeasurableSet ((chart c).source ∩ (U : Set M)) :=
    (chart c).open_source.measurableSet.inter U.isOpen.measurableSet
  have hΩ : MeasurableSet (chartDomain c U : Set (P201Specs.Space n)) :=
    (chartDomain c U).isOpen.measurableSet
  have hf : AEMeasurable (chart c) (sourceMeasure g c U) :=
    aemeasurable_restrict_of_measurable_subtype hsource
      ((chart c).continuousOn.mono inter_subset_left).domRestrict.measurable
  have hb : AEMeasurable (chart c).symm ((coordinateMeasure c U).withDensity (weight g c)) :=
    (aemeasurable_restrict_of_measurable_subtype hΩ
      ((chart c).symm.continuousOn.mono inter_subset_left).domRestrict.measurable).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hmap : Measure.map (chart c) (sourceMeasure g c U) =
      (coordinateMeasure c U).withDensity (weight g c) := map_volume g c U
  refine ⟨hf, hb, hmap, ?_⟩
  have hb' := hb
  rw [← hmap] at hb' ⊢
  rw [AEMeasurable.map_map_of_aemeasurable hb' hf]
  have hinv : (chart c).symm ∘ (chart c : M → P201Specs.Space n) =ᵐ[sourceMeasure g c U] id :=
    (ae_restrict_mem hsource).mono fun p hp => (chart c).left_inv hp.1
  rw [Measure.map_congr hinv, Measure.map_id]

private theorem weight_aemeasurable (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M) :
    AEMeasurable (weight g c) (coordinateMeasure c U) :=
  (aemeasurable_restrict_of_measurable_subtype (chartDomain c U).isOpen.measurableSet
    ((chartDensity_continuousOn g c).mono inter_subset_left).domRestrict.measurable).ennreal_ofReal

private theorem weight_positive_ae (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M) :
    ∀ᵐ x ∂coordinateMeasure c U, 0 < chartDensity g c x :=
  (ae_restrict_mem (chartDomain c U).isOpen.measurableSet).mono
    fun _ hx => chartDensity_positive g c hx.1

/-- Almost-everywhere statements transport across the chart using ordinary
Lebesgue measure on its coordinate domain. -/
theorem ae_chart_iff : WeakChartMeasureSpec.ae_chart_iffType.{u} := by
  intro n M _ S g c U P
  obtain ⟨hf, hb, hmap, hinv⟩ := chart_measures g c U
  have hforward : Filter.Tendsto (chart c) (ae (sourceMeasure g c U)) (ae (coordinateMeasure c U)) :=
    (Measure.tendsto_ae_map hf).mono_right (hmap.symm ▸ (withDensity_absolutelyContinuous _ _).ae_le)
  have hback : Filter.Tendsto (chart c).symm
      (ae ((coordinateMeasure c U).withDensity (weight g c))) (ae (sourceMeasure g c U)) :=
    hinv ▸ Measure.tendsto_ae_map hb
  change (∀ᵐ p ∂sourceMeasure g c U, P p) ↔
    ∀ᵐ x ∂coordinateMeasure c U, P ((chart c).symm x)
  constructor
  · intro h
    have hac := withDensity_absolutelyContinuous' (weight_aemeasurable g c U)
      ((weight_positive_ae g c U).mono fun x hx => ne_of_gt (ENNReal.ofReal_pos.mpr hx))
    exact hac.ae_le (hback h)
  · intro h
    filter_upwards [hforward h, ae_restrict_mem
      ((chart c).open_source.measurableSet.inter U.isOpen.measurableSet)] with p hp hs
    change P ((chart c).symm (chart c p)) at hp
    rwa [(chart c).left_inv hs.1] at hp

/-- Integrability on the manifold is equivalent to integrability after
multiplication by the metric density in coordinates. -/
theorem integrableOn_chart_iff : WeakChartMeasureSpec.integrableOn_chart_iffType.{u} := by
  intro n M _ S g c U f
  obtain ⟨hf, hb, hmap, hinv⟩ := chart_measures g c U
  let F : P201Specs.Space n → ℝ := f ∘ (chart c).symm
  let ν := coordinateMeasure c U
  have hfinite : ∀ᵐ x ∂ν, (weight g c) x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hweighted : Integrable F (ν.withDensity (weight g c)) ↔
      Integrable (fun x => chartDensity g c x * F x) ν := by
    rw [integrable_withDensity_iff_integrable_smul₀' (weight_aemeasurable g c U) hfinite]
    apply integrable_congr
    filter_upwards [weight_positive_ae g c U] with x hx
    simp [ENNReal.toReal_ofReal hx.le, smul_eq_mul]
  change Integrable f (sourceMeasure g c U) ↔ Integrable (fun x => chartDensity g c x * F x) ν
  rw [← hweighted]
  constructor
  · intro h
    rw [← hinv] at h
    exact h.comp_aemeasurable hb
  · intro h
    rw [← hmap] at h
    have hcomp := h.comp_aemeasurable hf
    apply hcomp.congr
    filter_upwards [ae_restrict_mem
      ((chart c).open_source.measurableSet.inter U.isOpen.measurableSet)] with p hp
    exact congrArg f ((chart c).left_inv hp.1)

/-- The chart formula applies to integrable scalar functions, including
functions given by almost-everywhere measurable representatives. -/
theorem integral_chart : WeakChartMeasureSpec.integral_chartType.{u} := by
  intro n M _ S g c U f h
  obtain ⟨_, hb, _, hinv⟩ := chart_measures g c U
  let ν := coordinateMeasure c U
  have hfinite : ∀ᵐ x ∂ν, (weight g c) x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  change Integrable f (sourceMeasure g c U) at h
  change (∫ p, f p ∂sourceMeasure g c U) =
    ∫ x, chartDensity g c x * f ((chart c).symm x) ∂ν
  rw [← hinv] at h ⊢
  rw [integral_map hb h.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ (weight_aemeasurable g c U) hfinite]
  apply integral_congr_ae
  filter_upwards [weight_positive_ae g c U] with x hx
  simp [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

end

end Geo0701.WeakChartMeasure
