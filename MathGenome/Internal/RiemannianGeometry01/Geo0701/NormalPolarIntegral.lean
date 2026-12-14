import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.NormalPolarIntegral
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped ENNReal
open Set MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData SmoothManifolds.MetricVolumeData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ExponentialData
  P202.CutTimeData P202.CutCriterionData P202.PolarVolumeData P202.ExponentialJacobiData
open P202.Geometry P202.Geometry.PolarVolumeDensity

open private chartEmbedding_measurableEmbedding from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

namespace Geo0701.NormalPolarIntegral

universe u

private theorem chart_volume_integral
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : ModelChart n .euclidean M)
    (hc : c ∈ S.smoothStructure.val) (U : Set M) (ho : IsOpen U) (hUs : U ⊆ c.source) :
    P202.CutNullData.volume g U =
      ∫⁻ x, chartDensityExtension g (tangentStructure S).fiberCoordinates c hc U x := by
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let μ := P202.CutNullData.volume g
  letI : μ.Regular := (PolarVolumeIntegration.volume_properties g).1
  let K := (tangentStructure S).fiberCoordinates
  let e : c.source → Euclidean n := fun q => (c q.val).val
  let W : c.source → ℝ≥0∞ := fun q =>
    ENNReal.ofReal (densityCoefficient K c hc q (P202.VolumeData.density g q.val))
  let A : Set c.source := Subtype.val ⁻¹' U
  have he : MeasurableEmbedding e := chartEmbedding_measurableEmbedding c
  have hW : Measurable W :=
    ((RiemannianVolume.density_properties g).2.2.1 K c hc).measurable.ennreal_ofReal
  have hA : MeasurableSet A := measurable_subtype_coe ho.measurableSet
  have hchart : μ.comap (Subtype.val : c.source → M) = (volume.comap e).withDensity W :=
    riemannianMeasure_chart_comap g μ (PolarVolumeIntegration.volume_properties g).2.2 K c hc
  have hAE : (Subtype.val : c.source → M) '' A = U := by
    change Subtype.val '' (Subtype.val ⁻¹' U : Set c.source) = U
    rw [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hUs]
  calc
    μ U = (μ.comap (Subtype.val : c.source → M)) A := by
      rw [(MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply, hAE]
    _ = (Measure.map e ((volume.comap e).withDensity (A.indicator W))) univ := by
      rw [Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ,
        hchart, withDensity_indicator hA, ← restrict_withDensity hA, Measure.restrict_apply_univ]
    _ = _ := by
      rw [map_comap_withDensity_extend volume e he (A.indicator W) (hW.indicator hA),
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rfl

theorem volume_exp_ball : Specs.Geo0701.NormalPolarIntegral.volume_exp_ballType.{u} := by
  intro n M _ _ S g hn C F hF p E hE r c hc ρ _ hρr
  -- Express the smaller exponential image as an open part of the chart source.
  let U : Set M := c.source ∩ (fun q : M => (c q).val) ⁻¹'
    {x | tangentNorm g p (E.symm x) < ρ}
  have hUs : U ⊆ c.source := inter_subset_left
  have hU : IsOpen U :=
    (continuous_subtype_val.comp_continuousOn c.continuousOn).isOpen_inter_preimage
      c.open_source
      (isOpen_lt (ExponentialNormalCoordinates.orthonormal_norm_continuous g p E hE)
        continuous_const)
  have hinv (w : TangentSpace S p) (hw : tangentNorm g p w < r) :
      (⟨p, w⟩ : Phase S) ∈ exponentialDomain F ∧ IsExponentialInverseAt F p w E c := by
    let x : ModelSpace n .euclidean := ⟨E w, mem_univ _⟩
    have hx : tangentNorm g p (E.symm x.val) < r := by
      simpa only [x, E.symm_apply_apply] using hw
    have hxt : x ∈ c.target := by rw [hc.2.2.2.2.1]; exact hx
    obtain ⟨hdom, heq⟩ := hc.2.2.2.2.2 x hx
    have he : fiberExponential F p w = c.symm x := by
      simpa only [x, E.symm_apply_apply] using heq
    refine ⟨by simpa only [x, E.symm_apply_apply] using hdom,
      hc.2.1, he.symm ▸ c.map_target hxt, ?_, ?_⟩
    · rw [he, c.right_inv hxt]
    · intro y hy
      rw [hc.2.2.2.2.1] at hy
      exact (hc.2.2.2.2.2 y hy).2
  have hImage : fiberExponential F p '' {w | tangentNorm g p w < ρ} = U := by
    ext q
    constructor
    · rintro ⟨w, hw, rfl⟩
      change tangentNorm g p w < ρ at hw
      have hi := (hinv w (lt_trans hw hρr)).2
      refine ⟨hi.2.1, ?_⟩
      change tangentNorm g p (E.symm (c (fiberExponential F p w)).val) < ρ
      simpa only [hi.2.2.1, E.symm_apply_apply] using hw
    · rintro ⟨hq, hsmall⟩
      change tangentNorm g p (E.symm (c q).val) < ρ at hsmall
      exact ⟨E.symm (c q).val, hsmall,
        ((hc.2.2.2.2.2 (c q) (hsmall.trans hρr)).2).trans (c.left_inv hq)⟩
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI := sphere_finite g p
  let K := (tangentStructure S).fiberCoordinates
  let H := chartDensityExtension g K c hc.2.1 U
  have hH : Measurable H := chartDensityExtension_measurable g K c hc.2.1 U hU.measurableSet
  let P : ℝ × UnitDirection g p → Euclidean n := fun tv => tv.1 • E tv.2.val
  have hP : Measurable P :=
    (continuous_fst.smul ((sphere_coordinates_embedding g p E).continuous.comp
      continuous_snd)).measurable
  let T : Set (ℝ × UnitDirection g p) := Ioi 0 ×ˢ univ
  let A : Set (ℝ × UnitDirection g p) := Ioo 0 ρ ×ˢ univ
  have hT : MeasurableSet T := measurableSet_Ioi.prod MeasurableSet.univ
  have hA : MeasurableSet A := measurableSet_Ioo.prod MeasurableSet.univ
  let W : ℝ × UnitDirection g p → ℝ≥0∞ :=
    T.indicator (fun tv => ENNReal.ofReal (tv.1 ^ (n - 1)))
  have hW : Measurable W :=
    ((measurable_fst.pow_const (n - 1)).ennreal_ofReal).indicator hT
  let G : ℝ × UnitDirection g p → ℝ≥0∞ := fun tv => W tv * H (P tv)
  have hG : Measurable G := hW.mul (hH.comp hP)
  let J : ℝ × UnitDirection g p → ℝ≥0∞ := fun tv => ENNReal.ofReal (P202.PolarVolumeData.radialDensity g F p tv)
  have hV := fiberVolume_orthonormal g p E hE
  have hmap : Measure.map P ((volume.prod (P202.PolarVolumeData.sphereMeasure g p)).withDensity W) = volume := by
    simpa only [hV, ENNReal.ofReal_one, one_smul] using
      polar_coordinate_map_indicator g (by omega : 0 < n) p E
  have hnorm (tv : ℝ × UnitDirection g p) (ht : 0 < tv.1) :
      tangentNorm g p (tv.1 • tv.2.val) = tv.1 := by
    rw [SmoothMetrics.tangentNorm_smul, abs_of_pos ht, tv.2.property, mul_one]
  -- Inside the radial interval, the chart coefficient gives the metric Jacobian.
  have hGJ (tv) (htv : tv ∈ A) : G tv = J tv := by
    let w : TangentSpace S p := tv.1 • tv.2.val
    let q : M := fiberExponential F p w
    have ht : 0 < tv.1 := htv.1.1
    have hw : tangentNorm g p w < ρ := (hnorm tv ht).trans_lt htv.1.2
    obtain ⟨hd, hi⟩ := hinv w (hw.trans hρr)
    have hq : q ∈ U := hImage.subset ⟨w, hw, rfl⟩
    have hPq : P tv = (c q).val := (E.map_smul _ _).symm.trans hi.2.2.1.symm
    let B := densityCoefficient K c hc.2.1 ⟨q, hi.2.1⟩ (P202.VolumeData.density g q)
    have hjac := exponentialInverse_jacobian g C F hF p w hd E c hi
    have hJ : exponentialJacobian g F p w (selectedCoordinates S p) = B :=
      (exponentialJacobian_independent g F p w (selectedCoordinates S p) E).trans
        (by simpa only [hV, div_one] using hjac)
    have hHq : H (P tv) = ENNReal.ofReal B := calc
      H (P tv) = H (c q).val := congrArg H hPq
      _ = (Subtype.val ⁻¹' U).indicator
          (fun a : c.source => ENNReal.ofReal
            (densityCoefficient K c hc.2.1 a (P202.VolumeData.density g a.val))) ⟨q, hi.2.1⟩ :=
        chartDensityExtension_apply g K c hc.2.1 U q hi.2.1
      _ = ENNReal.ofReal B := indicator_of_mem
        (show (⟨q, hi.2.1⟩ : c.source) ∈ Subtype.val ⁻¹' U from hq) _
    have hWtv : W tv = ENNReal.ofReal (tv.1 ^ (n - 1)) :=
      indicator_of_mem (show tv ∈ T from ⟨ht, mem_univ _⟩) _
    calc
      G tv = ENNReal.ofReal (tv.1 ^ (n - 1)) * ENNReal.ofReal B :=
        congrArg₂ (· * ·) hWtv hHq
      _ = ENNReal.ofReal (tv.1 ^ (n - 1) * B) := (ENNReal.ofReal_mul (pow_nonneg ht.le _)).symm
      _ = J tv := congrArg (fun a : ℝ => ENNReal.ofReal (tv.1 ^ (n - 1) * a)) hJ.symm
  -- Outside that interval, the extended density and positive-radius weight vanish as needed.
  have hGzero (tv) (htv : tv ∉ A) : G tv = 0 := by
    by_cases ht : 0 < tv.1
    · have hx : P tv ∉ (fun q : M => (c q).val) '' U := by
        rintro ⟨q, hq, he⟩
        have hq' : tangentNorm g p (E.symm (c q).val) < ρ := hq.2
        have hw : E.symm (c q).val = tv.1 • tv.2.val := by
          change (c q).val = P tv at he
          rw [he]
          simp only [P, map_smul, E.symm_apply_apply]
        rw [hw, hnorm tv ht] at hq'
        exact htv ⟨⟨ht, hq'⟩, mem_univ _⟩
      change W tv * H (P tv) = 0
      rw [show H (P tv) = 0 from chartDensityExtension_zero_off_image g K c hc.2.1 U _ hx,
        mul_zero]
    · change W tv * H (P tv) = 0
      rw [show W tv = 0 from indicator_of_notMem (fun h : tv ∈ T => ht h.1) _, zero_mul]
  change P202.CutNullData.volume g (fiberExponential F p '' _) =
    ∫⁻ t in Ioo 0 ρ, ∫⁻ v, J (t, v) ∂P202.PolarVolumeData.sphereMeasure g p
  calc
    _ = ∫⁻ x, H x := by
      rw [hImage]
      exact chart_volume_integral g c hc.2.1 U hU hUs
    _ = ∫⁻ tv, G tv ∂volume.prod (P202.PolarVolumeData.sphereMeasure g p) := by
      rw [← hmap, lintegral_map hH hP]
      exact lintegral_withDensity_eq_lintegral_mul _ hW (hH.comp hP)
    _ = ∫⁻ tv in A, G tv ∂volume.prod (P202.PolarVolumeData.sphereMeasure g p) := by
      rw [← lintegral_indicator hA]
      apply lintegral_congr
      intro tv
      by_cases ht : tv ∈ A
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hGzero tv ht]
    _ = ∫⁻ t in Ioo 0 ρ, ∫⁻ v, G (t, v) ∂P202.PolarVolumeData.sphereMeasure g p := by
      change ∫⁻ tv in Ioo 0 ρ ×ˢ (univ : Set (UnitDirection g p)), G tv
        ∂volume.prod (P202.PolarVolumeData.sphereMeasure g p) = _
      rw [← Measure.restrict_prod_eq_prod_univ]
      exact lintegral_prod _ hG.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply lintegral_congr
      intro v
      exact hGJ (t, v) ⟨ht, mem_univ _⟩

end Geo0701.NormalPolarIntegral
