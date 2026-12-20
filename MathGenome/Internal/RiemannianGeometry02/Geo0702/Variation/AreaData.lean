import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.VolumeFirstVariation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

noncomputable section
open scoped Classical Topology CompactlySupported
open Filter

namespace Geo0702.Variation.AreaData

open SmoothManifolds (ModelKind manifoldContDiffAt_comp)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.FrameData SmoothManifolds.MapData
  SmoothManifolds.BundleOperationsData SmoothManifolds.SectionExtensionData
  SmoothManifolds.DensityIntegrationData
open P202.MetricData P202.ConnectionData P202.VolumeVariationData P202.ScalarData
open P202.CurvatureData
open P202.RicciData (ricci)
open P202.Geometry
open Specs.Geo0702.Immersion.ImmersionData (Geometry normalSpace ambientBundle)
open Specs.Geo0702.Variation.AreaData
  (SliceMetricsInduced AreaDensityDifferenceCompact IndexIntegrandCompact)

abbrev SupportedVariation := @Specs.Geo0702.Variation.AreaData.SupportedVariation
abbrev sliceMetric := @Specs.Geo0702.Variation.AreaData.sliceMetric
abbrev affectedArea := @Specs.Geo0702.Variation.AreaData.affectedArea
abbrev UnitNormal := @Specs.Geo0702.Variation.AreaData.UnitNormal
abbrev ambientNormal := @Specs.Geo0702.Variation.AreaData.ambientNormal
abbrev NormalTest := @Specs.Geo0702.Variation.AreaData.NormalTest
abbrev HasNormalVelocity := @Specs.Geo0702.Variation.AreaData.HasNormalVelocity
abbrev shapeOperator := @Specs.Geo0702.Variation.AreaData.shapeOperator
abbrev shapeNormSq := @Specs.Geo0702.Variation.AreaData.shapeNormSq
abbrev ambientCurvature := @Specs.Geo0702.Variation.AreaData.ambientCurvature
abbrev normalRicci := @Specs.Geo0702.Variation.AreaData.normalRicci
abbrev indexIntegrand := @Specs.Geo0702.Variation.AreaData.indexIntegrand
abbrev indexForm := @Specs.Geo0702.Variation.AreaData.indexForm
abbrev IsNormallyStable := @Specs.Geo0702.Variation.AreaData.IsNormallyStable
abbrev IsNormallyUnstable := @Specs.Geo0702.Variation.AreaData.IsNormallyUnstable

universe u

theorem sliceMetrics_induced : SliceMetricsInduced.{u} := by
  intro n a b M N _ _ S T F V h s hs p v w
  simp only [Specs.Geo0702.Variation.AreaData.sliceMetric, dite_eq_left hs,
    SmoothMetrics.pullbackMetric_pairing]

theorem areaDensityDifference_compact : AreaDensityDifferenceCompact.{u} := by
  intro n a b M N _ _ S T F V h
  apply P202.Geometry.VolumeFirstVariation.density_difference_compact
    V.variation h (sliceMetric V h) (sliceMetrics_induced V h)
  obtain ⟨K, hK, _, hfixed⟩ := V.fixed
  refine ⟨K, hK, ?_⟩
  filter_upwards [V.variation.open_domain.mem_nhds V.variation.zero_mem] with s hs
  exact ⟨hs, fun p hp => (hfixed s hs p hp).trans (congrFun V.initial p).symm⟩

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N} {i : SmoothImmersion S T F}
  {g : RiemannianMetric S} {h : RiemannianMetric T}
  {G : Geometry i g h}

/-- The metric at time zero agrees with the induced metric of the initial immersion. -/
theorem sliceMetric_initial (V : SupportedVariation S T F) (G : Geometry i g h) :
    sliceMetric V h 0 = g := by
  suffices hform : (sliceMetric V h 0).form = g.form by
    cases h₁ : sliceMetric V h 0
    cases g
    simp only [h₁] at hform
    cases hform
    rfl
  funext p
  ext v w
  change pairing (sliceMetric V h 0) p v w = pairing g p v w
  rw [sliceMetrics_induced V h 0 V.variation.zero_mem p v w, ← G.isometric p v w]
  exact P202.Geometry.VolumeFirstVariation.pullback_pairing_congr i.smooth h _ _
    ((initialImmersion V.variation).isDifferential p) (i.isDifferential p)
    (Filter.Eventually.of_forall (congrFun V.initial)) v w

/-- Every compact representative of the signed density difference gives the
same affected area. Such representatives exist near zero. -/
theorem affectedArea_eq_densityIntegral (V : SupportedVariation S T F)
    (h : RiemannianMetric T) (s : ℝ) (ρ : CompactDensity S)
    (hρ : ρ.field = fun p => P202.VolumeData.density (sliceMetric V h s) p -
      P202.VolumeData.density (sliceMetric V h 0) p) :
    affectedArea V h s = P202.VolumeData.densityIntegral S ρ := by
  let H : ∃ δ : CompactDensity S,
      δ.field = fun p => P202.VolumeData.density (sliceMetric V h s) p -
        P202.VolumeData.density (sliceMetric V h 0) p := ⟨ρ, hρ⟩
  have he : H.choose = ρ :=
    SmoothManifolds.DensityIntegralResults.compactDensity_ext (H.choose_spec.trans hρ.symm)
  change localVolumeChange (sliceMetric V h) s = _
  unfold localVolumeChange
  rw [dite_eq_left H, he]

theorem ambientCurvature_represents (G : Geometry i g h) :
    RepresentsCurvature G.ambientLeviCivita (ambientCurvature G) :=
  Classical.choose_spec (P202.Geometry.CurvatureAlgebra.tensor_exists_unique
    G.ambientLeviCivita).exists

/-- The inclusion into the pullback and its canonical map into the ambient
tangent bundle exhibit the smooth normal as a smooth vector along F. -/
theorem ambientNormal_smooth (ν : UnitNormal G) :
    IsSmoothMap S (tangentBundle T).totalManifold
      (fun p => (⟨F p, ambientNormal ν p⟩ :
        Bundle.TotalSpace (Euclidean (n + 1)) (TangentSpace T))) := by
  let P := ambientBundle i
  let _ := P.space.topology
  let W := normalSpace i G.ambientMetric G.splitting
  let _ := W.topology
  intro p
  have hp := manifoldContDiffAt_comp W.bundle.totalManifold.smoothStructure.property.1.1
    (ν.section_.property p) (G.splitting.orthogonal.right_inclusion ⟨p, ν.section_.val p⟩)
  exact manifoldContDiffAt_comp P.space.bundle.totalManifold.smoothStructure.property.1.1
    hp (P.canonical_smooth ⟨p, ambientNormal ν p⟩)

theorem shapeNormSq_smooth (ν : UnitNormal G) :
    VectorSmooth S.smoothStructure.val (shapeNormSq ν) := by
  let _ := (normalSpace i G.ambientMetric G.splitting).topology
  apply P202.Geometry.VolumeFirstVariation.metricTrace_smooth
  intro X Y p
  exact SmoothMetrics.metric_pairing_smoothAt S (tangentBundle S) g id
    (fun q => shapeOperator ν q (X.val q)) (fun q => shapeOperator ν q (Y.val q)) p
    (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1 p)
    (G.shape_smooth ν.section_ X p) (G.shape_smooth ν.section_ Y p)

theorem normalRicci_smooth (ν : UnitNormal G) :
    VectorSmooth S.smoothStructure.val (normalRicci ν) := by
  intro p
  let B := tangentBundle T
  obtain ⟨c, hc⟩ := B.covers (F p)
  let e := SmoothManifolds.ConstantRankBundles.trivializationFrame B c
  obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.local_frame_representative B e ⟨F p, hc⟩
  let coeff : M → Euclidean (n + 1) :=
    fun q => ((B.trivialization c) ⟨F q, ambientNormal ν q⟩).2
  have hcoeff : VectorSmoothAt S.smoothStructure.val coeff p :=
    (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B c
      ⟨F p, ambientNormal ν p⟩ hc).comp
      (g := fun q => (⟨F q, ambientNormal ν q⟩ :
        Bundle.TotalSpace (Euclidean (n + 1)) (TangentSpace T)))
      B.totalManifold.smoothStructure.property.1.1 (ambientNormal_smooth ν p)
  let entry (j k : Fin (n + 1)) (q : N) :=
    ricci (ambientCurvature G) q ((X j).val q) ((X k).val q)
  have hentry (j k : Fin (n + 1)) :
      VectorSmoothAt S.smoothStructure.val (fun q => entry j k (F q)) p := by
    have he := P202.Geometry.RicciScalarBianchi.ricci_smooth (ambientCurvature G) (X j) (X k)
    have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff T _).mp he (F p)
    have hv : VectorSmoothAt T.smoothStructure.val (entry j k) (F p) :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs
    exact hv.comp T.smoothStructure.property.1.1 (i.smooth p)
  have hsum : VectorSmoothAt S.smoothStructure.val
      (fun q => ∑ j : Fin (n + 1), ∑ k : Fin (n + 1),
        coeff q j * (coeff q k * entry j k (F q))) p := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro k
    have hj := hcoeff.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff
    have hk := hcoeff.postcomp (ContinuousLinearMap.proj (R := ℝ) k).contDiff
    exact (hj.prod ((hk.prod (hentry j k)).postcomp
      (contDiff_fst.mul contDiff_snd))).postcomp (contDiff_fst.mul contDiff_snd)
  apply hsum.congr
  have ho : IsOpen (B.baseSet c) :=
    B.trivialization_baseSet c ▸ (B.trivialization c).open_baseSet
  filter_upwards [(i.smooth p).1.preimage_mem_nhds (ho.mem_nhds hc),
    (i.smooth p).1.preimage_mem_nhds (Filter.eventually_all.mpr hX)] with q hq hXq
  have hframe (j : Fin (n + 1)) :
      (X j).val (F q) = (B.fiberCoordinates c (F q) hq).symm (Pi.single j 1) := by
    calc
      _ = SmoothManifolds.SectionExtension.totalSection (e.section_ j) (F q) := hXq j
      _ = e.section_ j ⟨F q, hq⟩ :=
        SmoothManifolds.SectionExtension.totalSection_of_mem (e.section_ j) (F q) hq
      _ = _ := by
        rw [P202.Geometry.LeviCivita.trivializationFrame_section c j ⟨F q, hq⟩,
          SmoothVectorBundle.fiberCoordinates_symm_apply]
        rfl
  rw [normalRicci, Specs.Geo0702.Variation.AreaData.normalRicci,
    SmoothMetrics.bilinear_coordinates (B.fiberCoordinates c (F q) hq)]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [entry, hframe j, hframe k]
  rfl

private theorem gradient_eq_zero_of_notMem_tsupport (f : NormalTest S) (p : M)
    (hp : p ∉ tsupport f.val.val) : (gradient g f.val).val p = 0 := by
  have hzero : f.val.val =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hp
  apply (musical g p).injective
  apply LinearMap.ext
  intro v
  rw [P202.Geometry.ScalarCalculus.musical_apply, P202.Geometry.ScalarCalculus.gradient_pairing,
    map_zero, LinearMap.zero_apply]
  let z : GlobalSmooth S := algebraMap ℝ (GlobalSmooth S) 0
  have hz : z.val =ᶠ[𝓝 p] f.val.val := hzero.symm
  rw [P202.Geometry.ConnectionForms.scalarDerivative_representative f.val.val z p hz]
  change v.val (SmoothManifolds.globalToGerm S p (algebraMap ℝ (GlobalSmooth S) 0)) = 0
  rw [(SmoothManifolds.globalToGerm S p).commutes]
  exact SmoothManifolds.derivation_kills_constants _ v 0

theorem indexIntegrand_compact : IndexIntegrandCompact.{u} := by
  intro n a b M N _ _ S T F i g h G ν f
  have hf : Continuous f.val.val := continuous_iff_continuousAt.mpr (fun p =>
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.val.property p)).1)
  have hgrad : Continuous (fun p => pairing g p ((gradient g f.val).val p)
      ((gradient g f.val).val p)) := continuous_iff_continuousAt.mpr (fun p =>
    (SmoothMetrics.metric_pairing_smoothAt S (tangentBundle S) g id _ _ p
      (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1 p)
      ((gradient g f.val).property p) ((gradient g f.val).property p)).1)
  have hshape : Continuous (shapeNormSq ν) :=
    continuous_iff_continuousAt.mpr (fun p => (shapeNormSq_smooth ν p).1)
  have hRic : Continuous (normalRicci ν) :=
    continuous_iff_continuousAt.mpr (fun p => (normalRicci_smooth ν p).1)
  have hcont : Continuous (indexIntegrand ν f) :=
    hgrad.sub ((hshape.add hRic).mul (hf.pow 2))
  have hzero (p : M) (hp : p ∉ tsupport f.val.val) : indexIntegrand ν f p = 0 := by
    change pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) -
      (shapeNormSq ν p + normalRicci ν p) * (f.val.val p)^2 = 0
    rw [gradient_eq_zero_of_notMem_tsupport f p hp, image_eq_zero_of_notMem_tsupport hp]
    simp
  have hsupport : HasCompactSupport (indexIntegrand ν f) := by
    apply f.property.1.of_isClosed_subset isClosed_closure
    exact closure_minimal (fun p hp => Classical.not_not.mp (mt (hzero p) hp))
      isClosed_closure
  exact ⟨⟨⟨indexIntegrand ν f, hcont⟩, hsupport⟩, rfl⟩

theorem indexForm_eq_integral (ν : UnitNormal G) (f : NormalTest S) (q : C_c(M, ℝ))
    (hq : (q : M → ℝ) = indexIntegrand ν f) :
    indexForm ν f = P202.VolumeData.integral g q := by
  let H : ∃ r : C_c(M, ℝ), (r : M → ℝ) = indexIntegrand ν f := ⟨q, hq⟩
  have he : H.choose = q := by
    ext p
    exact congrFun (H.choose_spec.trans hq.symm) p
  unfold indexForm Specs.Geo0702.Variation.AreaData.indexForm
  rw [dite_eq_left H, he]

end Geo0702.Variation.AreaData
