import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Qcweak
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Batteries.Tactic.OpenPrivate

open Complex Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace YeChenII.Qcweak

open DiskSpec QcSpec CoefficientSpec QcweakSpec

abbrev weakDifferential := QcweakSpec.weakDifferential
abbrev SmoothPlaneCoordinate := QcweakSpec.SmoothPlaneCoordinate
abbrev ConformalPlaneCoordinate := QcweakSpec.ConformalPlaneCoordinate
abbrev sourcePartial := QcweakSpec.sourcePartial
abbrev targetPartial := QcweakSpec.targetPartial
abbrev planeJacobian := QcweakSpec.planeJacobian

private theorem differential_apply (dx dy v : ℂ) :
    weakDifferential dx dy v = v.re • dx + v.im • dy := rfl

private theorem differential_columns (L : ℂ →L[ℝ] ℂ) :
    weakDifferential (L 1) (L I) = L := by
  ext1 v
  rw [differential_apply, ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

private theorem column_det (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L I).im - (L I).re * (L 1).im := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]

theorem jacobian_eq_det : jacobian_eq_det_type := by
  intro T z
  unfold QcweakSpec.planeJacobian planeDz planeDbar planePartial
  rw [column_det]
  simp only [wirtingerZ, wirtingerBar, Complex.sq_norm, Complex.normSq_apply,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im]
  ring

private theorem smooth_symm {T : OpenPartialHomeomorph ℂ ℂ} (hT : SmoothPlaneCoordinate T) :
    SmoothPlaneCoordinate T.symm := ⟨hT.2, hT.1⟩

private theorem conformal_smooth {T : OpenPartialHomeomorph ℂ ℂ} (hT : ConformalPlaneCoordinate T) :
    SmoothPlaneCoordinate T :=
  ⟨(hT.1.contDiffOn T.open_source).restrict_scalars ℝ,
    (hT.2.contDiffOn T.open_target).restrict_scalars ℝ⟩

private theorem coordinate_derivative {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {z : ℂ} (hz : z ∈ T.source) :
    DifferentiableAt ℝ T z :=
  (hT.1.contDiffAt (T.open_source.mem_nhds hz)).differentiableAt (by simp)

private theorem composition_derivative {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {z : ℂ} (hz : z ∈ T.source) :
    (fderiv ℝ T.symm (T z)).comp (fderiv ℝ T z) = ContinuousLinearMap.id ℝ ℂ := by
  have h := (coordinate_derivative (smooth_symm hT) (T.map_source hz)).hasFDerivAt.comp z
    (coordinate_derivative hT hz).hasFDerivAt
  have heq : (T.symm ∘ T : ℂ → ℂ) =ᶠ[𝓝 z] id :=
    (show ∀ᶠ w in 𝓝 z, w ∈ T.source from T.open_source.mem_nhds hz).mono fun w hw => T.left_inv hw
  exact (h.congr_of_eventuallyEq heq.symm).unique (hasFDerivAt_id z)

private theorem coordinate_det_ne_zero {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {z : ℂ} (hz : z ∈ T.source) :
    (fderiv ℝ T z).det ≠ 0 := by
  have h := congrArg ContinuousLinearMap.det (composition_derivative hT hz)
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at h
  exact fun he => by simp [he] at h

private theorem coordinate_change {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {K : Set ℂ} (hK : MeasurableSet K) (hKU : K ⊆ T.source)
    (f : ℂ → ℝ≥0∞) :
    ∫⁻ w in T '' K, f w ∂planeArea =
      ∫⁻ z in K, ENNReal.ofReal |(fderiv ℝ T z).det| * f (T z) ∂planeArea :=
  (Change.plane_change T K (fderiv ℝ T) hK (T.injOn.mono hKU)
    (fun _ hz => (coordinate_derivative hT (hKU hz)).hasFDerivAt.hasFDerivWithinAt)).2.1 f

private theorem coordinate_preimage_inter {T : OpenPartialHomeomorph ℂ ℂ}
    {K s : Set ℂ} (hKU : K ⊆ T.source) :
    T ⁻¹' s ∩ K = T.symm '' (s ∩ (T '' K)) := by
  ext z
  constructor
  · intro hz
    exact ⟨T z, ⟨hz.1, ⟨z, hz.2, rfl⟩⟩, T.left_inv (hKU hz.2)⟩
  · rintro ⟨w, ⟨hws, ⟨x, hx, rfl⟩⟩, rfl⟩
    rw [T.left_inv (hKU hx)]
    exact ⟨hws, hx⟩

private theorem coordinate_map_apply {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {K s : Set ℂ} (hK : MeasurableSet K) (hKU : K ⊆ T.source)
    (hs : MeasurableSet s) :
    (planeArea.restrict K).map T s =
      ∫⁻ z in s ∩ (T '' K), ENNReal.ofReal |(fderiv ℝ T.symm z).det| ∂planeArea := by
  have hK' := (Change.plane_change T K (fderiv ℝ T) hK (T.injOn.mono hKU)
    (fun _ hz => (coordinate_derivative hT (hKU hz)).hasFDerivAt.hasFDerivWithinAt)).1
  have hTm : AEMeasurable T (planeArea.restrict K) :=
    (T.continuousOn.mono hKU).aemeasurable hK
  have hsub : s ∩ (T '' K) ⊆ T.target := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hw.2
    exact T.map_source (hKU hz)
  rw [Measure.map_apply_of_aemeasurable hTm hs, Measure.restrict_apply' hK,
    coordinate_preimage_inter hKU, ← setLIntegral_one,
    coordinate_change (smooth_symm hT) (hs.inter hK') hsub]
  simp only [mul_one]

private theorem coordinate_map_ac {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {K : Set ℂ} (hK : MeasurableSet K) (hKU : K ⊆ T.source) :
    (planeArea.restrict K).map T ≪ planeArea.restrict (T '' K) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnull
  rw [coordinate_map_apply hT hK hKU hs]
  rw [Measure.restrict_apply hs] at hnull
  rw [Measure.restrict_eq_zero.2 hnull, lintegral_zero_measure]

/-- On a compact source set the inverse Jacobian bounds the transported area. -/
private theorem coordinate_map_bound {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ T.source) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (planeArea.restrict K).map T ≤ C • planeArea.restrict (T '' K) := by
  have hK' := hK.image_of_continuousOn (T.continuousOn.mono hKU)
  have hsub : T '' K ⊆ T.target := (T.mapsTo.mono_left hKU).image_subset
  have hc : ContinuousOn (fun z => |(fderiv ℝ T.symm z).det|) T.target :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hT.2.continuousOn_fderiv_of_isOpen T.open_target (by simp))).abs
  obtain ⟨C, hC⟩ := hK'.bddAbove_image (hc.mono hsub)
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, Measure.le_iff.2 ?_⟩
  intro s hs
  rw [coordinate_map_apply hT hK.measurableSet hKU hs, Measure.smul_apply,
    Measure.restrict_apply hs, smul_eq_mul, ← setLIntegral_const]
  exact setLIntegral_mono' (hs.inter hK'.measurableSet)
    (fun z hz => ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hz.2)))

theorem coordinate_null_sets : coordinate_null_sets_type := by
  intro T hT
  refine ⟨?_, ?_⟩
  · simpa only [T.image_source_eq_target] using
      coordinate_map_ac hT T.open_source.measurableSet Subset.rfl
  · simpa only [T.symm_image_target_eq_source] using
      coordinate_map_ac (smooth_symm hT) T.open_target.measurableSet Subset.rfl

private theorem fderiv_complex {F : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ F z) (v : ℂ) :
    fderiv ℝ F z v = deriv F z * v := by
  rw [h.fderiv_restrictScalars ℝ, h.hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm]

theorem conformal_target_energy : conformal_target_energy_type := by
  intro U V F g dx dy ρ σ hU hV hg hF hρ
  apply setLIntegral_congr_fun hU.measurableSet
  intro z hz
  have hdiff := (hF (g z) (hg hz)).differentiableAt (hV.mem_nhds (hg hz))
  simp only [QcweakSpec.targetPartial, fderiv_complex hdiff, norm_mul]
  congr 1
  rw [← hρ _ (hg hz)]
  ring

private theorem conformal_columns (a x y : ℂ) :
    ‖weakDifferential x y a‖ ^ 2 + ‖weakDifferential x y (a * I)‖ ^ 2 =
      ‖a‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [differential_apply, Complex.sq_norm, Complex.normSq_apply, Complex.mul_I_re,
    Complex.mul_I_im, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im]
  ring

theorem conformal_source_energy : conformal_source_energy_type := by
  intro T dx dy ρ hT
  rw [← T.image_source_eq_target]
  rw [coordinate_change (conformal_smooth hT) T.open_source.measurableSet Subset.rfl]
  apply setLIntegral_congr_fun T.open_source.measurableSet
  intro z hz
  have hdiff := (hT.1 z hz).differentiableAt (T.open_source.mem_nhds hz)
  have hJ : |(fderiv ℝ T z).det| = ‖deriv T z‖ ^ 2 := Change.abs_det_complex T z hdiff
  have he : T.symm.symm = T := T.symm_symm
  simp only [QcweakSpec.sourcePartial, he, fderiv_complex hdiff, mul_one,
    conformal_columns, hJ, ENNReal.ofReal_mul (sq_nonneg ‖deriv T z‖)]
  ac_rfl

private theorem memLp_apply {K : Set ℂ} (hK : IsCompact K) {L : ℂ → ℂ →L[ℝ] ℂ}
    (hL : ContinuousOn L K) {f : ℂ → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p (planeArea.restrict K)) :
    MemLp (fun z => L z (f z)) p (planeArea.restrict K) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hL.norm
  refine hf.of_le_mul (c := C) ((show Continuous (fun v : (ℂ →L[ℝ] ℂ) × ℂ => v.1 v.2) from
    continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((hL.aestronglyMeasurable hK.measurableSet).prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
  exact (L z).le_opNorm (f z) |>.trans
    (mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hz)) (norm_nonneg _))

private theorem tendsto_apply {ι : Type*} {l : Filter ι} {K : Set ℂ} (hK : IsCompact K)
    {L : ℂ → ℂ →L[ℝ] ℂ} (hL : ContinuousOn L K) {f : ℂ → ℂ} {u : ι → ℂ → ℂ}
    {p : ℝ≥0∞} (hf : MemLp f p (planeArea.restrict K))
    (hu : ∀ᶠ i in l, MemLp (u i) p (planeArea.restrict K))
    (ht : Tendsto (fun i => eLpNorm (u i - f) p (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (fun z => L z (u i z) - L z (f z)) p
      (planeArea.restrict K)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hL.norm
  have hb : Tendsto (fun i => ENNReal.ofReal C * eLpNorm (u i - f) p
      (planeArea.restrict K)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hu] with i hi
  simp only [← map_sub]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (memLp_apply hK hL (hi.sub hf)).aestronglyMeasurable ?_ p
  filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
  exact ((L z).le_opNorm (u i z - f z)).trans
    (mul_le_mul_of_nonneg_right (hC (mem_image_of_mem _ hz)) (norm_nonneg _))

private theorem locallyIntegrable_of_l2 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : PlaneLocallyL2 U f) : LocallyIntegrableOn f U planeArea := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).2 (fun K hKU hK => ?_)
  letI : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top (μ := volume)⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem pair_restrict {K U : Set ℂ} {u φ : ℂ → ℂ}
    (hφ : support φ ⊆ K) (hKU : K ⊆ U) :
    planeTestPairing U u φ = ∫ z in K, u z * φ z ∂planeArea := by
  unfold planeTestPairing
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun x hx => ?_),
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun x hx => ?_)]
  · rw [notMem_support.mp (fun hn => hx (hφ hn)), mul_zero]
  · rw [notMem_support.mp (fun hn => hx (hKU (hφ hn))), mul_zero]

private theorem smooth_test_identity {K : Set ℂ} {u : ℂ → ℂ}
    (φ : PlaneTest (⊤ : Opens ℂ) ℂ) (hK : K = tsupport (φ : ℂ → ℂ))
    (hu : ∀ z ∈ K, ContDiffAt ℝ 1 u z) (e : ℂ) :
    (∫ z in K, planePartial e u z * φ z ∂planeArea) =
      -(∫ z in K, u z * planePartial e φ z ∂planeArea) := by
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
  have hφs : support (planePartial e φ) ⊆ K :=
    (subset_tsupport _).trans (hK ▸ tsupport_fderiv_apply_subset ℝ e)
  have ht : support (φ : ℂ → ℂ) ⊆ K := hK ▸ subset_tsupport _
  have hcompact : IsCompact K := hK ▸ φ.hasCompactSupport
  have hI {a b : ℂ → ℂ} (ha : ContinuousOn a K) (hb : ContinuousOn b K)
      (hbs : support b ⊆ K) : Integrable (fun z => a z * b z) planeArea := by
    have hi : IntegrableOn (fun z => a z * b z) K volume :=
      (ha.mul hb).integrableOn_compact hcompact
    exact ((integrable_indicator_iff hcompact.measurableSet).2 hi).congr (by
          filter_upwards with z
          by_cases hz : z ∈ K
          · simp [hz]
          · simp [hz, notMem_support.mp (fun hz' => hz (hbs hz'))])
  have hdu : ContinuousOn (planePartial e u) K := fun z hz =>
    ((hu z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.continuousWithinAt
  have hcu : ContinuousOn u K := fun z hz => (hu z hz).continuousAt.continuousWithinAt
  have hdφ : Continuous (planePartial e φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hI hdu hφ.continuous.continuousOn ht) (hI hcu hdφ.continuousOn hφs)
    (hI hcu hφ.continuous.continuousOn ht)
    (fun z hz => (hu z (hK ▸ hz)).differentiableAt (by simp))
    (fun _ _ => hφ.differentiable (by simp) _) (μ := (volume : Measure ℂ))
  classical
  have h1 {a b : ℂ → ℂ} (hs : support b ⊆ K) :
      (∫ z in K, a z * b z ∂planeArea) = ∫ z, a z * b z ∂planeArea :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      mul_eq_zero_of_right _ (notMem_support.mp (fun he => hz (hs he)))
  rw [h1 ht, h1 hφs]
  simpa [planePartial, DiskSpec.planeArea] using (congrArg Neg.neg h).symm

private theorem tendsto_compact_l1 {ι : Type*} {l : Filter ι} {K : Set ℂ} (hK : IsCompact K)
    {f : ℂ → ℂ} {u : ι → ℂ → ℂ} (hf : MemLp f 2 (planeArea.restrict K))
    (hu : ∀ᶠ i in l, MemLp (u i) 2 (planeArea.restrict K))
    (ht : Tendsto (fun i => eLpNorm (u i - f) 2 (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i - f) 1 (planeArea.restrict K)) l (𝓝 0) := by
  let C := (planeArea.restrict K) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
    rw [Measure.restrict_apply_univ]
    exact (hK.measure_lt_top (μ := volume)).ne)
  have hb : Tendsto (fun i => eLpNorm (u i - f) 2 (planeArea.restrict K) * C) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hu] with i hi
  exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hi.sub hf).aestronglyMeasurable

private theorem tendsto_test_integral {ι : Type*} {l : Filter ι} {K : Set ℂ} (hK : IsCompact K)
    {f φ : ℂ → ℂ} {u : ι → ℂ → ℂ} (hφ : ContinuousOn φ K)
    (hf : IntegrableOn f K planeArea) (hu : ∀ᶠ i in l, IntegrableOn (u i) K planeArea)
    (ht : Tendsto (fun i => eLpNorm (u i - f) 1 (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => ∫ z in K, u i z * φ z ∂planeArea) l
      (𝓝 (∫ z in K, f z * φ z ∂planeArea)) := by
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z => ContinuousLinearMap.mul ℝ ℂ (φ z)
  have hL : ContinuousOn L K := (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hφ
  have htest := tendsto_apply hK hL (memLp_one_iff_integrable.2 hf)
    (hu.mono fun _ hi => memLp_one_iff_integrable.2 hi) ht
  have hI : ∀ᶠ i in l, Integrable (fun z => L z (u i z)) (planeArea.restrict K) :=
    hu.mono fun _ hi => memLp_one_iff_integrable.1 (memLp_apply hK hL
      (memLp_one_iff_integrable.2 hi))
  simpa [L, mul_comm] using tendsto_integral_of_L1' (fun z => L z (f z)) hI htest

private theorem smallRadii_neBot : MollifySpec.SmallRadii.NeBot := by
  apply Filter.comap_neBot
  intro s hs
  have h : (0 : ℝ) ∈ closure (Ioi 0) := by simp [closure_Ioi]
  obtain ⟨r, hrs, hr⟩ := mem_closure_iff_nhds.1 h s hs
  exact ⟨⟨r, hr⟩, hrs⟩

/-- Test after restricting to the compact support, where strong L² implies strong L¹. -/
private theorem weakPartial_of_local_approx {U : Set ℂ} {u d : ℂ → ℂ} {e : ℂ}
    (hU : IsOpen U) (hu : PlaneLocallyL2 U u) (hd : PlaneLocallyL2 U d)
    (happrox : ∀ K, IsCompact K → K ⊆ U →
      ∃ v : MollifySpec.radius → ℂ → ℂ,
        (∀ᶠ r in MollifySpec.SmallRadii, ∀ z ∈ K, ContDiffAt ℝ 1 (v r) z) ∧
        Tendsto (fun r => eLpNorm (v r - u) 2 (planeArea.restrict K))
          MollifySpec.SmallRadii (𝓝 0) ∧
        Tendsto (fun r => eLpNorm (planePartial e (v r) - d) 2 (planeArea.restrict K))
          MollifySpec.SmallRadii (𝓝 0)) : HasWeakPartial U e u d := by
  refine ⟨hU, locallyIntegrable_of_l2 hU hu, locallyIntegrable_of_l2 hU hd, ?_⟩
  intro φ hφU
  let K := tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport
  obtain ⟨v, hsm, huv, hdv⟩ := happrox K hK hφU
  have hφ : ContDiff ℝ 1 (φ : ℂ → ℂ) := φ.contDiff.of_le (by simp)
  have hc : Continuous (planePartial e φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  letI : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top (μ := volume)⟩
  have hlp {f : ℂ → ℂ} (hf : ContinuousOn f K) : MemLp f 2 (planeArea.restrict K) := by
    obtain ⟨C, hC⟩ := hK.bddAbove_image hf.norm
    have htop := memLp_top_of_bound (hf.aestronglyMeasurable (μ := planeArea)
      hK.measurableSet) C ((ae_restrict_mem hK.measurableSet).mono
      fun z hz => hC (mem_image_of_mem _ hz))
    exact htop.mono_exponent (by simp)
  have hv : ∀ᶠ r in MollifySpec.SmallRadii, MemLp (v r) 2 (planeArea.restrict K) :=
    hsm.mono fun _ hr => hlp fun z hz => (hr z hz).continuousAt.continuousWithinAt
  have hD : ∀ᶠ r in MollifySpec.SmallRadii, MemLp (planePartial e (v r)) 2
      (planeArea.restrict K) := hsm.mono fun _ hr => hlp fun z hz =>
    ((hr z hz).continuousAt_fderiv (by simp)).clm_apply continuousAt_const |>.continuousWithinAt
  have hlim {f : ℂ → ℂ} {w : MollifySpec.radius → ℂ → ℂ} {ψ : ℂ → ℂ}
      (hf : PlaneLocallyL2 U f) (hψ : ContinuousOn ψ K)
      (hw : ∀ᶠ r in MollifySpec.SmallRadii, MemLp (w r) 2 (planeArea.restrict K))
      (ht : Tendsto (fun r => eLpNorm (w r - f) 2 (planeArea.restrict K))
        MollifySpec.SmallRadii (𝓝 0)) :=
    tendsto_test_integral hK hψ ((hf K hK hφU).integrable (by norm_num))
      (hw.mono fun _ hr => hr.integrable (by norm_num))
      (tendsto_compact_l1 hK (hf K hK hφU) hw ht)
  have h1 := hlim hd hφ.continuous.continuousOn hD hdv
  have h2 := (hlim hu hc.continuousOn hv huv).neg
  letI : MollifySpec.SmallRadii.NeBot := smallRadii_neBot
  rw [pair_restrict (subset_tsupport _) hφU, pair_restrict (φ := planePartial e φ)
    ((subset_tsupport _).trans (tsupport_fderiv_apply_subset ℝ e)) hφU]
  exact tendsto_nhds_unique_of_eventuallyEq h1 h2
    (hsm.mono fun _ hr => smooth_test_identity φ rfl hr e)

open private compact_margin eventually_small local_agreement smooth_global
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem localized_smoothAt {U : Set ℂ} {u : ℂ → ℂ} {r : MollifySpec.radius}
    {z : ℂ} (hu : LocallyIntegrableOn u U planeArea) (hz : z ∈ MollifySpec.interior U r) :
    ContDiffAt ℝ ∞ (MollifySpec.localized U r u) z := by
  obtain ⟨K, hK, hKU, hEq⟩ := local_agreement (u := u) hz
  have hi : Integrable (K.indicator u) planeArea :=
    (integrable_indicator_iff hK.measurableSet).2 (hu.integrableOn_compact_subset hKU hK)
  exact (smooth_global hi.locallyIntegrable r).contDiffAt.congr_of_eventuallyEq hEq

private theorem eventually_interior {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∀ᶠ r in MollifySpec.SmallRadii, K ⊆ MollifySpec.interior U r := by
  obtain ⟨δ, hδ, _, hsub⟩ := compact_margin hK hU hKU
  exact (eventually_small hδ).mono fun r hr z hz =>
    ⟨δ, hr, (Metric.closedBall_subset_cthickening hz δ).trans hsub⟩

private theorem compact_memLp {K : Set ℂ} (hK : IsCompact K) {u : ℂ → ℂ}
    (hu : ContinuousOn u K) (p : ℝ≥0∞) : MemLp u p (planeArea.restrict K) := by
  letI : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C, hC⟩ := hK.bddAbove_image hu.norm
  exact (memLp_top_of_bound (hu.aestronglyMeasurable (μ := planeArea) hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono fun z hz => hC (mem_image_of_mem _ hz))).mono_exponent
      le_top

private theorem coordinate_memLp {T : OpenPartialHomeomorph ℂ ℂ} (hT : SmoothPlaneCoordinate T)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ T.source) {f : ℂ → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p (planeArea.restrict (T '' K))) :
    MemLp (f ∘ T) p (planeArea.restrict K) := by
  obtain ⟨C, ht, hC⟩ := coordinate_map_bound hT hK hKU
  exact (hf.of_measure_le_smul ht hC).comp_of_map ((T.continuousOn.mono hKU).aemeasurable hK.measurableSet)

private theorem tendsto_coordinate {ι : Type*} {l : Filter ι} {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ T.source)
    {f : ℂ → ℂ} {u : ι → ℂ → ℂ} {p : ℝ≥0∞} (hf : MemLp f p (planeArea.restrict (T '' K)))
    (hu : ∀ᶠ i in l, MemLp (u i) p (planeArea.restrict (T '' K)))
    (ht : Tendsto (fun i => eLpNorm (u i - f) p (planeArea.restrict (T '' K))) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (u i ∘ T - f ∘ T) p (planeArea.restrict K)) l (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := coordinate_map_bound hT hK hKU
  have hTm : AEMeasurable T (planeArea.restrict K) :=
    (T.continuousOn.mono hKU).aemeasurable hK.measurableSet
  have hb : Tendsto (fun i => C ^ (1 / p).toReal * eLpNorm (u i - f) p
      (planeArea.restrict (T '' K))) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht
      (a := C ^ (1 / p).toReal) (Or.inr (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hu] with i hi
  have hm := ((hi.sub hf).of_measure_le_smul hC hbound).aestronglyMeasurable
  change eLpNorm ((u i - f) ∘ T) p (planeArea.restrict K) ≤ _
  rw [← eLpNorm_map_measure hm hTm]
  exact eLpNorm_le_of_measure_le_smul hbound

private theorem tendsto_add_l2 {ι : Type*} {l : Filter ι} {K : Set ℂ} {f g : ι → ℂ → ℂ}
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (f i) (planeArea.restrict K))
    (hg : ∀ᶠ i in l, AEStronglyMeasurable (g i) (planeArea.restrict K))
    (htf : Tendsto (fun i => eLpNorm (f i) 2 (planeArea.restrict K)) l (𝓝 0))
    (htg : Tendsto (fun i => eLpNorm (g i) 2 (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i + g i) 2 (planeArea.restrict K)) l (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun i => eLpNorm (f i) 2 (planeArea.restrict K) +
      eLpNorm (g i) 2 (planeArea.restrict K)) l (𝓝 0) by simpa using htf.add htg)
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hf, hg] with i hfi hgi
  exact eLpNorm_add_le (by norm_num)

private theorem sourcePartial_memLp {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {dx dy : ℂ → ℂ} (hx : PlaneLocallyL2 T.source dx)
    (hy : PlaneLocallyL2 T.source dy) (e : ℂ) : PlaneLocallyL2 T.target (sourcePartial T dx dy e) := by
  intro K hK hKU
  have hTK := hK.image_of_continuousOn (T.symm.continuousOn.mono hKU)
  have hTKU : T.symm '' K ⊆ T.source := (T.symm.mapsTo.mono_left hKU).image_subset
  have hc : ContinuousOn (fun z => fderiv ℝ T.symm z e) K :=
    ((hT.2.continuousOn_fderiv_of_isOpen T.open_target (by simp)).mono hKU).clm_apply continuousOn_const
  let Lx : ℂ → ℂ →L[ℝ] ℂ := fun z => (fderiv ℝ T.symm z e).re • ContinuousLinearMap.id ℝ ℂ
  let Ly : ℂ → ℂ →L[ℝ] ℂ := fun z => (fderiv ℝ T.symm z e).im • ContinuousLinearMap.id ℝ ℂ
  have hcX : ContinuousOn Lx K := (Complex.continuous_re.comp_continuousOn hc).smul continuousOn_const
  have hcY : ContinuousOn Ly K := (Complex.continuous_im.comp_continuousOn hc).smul continuousOn_const
  exact (memLp_apply hK hcX (coordinate_memLp (smooth_symm hT) hK hKU (hx _ hTK hTKU))).add
    (memLp_apply hK hcY (coordinate_memLp (smooth_symm hT) hK hKU (hy _ hTK hTKU)))

private theorem source_weak_partial {T : OpenPartialHomeomorph ℂ ℂ} {g dx dy : ℂ → ℂ}
    (hT : SmoothPlaneCoordinate T) (hg : HasW12Derivatives T.source g dx dy) (e : ℂ) :
    HasWeakPartial T.target e (g ∘ T.symm) (sourcePartial T dx dy e) := by
  have hgg : PlaneLocallyL2 T.target (g ∘ T.symm) := fun K hK hKU =>
    coordinate_memLp (smooth_symm hT) hK hKU (hg.1 _
      (hK.image_of_continuousOn (T.symm.continuousOn.mono hKU))
      (T.symm.mapsTo.mono_left hKU).image_subset)
  refine weakPartial_of_local_approx T.open_target hgg
    (sourcePartial_memLp hT hg.2.1 hg.2.2.1 e) ?_
  intro K hK hKU
  let B := T.symm '' K
  have hB : IsCompact B := hK.image_of_continuousOn (T.symm.continuousOn.mono hKU)
  have hBU : B ⊆ T.source := (T.symm.mapsTo.mono_left hKU).image_subset
  let u := MollifySpec.localized (E := ℂ) T.source
  have hInt := eventually_interior hB T.open_source hBU
  have huSm : ∀ᶠ r in MollifySpec.SmallRadii, ∀ z ∈ B, ContDiffAt ℝ ∞ (u r g) z :=
    hInt.mono fun _ hr z hz => localized_smoothAt hg.2.2.2.1.2.1 (hr hz)
  have ht {f : ℂ → ℂ} (hf : PlaneLocallyL2 T.source f) :
      Tendsto (fun r => eLpNorm (u r f - f) 2 (planeArea.restrict B))
        MollifySpec.SmallRadii (𝓝 0) :=
    Mollify.tendsto_local_lp (by norm_num) (by simp) T.open_source hf B hB hBU
  have huLp {f : ℂ → ℂ} (hf : PlaneLocallyL2 T.source f) :
      ∀ᶠ r in MollifySpec.SmallRadii, MemLp (u r f) 2 (planeArea.restrict B) :=
    hInt.mono fun _ hr => compact_memLp hB (fun z hz =>
      (localized_smoothAt (locallyIntegrable_of_l2 T.open_source hf) (hr hz)).continuousAt.continuousWithinAt) 2
  have hpull {f : ℂ → ℂ} (hf : PlaneLocallyL2 T.source f) :=
    tendsto_coordinate (smooth_symm hT) hK hKU (hf B hB hBU) (huLp hf) (ht hf)
  refine ⟨fun r => u r g ∘ T.symm, huSm.mono (fun r hr z hz => ?_), hpull hg.1, ?_⟩
  · exact ((hr _ ⟨z, hz, rfl⟩).comp z
      (hT.2.contDiffAt (T.open_target.mem_nhds (hKU hz)))).of_le (by simp)
  let Lx : ℂ → ℂ →L[ℝ] ℂ := fun z => (fderiv ℝ T.symm z e).re • ContinuousLinearMap.id ℝ ℂ
  let Ly : ℂ → ℂ →L[ℝ] ℂ := fun z => (fderiv ℝ T.symm z e).im • ContinuousLinearMap.id ℝ ℂ
  have hcoeff : ContinuousOn (fun z => fderiv ℝ T.symm z e) K :=
    ((hT.2.continuousOn_fderiv_of_isOpen T.open_target (by simp)).mono hKU).clm_apply continuousOn_const
  have hcX : ContinuousOn Lx K := (Complex.continuous_re.comp_continuousOn hcoeff).smul continuousOn_const
  have hcY : ContinuousOn Ly K := (Complex.continuous_im.comp_continuousOn hcoeff).smul continuousOn_const
  have hm {f : ℂ → ℂ} (hf : PlaneLocallyL2 T.source f) :
      ∀ᶠ r in MollifySpec.SmallRadii, MemLp (u r f ∘ T.symm) 2 (planeArea.restrict K) :=
    (huLp hf).mono fun _ hr => coordinate_memLp (smooth_symm hT) hK hKU hr
  have hx := coordinate_memLp (smooth_symm hT) hK hKU (hg.2.1 B hB hBU)
  have hy := coordinate_memLp (smooth_symm hT) hK hKU (hg.2.2.1 B hB hBU)
  have hsum := tendsto_add_l2
    ((hm hg.2.1).mono fun _ hr => ((memLp_apply hK hcX hr).sub (memLp_apply hK hcX hx)).aestronglyMeasurable)
    ((hm hg.2.2.1).mono fun _ hr => ((memLp_apply hK hcY hr).sub (memLp_apply hK hcY hy)).aestronglyMeasurable)
    (tendsto_apply hK hcX hx (hm hg.2.1) (hpull hg.2.1))
    (tendsto_apply hK hcY hy (hm hg.2.2.1) (hpull hg.2.2.1))
  apply hsum.congr'
  filter_upwards [hInt, huSm] with r hr hr'
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
  have hw : T.symm z ∈ B := ⟨z, hz, rfl⟩
  have hder := ((hr' _ hw).differentiableAt (by simp)).hasFDerivAt.comp z
    (coordinate_derivative (smooth_symm hT) (hKU hz)).hasFDerivAt
  have hdx := Mollify.commute_weak_partial hg.2.2.2.1 r _ (hr hw)
  have hdy := Mollify.commute_weak_partial hg.2.2.2.2 r _ (hr hw)
  simp only [Pi.add_apply, Pi.sub_apply, comp_apply, QcweakSpec.sourcePartial]
  change _ = fderiv ℝ (u r g ∘ T.symm) z e -
    weakDifferential (dx (T.symm z)) (dy (T.symm z)) (fderiv ℝ T.symm z e)
  rw [hder.fderiv, ContinuousLinearMap.comp_apply, ← differential_columns (fderiv ℝ (u r g) (T.symm z))]
  change _ = weakDifferential (planePartial 1 (u r g) (T.symm z))
    (planePartial I (u r g) (T.symm z)) (fderiv ℝ T.symm z e) - _
  rw [hdx, hdy]
  simp only [differential_apply, Lx, Ly, smul_apply,
    ContinuousLinearMap.id_apply]
  abel

theorem source_chain_rule : source_chain_rule_type := by
  intro T g dx dy hT hg
  refine ⟨fun K hK hKU => ?_, sourcePartial_memLp hT hg.2.1 hg.2.2.1 1,
    sourcePartial_memLp hT hg.2.1 hg.2.2.1 I, source_weak_partial hT hg 1,
    source_weak_partial hT hg I⟩
  exact coordinate_memLp (smooth_symm hT) hK hKU (hg.1 _
    (hK.image_of_continuousOn (T.symm.continuousOn.mono hKU))
    (T.symm.mapsTo.mono_left hKU).image_subset)

private theorem wirtinger_comp (L M : ℂ →L[ℝ] ℂ) :
    wirtingerZ (L (M 1)) (L (M I)) =
      wirtingerZ (L 1) (L I) * wirtingerZ (M 1) (M I) +
        wirtingerBar (L 1) (L I) * star (wirtingerBar (M 1) (M I)) ∧
    wirtingerBar (L (M 1)) (L (M I)) =
      wirtingerZ (L 1) (L I) * wirtingerBar (M 1) (M I) +
        wirtingerBar (L 1) (L I) * star (wirtingerZ (M 1) (M I)) := by
  conv_lhs => rw [← differential_columns L]
  conv_rhs => rw [← differential_columns L]
  simp only [differential_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    one_smul, zero_smul, add_zero, zero_add]
  constructor <;> apply Complex.ext <;>
    simp only [wirtingerZ, wirtingerBar, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.smul_re,
      Complex.smul_im, Complex.I_re, Complex.I_im] <;> ring

theorem inverse_dbar : inverse_dbar_type := by
  intro T g dx dy hT hJ hg
  refine ⟨sourcePartial T dx dy 1, sourcePartial T dx dy I, source_chain_rule T hT hg, ?_⟩
  filter_upwards [ae_restrict_mem T.open_source.measurableSet (μ := planeArea)] with z hz
  let M := fderiv ℝ T z
  let D := weakDifferential (dx z) (dy z)
  let L := D.comp (fderiv ℝ T.symm (T z))
  have hcomp : L.comp M = D := by
    rw [show L.comp M = D.comp ((fderiv ℝ T.symm (T z)).comp M) from rfl]
    rw [composition_derivative hT hz]
    ext v
    rfl
  obtain ⟨ha, hb⟩ := wirtinger_comp L M
  change wirtingerZ ((L.comp M) 1) ((L.comp M) I) = _ at ha
  change wirtingerBar ((L.comp M) 1) ((L.comp M) I) = _ at hb
  rw [hcomp] at ha hb
  simp only [D, differential_apply, one_re, one_im, I_re, I_im, one_smul, zero_smul, add_zero,
    zero_add] at ha hb
  have hne : (planeJacobian T z : ℂ) ≠ 0 := by exact_mod_cast (hJ z hz).ne'
  change wirtingerBar (sourcePartial T dx dy 1 (T z)) (sourcePartial T dx dy I (T z)) = _
  simp only [sourcePartial, QcweakSpec.sourcePartial, T.left_inv hz]
  change wirtingerBar (L 1) (L I) =
    (wirtingerBar (dx z) (dy z) * wirtingerZ (M 1) (M I) -
      wirtingerZ (dx z) (dy z) * wirtingerBar (M 1) (M I)) / _
  rw [eq_div_iff hne, ha, hb]
  have hnorm : (planeJacobian T z : ℂ) =
      star (wirtingerZ (M 1) (M I)) * wirtingerZ (M 1) (M I) -
        star (wirtingerBar (M 1) (M I)) * wirtingerBar (M 1) (M I) := by
    simp [QcweakSpec.planeJacobian, planeDz, planeDbar, planePartial, M, Complex.conj_mul']
  rw [hnorm]
  ring

private theorem conformal_deriv_ne_zero {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : ConformalPlaneCoordinate T) {z : ℂ} (hz : z ∈ T.source) : deriv T z ≠ 0 := by
  intro hzero
  have h := coordinate_det_ne_zero (conformal_smooth hT) hz
  have hdf := (hT.1 z hz).differentiableAt (T.open_source.mem_nhds hz)
  apply h
  rw [column_det, fderiv_complex hdf, fderiv_complex hdf, hzero]
  simp

private theorem pull_ae {T : OpenPartialHomeomorph ℂ ℂ} (hT : SmoothPlaneCoordinate T)
    {P : ℂ → Prop} (hP : ∀ᵐ w ∂planeArea.restrict T.target, P w) :
    ∀ᵐ z ∂planeArea.restrict T.source, P (T z) :=
  ae_of_ae_map (T.continuousOn.aemeasurable T.open_source.measurableSet)
    ((coordinate_null_sets T hT).1.ae_le hP)

private theorem equation_congr {U : Set ℂ} {β β' g g' : ℂ → ℂ}
    (hg : EqOn g' g U) (hβ : EqOn β' β U) (h : PlaneWeakBeltrami U β g) :
    PlaneWeakBeltrami U β' g' := by
  obtain ⟨dx, dy, hd, he⟩ := h
  have hU := hd.2.2.2.1.1
  have hu : PlaneLocallyL2 U g' := fun K hK hKU =>
    memLp_congr_ae ((ae_restrict_mem hK.measurableSet (μ := planeArea)).mono
      (fun z hz => hg (hKU hz))) |>.2 (hd.1 K hK hKU)
  have hwp {e : ℂ} {d : ℂ → ℂ} (hw : HasWeakPartial U e g d) : HasWeakPartial U e g' d := by
    refine ⟨hU, locallyIntegrable_of_l2 hU hu, hw.2.2.1, fun φ hφ => ?_⟩
    rw [hw.2.2.2 φ hφ]
    congr 1
    exact setIntegral_congr_fun hU.measurableSet (fun z hz => by rw [hg hz])
  refine ⟨dx, dy, ⟨hu, hd.2.1, hd.2.2.1, hwp hd.2.2.2.1, hwp hd.2.2.2.2⟩, ?_⟩
  filter_upwards [he, ae_restrict_mem hU.measurableSet (μ := planeArea)] with z hz hzU
  simpa only [hβ hzU] using hz

private theorem conformal_pull_equation {T : OpenPartialHomeomorph ℂ ℂ} {β g : ℂ → ℂ}
    (hT : ConformalPlaneCoordinate T) (h : PlaneWeakBeltrami T.target β g) :
    PlaneWeakBeltrami T.source (planeBeltramiPull T β) (g ∘ T) := by
  obtain ⟨dx, dy, hD, hEq⟩ := h
  have hs := conformal_smooth hT
  refine ⟨sourcePartial T.symm dx dy 1, sourcePartial T.symm dx dy I,
    source_chain_rule T.symm (smooth_symm hs) hD, ?_⟩
  filter_upwards [pull_ae hs hEq, ae_restrict_mem T.open_source.measurableSet (μ := planeArea)]
    with z hEq hz
  have hdiff := (hT.1 z hz).differentiableAt (T.open_source.mem_nhds hz)
  let M := fderiv ℝ T z
  let L := weakDifferential (dx (T z)) (dy (T z))
  obtain ⟨ha, hb⟩ := wirtinger_comp L M
  have hm₁ : M 1 = deriv T z := by simp [M, fderiv_complex hdiff]
  have hm₂ : M I = deriv T z * I := fderiv_complex hdiff I
  have hzM : wirtingerZ (M 1) (M I) = deriv T z := by
    rw [hm₁, hm₂]
    unfold wirtingerZ
    rw [show I * (deriv T z * I) = -deriv T z by
      linear_combination deriv T z * Complex.I_sq]
    ring
  have hbM : wirtingerBar (M 1) (M I) = 0 := by
    rw [hm₁, hm₂]
    unfold wirtingerBar
    rw [show I * (deriv T z * I) = -deriv T z by
      linear_combination deriv T z * Complex.I_sq]
    ring
  have hL1 : L 1 = dx (T z) := by simp [L, differential_apply]
  have hLI : L I = dy (T z) := by simp [L, differential_apply]
  simp only [hzM, hbM, star_zero, mul_zero, add_zero, zero_add, hL1, hLI] at ha hb
  change wirtingerBar (L (M 1)) (L (M I)) =
    planeBeltramiPull T β z * wirtingerZ (L (M 1)) (L (M I))
  rw [ha, hb, hEq]
  unfold planeBeltramiPull beltramiPullValue
  field_simp [conformal_deriv_ne_zero hT hz]

theorem conformal_source_equation : conformal_source_equation_type := by
  intro T β g hT
  refine ⟨conformal_pull_equation hT, fun h => ?_⟩
  have h' := conformal_pull_equation (T := T.symm) ⟨hT.2, hT.1⟩ h
  refine equation_congr (fun z hz => ?_) (fun z hz => ?_) h'
  · change g z = g (T (T.symm z))
    rw [T.right_inv hz]
  · have hinv : deriv T (T.symm z) * deriv T.symm z = 1 := by
      have h1 := (hT.1 _ (T.map_target hz)).differentiableAt
        (T.open_source.mem_nhds (T.map_target hz))
      have h2 := (hT.2 _ hz).differentiableAt (T.open_target.mem_nhds hz)
      have he : (T ∘ T.symm : ℂ → ℂ) =ᶠ[𝓝 z] id :=
        (show ∀ᶠ w in 𝓝 z, w ∈ T.target from T.open_target.mem_nhds hz).mono
          fun w hw => T.right_inv hw
      exact ((h1.hasDerivAt.comp z h2.hasDerivAt).congr_of_eventuallyEq he.symm).unique
        (hasDerivAt_id z)
    simp only [planeBeltramiPull, beltramiPullValue, T.right_inv hz]
    rw [mul_assoc, div_mul_div_comm, ← star_mul, hinv, mul_comm (deriv T.symm z), hinv]
    simp

private theorem tendsto_uniformly_weighted {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {K : Set ℂ} (hK : IsCompact K) {v : ι → ℂ → E} {f : ℂ → E}
    {d : ℂ → ℂ} (hd : MemLp d 2 (planeArea.restrict K))
    (h : TendstoUniformlyOn v f l K) {A : E →L[ℝ] ℂ →L[ℝ] ℂ}
    (hm : ∀ᶠ i in l, ContinuousOn (v i) K) (hf : ContinuousOn f K) :
    Tendsto (fun i => eLpNorm (fun z => A (v i z - f z) (d z)) 2
      (planeArea.restrict K)) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (‖A‖ * δ) *
      eLpNorm d 2 (planeArea.restrict K)) (𝓝[>] 0) (𝓝 0) := by
    have ht₁ : Tendsto (fun δ : ℝ => ENNReal.ofReal (‖A‖ * δ)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous fun δ : ℝ => ENNReal.ofReal (‖A‖ * δ) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
      simpa [ContinuousWithinAt] using
        (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt (s := Ioi 0)
    simpa using ENNReal.Tendsto.mul_const ht₁ (Or.inr (MemLp.eLpNorm_lt_top hd).ne)
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδε, hδ⟩ := ((ht.eventually (gt_mem_nhds hε)).and hpos).exists
  filter_upwards [hm, (Metric.tendstoUniformlyOn_iff.1 h) δ hδ] with i hci hi
  apply le_trans _ hδε.le
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (memLp_apply hK (A.continuous.comp_continuousOn (hci.sub hf)) hd).aestronglyMeasurable ?_ 2
  filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
  refine ((A (v i z - f z)).le_opNorm (d z)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (by simpa [dist_eq_norm, norm_sub_rev] using (hi z hz).le) (norm_nonneg _))

set_option maxHeartbeats 1200000 in
private theorem target_weak_partial {U V : Set ℂ} {F g : ℂ → ℂ} (hV : IsOpen V)
    (hgV : MapsTo g U V) (hF : ContDiffOn ℝ ∞ F V) (hcg : ContinuousOn g U)
    (e : ℂ) {d : ℂ → ℂ}
    (hd : PlaneLocallyL2 U d) (hw : HasWeakPartial U e g d) :
    HasWeakPartial U e (F ∘ g) (targetPartial F g d) := by
  have hU := hw.1
  have hFL := hF.continuousOn_fderiv_of_isOpen hV (by simp)
  have hL := hFL.comp hcg hgV
  refine weakPartial_of_local_approx hU
    (fun K hK hKU => compact_memLp hK ((hF.continuousOn.comp hcg hgV).mono hKU) 2)
    (fun K hK hKU => memLp_apply hK (hL.mono hKU) (hd K hK hKU)) ?_
  intro K hK hKU
  let u := MollifySpec.localized (E := ℂ) U
  let B := g '' K
  have hB : IsCompact B := hK.image_of_continuousOn (hcg.mono hKU)
  obtain ⟨δ, hδ, hC, hCV⟩ := compact_margin hB hV (hgV.mono_left hKU).image_subset
  let C := Metric.cthickening δ B
  have hu := Mollify.tendsto_uniformly_on_compacts hU hcg K hK hKU
  have hInt := eventually_interior hK hU hKU
  have hmC : ∀ᶠ r in MollifySpec.SmallRadii, MapsTo (u r g) K C := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu δ hδ] with r hr z hz
    exact Metric.closedBall_subset_cthickening (mem_image_of_mem g hz) δ
      (show dist (u r g z) (g z) ≤ δ by simpa [dist_comm] using (hr z hz).le)
  have hgc : MapsTo g K C := fun z hz => Metric.self_subset_cthickening (δ := δ) B (mem_image_of_mem g hz)
  have huSm : ∀ᶠ r in MollifySpec.SmallRadii, ∀ z ∈ K, ContDiffAt ℝ ∞ (u r g) z :=
    hInt.mono fun _ hr z hz => localized_smoothAt hw.2.1 (hr hz)
  have hUnif {E : Type} [PseudoMetricSpace E] {P : ℂ → E} (hP : ContinuousOn P C) :
      TendstoUniformlyOn (fun r => P ∘ u r g) (P ∘ g) MollifySpec.SmallRadii K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨η, hη, hc⟩ := Metric.uniformContinuousOn_iff.mp
      (hC.uniformContinuousOn_of_continuous hP) ε hε
    filter_upwards [hmC, Metric.tendstoUniformlyOn_iff.1 hu η hη] with r hr ht z hz
    exact hc _ (hgc hz) _ (hr hz) (ht z hz)
  have hVsm : ∀ᶠ r in MollifySpec.SmallRadii, ∀ z ∈ K, ContDiffAt ℝ ∞ (F ∘ u r g) z := by
    filter_upwards [hmC, huSm] with r hr hs z hz
    exact (hF.contDiffAt (hV.mem_nhds (hCV (hr hz)))).comp z (hs z hz)
  refine ⟨fun r => F ∘ u r g, hVsm.mono (fun _ hr z hz => (hr z hz).of_le (by simp)), ?_, ?_⟩
  · let A := (ContinuousLinearMap.mul ℝ ℂ : ℂ →L[ℝ] ℂ →L[ℝ] ℂ)
    have h1 : MemLp (1 : ℂ → ℂ) 2 (planeArea.restrict K) :=
      compact_memLp hK (by fun_prop) 2
    have hm : ∀ᶠ r in MollifySpec.SmallRadii, ContinuousOn (F ∘ u r g) K :=
      by
        filter_upwards [hVsm] with r hr
        intro z hz
        exact (hr z hz).continuousAt.continuousWithinAt
    have htest := tendsto_uniformly_weighted hK (A := A) (v := fun r => F ∘ u r g)
      (f := F ∘ g) h1 (hUnif (P := F) (hF.continuousOn.mono hCV)) hm
      ((hF.continuousOn.comp hcg hgV).mono hKU)
    apply htest.congr
    intro r
    congr 1
    funext z
    change ((F ∘ u r g) z - (F ∘ g) z) * 1 = _
    rw [mul_one]
    rfl
  have hm : ∀ᶠ r in MollifySpec.SmallRadii, ContinuousOn (fderiv ℝ F ∘ u r g) K := by
    filter_upwards [hmC, huSm] with r hr hs
    exact (hFL.mono hCV).comp (fun z hz => (hs z hz).continuousAt.continuousWithinAt) hr
  let A := ContinuousLinearMap.id ℝ (ℂ →L[ℝ] ℂ)
  have h1 := tendsto_uniformly_weighted hK (A := A) (hd K hK hKU)
    (hUnif (P := fderiv ℝ F) (hFL.mono hCV)) hm (hL.mono hKU)
  have hd0 := Mollify.tendsto_local_lp (by norm_num : 1 ≤ (2 : ℝ≥0∞)) (by simp)
    hU hd K hK hKU
  have hdLp : ∀ᶠ r in MollifySpec.SmallRadii, MemLp (u r d) 2 (planeArea.restrict K) :=
    hInt.mono fun r hr => compact_memLp hK (fun z hz =>
      (localized_smoothAt hw.2.2.1 (hr hz)).continuousAt.continuousWithinAt) 2
  obtain ⟨M, hM⟩ := hC.bddAbove_image (hFL.mono hCV).norm
  have hb : Tendsto (fun r => ENNReal.ofReal M * eLpNorm (u r d - d) 2
      (planeArea.restrict K)) MollifySpec.SmallRadii (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hd0 (a := ENNReal.ofReal M) (Or.inr ENNReal.ofReal_ne_top)
  have h2 : Tendsto (fun r => eLpNorm (fun z => fderiv ℝ F (u r g z) (u r d z - d z)) 2
      (planeArea.restrict K)) MollifySpec.SmallRadii (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => zero_le)
    filter_upwards [hm, hmC, hdLp] with r hr hrC hdr
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (memLp_apply hK hr (hdr.sub (hd K hK hKU))).aestronglyMeasurable ?_ 2
    filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
    exact ((fderiv ℝ F (u r g z)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hM (mem_image_of_mem _ (hrC hz))) (norm_nonneg _))
  have hsum := tendsto_add_l2 (f := fun r z => fderiv ℝ F (u r g z) (u r d z - d z))
    (g := fun r z => (fderiv ℝ F (u r g z) - fderiv ℝ F (g z)) (d z))
    (by filter_upwards [hm, hdLp] with _ hc hr
        exact (memLp_apply hK hc (hr.sub (hd K hK hKU))).aestronglyMeasurable)
    (hm.mono fun _ hc => (memLp_apply hK (hc.sub (hL.mono hKU)) (hd K hK hKU)).aestronglyMeasurable)
    h2 h1
  apply hsum.congr'
  filter_upwards [hInt, hmC, huSm] with r hr hrc hrs
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet (μ := planeArea)] with z hz
  have hder := ((hF.contDiffAt (hV.mem_nhds (hCV (hrc hz)))).differentiableAt (by simp)).hasFDerivAt.comp z
    ((hrs z hz).differentiableAt (by simp)).hasFDerivAt
  change _ = fderiv ℝ (F ∘ u r g) z e - fderiv ℝ F (g z) (d z)
  rw [hder.fderiv, ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ F (u r g z) (planePartial e (u r g) z) - _
  rw [Mollify.commute_weak_partial hw r z (hr hz)]
  simp only [Pi.add_apply, sub_apply, map_sub]
  abel

theorem target_chain_rule : target_chain_rule_type := by
  intro U V F g dx dy hV hgV hF hcg hg
  have hX := target_weak_partial hV hgV hF hcg 1 hg.2.1 hg.2.2.2.1
  have hY := target_weak_partial hV hgV hF hcg I hg.2.2.1 hg.2.2.2.2
  have hL := (hF.continuousOn_fderiv_of_isOpen hV (by simp)).comp hcg hgV
  exact ⟨fun K hK hKU => compact_memLp hK ((hF.continuousOn.comp hcg hgV).mono hKU) 2,
    fun K hK hKU => memLp_apply hK (hL.mono hKU) (hg.2.1 K hK hKU),
    fun K hK hKU => memLp_apply hK (hL.mono hKU) (hg.2.2.1 K hK hKU), hX, hY⟩

private theorem conformal_post_equation {F : OpenPartialHomeomorph ℂ ℂ} {U : Set ℂ}
    {β g : ℂ → ℂ} (hF : ConformalPlaneCoordinate F) (hcg : ContinuousOn g U)
    (hgF : MapsTo g U F.source) (h : PlaneWeakBeltrami U β g) :
    PlaneWeakBeltrami U β (F ∘ g) := by
  obtain ⟨dx, dy, hd, hEq⟩ := h
  refine ⟨_, _, target_chain_rule F.open_source hgF (conformal_smooth hF).1 hcg hd, ?_⟩
  filter_upwards [hEq, ae_restrict_mem hd.2.2.2.1.1.measurableSet (μ := planeArea)] with z hz hzU
  have hdiff := (hF.1 _ (hgF hzU)).differentiableAt (F.open_source.mem_nhds (hgF hzU))
  simp only [QcweakSpec.targetPartial, fderiv_complex hdiff]
  have hbar : wirtingerBar (deriv F (g z) * dx z) (deriv F (g z) * dy z) =
      deriv F (g z) * wirtingerBar (dx z) (dy z) := by unfold wirtingerBar; ring
  have hdz : wirtingerZ (deriv F (g z) * dx z) (deriv F (g z) * dy z) =
      deriv F (g z) * wirtingerZ (dx z) (dy z) := by unfold wirtingerZ; ring
  rw [hbar, hdz, hz]
  ring

theorem conformal_target_equation : conformal_target_equation_type := by
  intro F U β g hF hc hg
  refine ⟨conformal_post_equation hF hc hg, fun h => ?_⟩
  have h' := conformal_post_equation (F := F.symm) ⟨hF.2, hF.1⟩
    (F.continuousOn.comp hc hg) (F.mapsTo.comp hg) h
  exact equation_congr (fun z hz => (F.left_inv (hg hz)).symm) (fun _ _ => rfl) h'

private theorem coordinate_integral {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) (f : ℂ → ℂ) :
    (∫ w in T.target, f w ∂planeArea) =
      ∫ z in T.source, |(fderiv ℝ T z).det| • f (T z) ∂planeArea := by
  rw [← T.image_source_eq_target]
  exact (Change.plane_change T T.source (fderiv ℝ T) T.open_source.measurableSet T.injOn
    (fun _ hz => (coordinate_derivative hT hz).hasFDerivAt.hasFDerivWithinAt)).2.2 f

private theorem local_integrable_pull_mul {T : OpenPartialHomeomorph ℂ ℂ}
    (hT : SmoothPlaneCoordinate T) {f a : ℂ → ℂ}
    (hf : LocallyIntegrableOn f T.target planeArea) (ha : ContinuousOn a T.source) :
    LocallyIntegrableOn (fun z => f (T z) * a z) T.source planeArea := by
  refine (locallyIntegrableOn_iff T.open_source.isLocallyClosed).2 (fun K hKU hK => ?_)
  have himage := hK.image_of_continuousOn (T.continuousOn.mono hKU)
  have hi := hf.integrableOn_compact_subset (T.mapsTo.mono_left hKU).image_subset himage
  have hm := coordinate_memLp hT hK hKU (memLp_one_iff_integrable.2 hi)
  let L : ℂ → ℂ →L[ℝ] ℂ := fun z => ContinuousLinearMap.mul ℝ ℂ (a z)
  have hL : ContinuousOn L K := (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn (ha.mono hKU)
  change Integrable (fun z => f (T z) * a z) (planeArea.restrict K)
  simpa [L, mul_comm] using memLp_one_iff_integrable.1 (memLp_apply hK hL hm)

private theorem dbar_precomp {F P : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F (P z)) (hP : DifferentiableAt ℂ P z) :
    planeDbar (F ∘ P) z = planeDbar F (P z) * star (deriv P z) := by
  let L := fderiv ℝ F (P z)
  let M := fderiv ℝ P z
  have hd := (hF.hasFDerivAt.comp z (hP.restrictScalars ℝ).hasFDerivAt).fderiv
  have hM₁ : M 1 = deriv P z := by simp [M, fderiv_complex hP]
  have hM₂ : M I = deriv P z * I := fderiv_complex hP I
  have hI : I * (deriv P z * I) = -deriv P z := by
    linear_combination deriv P z * Complex.I_sq
  have hA : wirtingerZ (M 1) (M I) = deriv P z := by rw [hM₁, hM₂]; unfold wirtingerZ; rw [hI]; ring
  have hB : wirtingerBar (M 1) (M I) = 0 := by rw [hM₁, hM₂]; unfold wirtingerBar; rw [hI]; ring
  unfold planeDbar planePartial
  rw [hd]
  simpa only [ContinuousLinearMap.comp_apply, hA, hB, mul_zero, zero_add] using (wirtinger_comp L M).2

private theorem dbar_holomorphic_mul {F G : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℂ F z) (hG : DifferentiableAt ℝ G z) :
    planeDbar (fun w => F w * G w) z = F z * planeDbar G z := by
  unfold planeDbar planePartial wirtingerBar
  rw [show (fun w => F w * G w) = F * G from rfl, fderiv_mul (hF.restrictScalars ℝ) hG]
  simp only [add_apply, smul_apply, fderiv_complex hF, mul_one, smul_eq_mul]
  linear_combination (G z * deriv F z / 2) * Complex.I_sq

set_option maxHeartbeats 800000 in
theorem vector_dbar : vector_dbar_type := by
  intro T X ν hT hweak
  classical
  let b := deriv (T.symm : ℂ → ℂ)
  have hB := hT.2.deriv T.open_target
  have hA := hT.1.deriv T.open_source
  have hinv (w : ℂ) (hw : w ∈ T.target) : deriv T (T.symm w) * b w = 1 := by
    have h1 := (hT.1 _ (T.map_target hw)).differentiableAt (T.open_source.mem_nhds (T.map_target hw))
    have h2 := (hT.2 _ hw).differentiableAt (T.open_target.mem_nhds hw)
    have he : (T ∘ T.symm : ℂ → ℂ) =ᶠ[𝓝 w] id :=
      (show ∀ᶠ z in 𝓝 w, z ∈ T.target from T.open_target.mem_nhds hw).mono fun _ hz => T.right_inv hz
    exact ((h1.hasDerivAt.comp w h2.hasDerivAt).congr_of_eventuallyEq he.symm).unique (hasDerivAt_id w)
  have hne : ∀ w ∈ T.source, deriv T w ≠ 0 := fun _ => conformal_deriv_ne_zero hT
  refine ⟨T.open_source, ?_, ?_, ?_⟩
  · change LocallyIntegrableOn (fun z => X (T z) / deriv T z) T.source planeArea
    simp only [div_eq_mul_inv]
    exact local_integrable_pull_mul (conformal_smooth hT) hweak.2.1 (hA.continuousOn.inv₀ hne)
  · exact local_integrable_pull_mul (conformal_smooth hT) hweak.2.2.1
      (hA.continuousOn.star.div hA.continuousOn hne)
  intro φ hφ
  let K := T '' tsupport (φ : ℂ → ℂ)
  have hK : IsCompact K := φ.hasCompactSupport.image_of_continuousOn (T.continuousOn.mono hφ)
  have hKV : K ⊆ T.target := (T.mapsTo.mono_left hφ).image_subset
  -- The inverse Jacobian and the Beltrami factor turn the test into `b² (φ ∘ T⁻¹)`.
  let F : ℂ → ℂ := fun w => b w ^ 2 * φ (T.symm w)
  let ψ := T.target.indicator F
  have hF : ContDiffOn ℝ ∞ F T.target :=
    (((hB.contDiffOn T.open_target).restrict_scalars ℝ).pow 2).mul
      (φ.contDiff.comp_contDiffOn (conformal_smooth hT).2)
  have hψ : support ψ ⊆ K := by
    intro w hw
    have hwt : w ∈ T.target := Set.support_indicator_subset hw
    have hfw : φ (T.symm w) ≠ 0 := by
      intro hn
      exact hw (by simp [ψ, F, hwt, hn])
    exact ⟨T.symm w, subset_tsupport _ hfw, T.right_inv hwt⟩
  have hsupp : tsupport ψ ⊆ K := closure_minimal hψ hK.isClosed
  have hsm : ContDiff ℝ ∞ ψ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ T.target
    · exact (hF.contDiffAt (T.open_target.mem_nhds hw)).congr_of_eventuallyEq
        ((show ∀ᶠ z in 𝓝 w, z ∈ T.target from T.open_target.mem_nhds hw).mono
          fun _ hz => indicator_of_mem hz _)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((show ∀ᶠ z in 𝓝 w, z ∈ Kᶜ from hK.isClosed.isOpen_compl.mem_nhds
          (fun hk => hw (hKV hk))).mono fun _ hz => notMem_support.mp (fun hh => hz (hψ hh)))
  let test : PlaneTest (⊤ : Opens ℂ) ℂ :=
    ⟨ψ, hsm, hK.of_isClosed_subset (isClosed_tsupport _) hsupp, subset_univ _⟩
  have htest := hweak.2.2.2 test (hsupp.trans hKV)
  have hder (w : ℂ) (hw : w ∈ T.target) :
      planeDbar ψ w = b w ^ 2 * (planeDbar φ (T.symm w) * star (b w)) := by
    have he : ψ =ᶠ[𝓝 w] F :=
      (show ∀ᶠ z in 𝓝 w, z ∈ T.target from T.open_target.mem_nhds hw).mono
        fun _ hz => indicator_of_mem hz _
    have hp : planeDbar ψ w = planeDbar F w := by
      unfold planeDbar planePartial
      rw [he.fderiv_eq]
    rw [hp]
    have hf : DifferentiableAt ℂ (fun x => b x ^ 2) w :=
      ((hB w hw).differentiableAt (T.open_target.mem_nhds hw)).pow 2
    have hg : DifferentiableAt ℝ ((φ : ℂ → ℂ) ∘ T.symm) w :=
      (φ.contDiff.differentiable (by simp) _).comp w
        (coordinate_derivative (smooth_symm (conformal_smooth hT)) hw)
    change planeDbar (fun x => b x ^ 2 * ((φ : ℂ → ℂ) ∘ T.symm) x) w = _
    rw [dbar_holomorphic_mul hf hg, dbar_precomp (φ.contDiff.differentiable (by simp) _)
      ((hT.2 w hw).differentiableAt (T.open_target.mem_nhds hw))]
  have hleft :
      (∫ z in T.source, planeBeltramiPull T ν z * φ z ∂planeArea) =
        ∫ w in T.target, ν w * ψ w ∂planeArea := by
    have hh := coordinate_integral (T := T.symm) (smooth_symm (conformal_smooth hT))
      (fun z => planeBeltramiPull T ν z * φ z)
    change (∫ z in T.source, planeBeltramiPull T ν z * φ z ∂planeArea) = _ at hh
    rw [hh]
    apply setIntegral_congr_fun T.open_target.measurableSet
    intro w hw
    dsimp only
    rw [Change.abs_det_complex _ _ ((hT.2 w hw).differentiableAt (T.open_target.mem_nhds hw))]
    have ha : (deriv T (T.symm w))⁻¹ = b w := inv_eq_of_mul_eq_one_right (hinv w hw)
    have hc : star (deriv T (T.symm w)) * star (b w) = 1 := by
      rw [← star_mul', hinv w hw, star_one]
    change (‖b w‖ ^ 2 : ℝ) • _ = _
    simp only [planeBeltramiPull, beltramiPullValue, T.right_inv hw, ψ, F, indicator_of_mem hw,
      div_eq_mul_inv, ha, Complex.real_smul]
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    change b w * star (b w) * (ν w * (star (deriv T (T.symm w)) * b w) * φ (T.symm w)) = _
    linear_combination b w ^ 2 * ν w * φ (T.symm w) * hc
  have hright :
      (∫ z in T.source, planeVectorPull T X z * planeDbar φ z ∂planeArea) =
        ∫ w in T.target, X w * planeDbar ψ w ∂planeArea := by
    have hh := coordinate_integral (T := T.symm) (smooth_symm (conformal_smooth hT))
      (fun z => planeVectorPull T X z * planeDbar φ z)
    change (∫ z in T.source, planeVectorPull T X z * planeDbar φ z ∂planeArea) = _ at hh
    rw [hh]
    apply setIntegral_congr_fun T.open_target.measurableSet
    intro w hw
    dsimp only
    rw [Change.abs_det_complex _ _ ((hT.2 w hw).differentiableAt (T.open_target.mem_nhds hw)), hder w hw]
    have ha : (deriv T (T.symm w))⁻¹ = b w := inv_eq_of_mul_eq_one_right (hinv w hw)
    simp only [planeVectorPull, vectorPullValue, T.right_inv hw, div_eq_mul_inv, ha,
      Complex.real_smul, Complex.ofReal_pow, ← Complex.mul_conj']
    change b w * star (b w) * _ = _
    ring
  change (∫ z in T.source, planeBeltramiPull T ν z * φ z ∂planeArea) =
    -(∫ z in T.source, planeVectorPull T X z * planeDbar φ z ∂planeArea)
  rw [hleft, hright]
  exact htest

end YeChenII.Qcweak
