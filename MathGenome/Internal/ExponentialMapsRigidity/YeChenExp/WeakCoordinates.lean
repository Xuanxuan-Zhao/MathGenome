import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakCoordinates
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Mollify
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

namespace YeChenExp.WeakCoordinates
open Specs.YeChenExp.WeakCoordinates
open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.WeakData (wirtingerBar)

abbrev columns := Specs.YeChenExp.WeakCoordinates.columns

private theorem columns_norm_rotation (x y a : ℂ) :
    ‖columns x y a‖ ^ 2 + ‖columns x y (a * Complex.I)‖ ^ 2 =
      ‖a‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp only [columns, Specs.YeChenExp.WeakCoordinates.columns, Complex.sq_norm,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem conformal_source_energy : conformal_source_energy_type := by
  intro g u dx dy hg _
  rw [← g.image_source_eq_target]
  rw [YeChenExp.conformal_change g.source g.source g hg Subset.rfl
    g.open_source.measurableSet.nullMeasurableSet g.injOn]
  apply setLIntegral_congr_fun g.open_source.measurableSet
  intro z hz
  have hf : HasFDerivAt (g : ℂ → ℂ) _ z :=
    (hg.2 z hz).hasDerivAt.restrictScalars (𝕜 := ℝ)
  have hc (e : ℂ) : fderiv ℝ g z e = deriv (g : ℂ → ℂ) z * e := by
    rw [hf.fderiv]
    simp [mul_comm]
  dsimp only
  rw [hc, hc, mul_one, columns_norm_rotation, ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  ring

theorem spherical_energy_overlap : spherical_energy_overlap_type := by
  intro z w p q hz hw
  rw [sphericalHilbertSchmidtSq_target_inv _ w _ _ hw,
    sphericalHilbertSchmidtSq_source_inv z w p q hz]

private theorem holomorphic_smooth_complex {U : Set ℂ} {h : ℂ → ℂ}
    (hh : D12Complex.HolomorphicOn U h) : ContDiffOn ℂ ∞ h U :=
  DifferentiableOn.contDiffOn (fun z hz => (hh.2 z hz).differentiableWithinAt) hh.1

private def dbar (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  wirtingerBar (fderiv ℝ h z 1) (fderiv ℝ h z Complex.I)

private theorem dbar_mul {h φ : ℂ → ℂ} {z : ℂ}
    (hh : DifferentiableAt ℂ h z) (hφ : DifferentiableAt ℝ φ z) :
    dbar (fun x => h x * φ x) z = h z * dbar φ z := by
  have hd : HasFDerivAt h _ z := hh.hasDerivAt.restrictScalars (𝕜 := ℝ)
  change dbar (h * φ) z = _
  rw [dbar, (hd.mul hφ.hasFDerivAt).fderiv, dbar]
  simp [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar, mul_comm]
  linear_combination (φ z * deriv h z / 2) * Complex.I_mul_I

theorem weak_dbar_holomorphic_mul : weak_dbar_holomorphic_mul_type := by
  intro U h u ν hh hWeak
  obtain ⟨hU, hu, hν, htest⟩ := hWeak
  have hs : ContDiffOn ℝ ∞ h U := (holomorphic_smooth_complex hh).restrict_scalars ℝ
  refine ⟨hU, hu.continuousOn_mul hs.continuousOn hU.isLocallyClosed,
    hν.continuousOn_mul hs.continuousOn hU.isLocallyClosed, ?_⟩
  intro φ hφ
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  let ψ : ℂ → ℂ := fun z => h z * φ z
  have hψ : IsWeakTest U ψ := by
    have hsub : tsupport ψ ⊆ tsupport φ := tsupport_mul_subset_right
    refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_,
      hφc.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hφU⟩
    by_cases hz : z ∈ U
    · exact ((hs.contDiffAt (hU.mem_nhds hz)).mul hφs.contDiffAt)
    · have hzero : φ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
          (show z ∉ tsupport φ from fun e => hz (hφU e))] with w hw
        exact Function.notMem_support.mp (fun e => hw (subset_tsupport _ e))
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (hzero.mono fun w hw => by simp [ψ, show φ w = 0 from hw])
  have hhψ := htest ψ hψ
  change (∫ z in U, ν z * ψ z ∂planeArea) =
    -(∫ z in U, u z * dbar ψ z ∂planeArea) at hhψ
  change (∫ z in U, h z * ν z * φ z ∂planeArea) =
    -(∫ z in U, h z * u z * dbar φ z ∂planeArea)
  calc
    _ = ∫ z in U, ν z * ψ z ∂planeArea := by
      apply setIntegral_congr_fun hU.measurableSet
      intro z hz
      dsimp [ψ]
      ring
    _ = _ := by
      rw [hhψ]
      congr 1
      apply setIntegral_congr_fun hU.measurableSet
      intro z hz
      dsimp [ψ]
      rw [dbar_mul (hh.2 z hz) (hφs.differentiable (by simp) z)]
      ring

private theorem fderiv_apply_zero_off {φ : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport φ) (e : ℂ) :
    fderiv ℝ φ z e = 0 := by
  by_contra h
  exact hz (support_fderiv_subset ℝ (show fderiv ℝ φ z ≠ 0 from
    fun hz' => h (by simp [hz'])))

private theorem classical_partial_pairing {W : Set ℂ} {f φ : ℂ → ℂ} (e : ℂ)
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hφ : IsWeakTest W φ) :
    (∫ z in tsupport φ, fderiv ℝ f z e * φ z ∂planeArea) =
      -(∫ z in tsupport φ, f z * fderiv ℝ φ z e ∂planeArea) := by
  obtain ⟨hφs, hφc, hφW⟩ := hφ
  let K := tsupport φ
  have hr {w : ℂ → ℂ} (hw : ∀ z ∉ K, w z = 0) :
      ∫ z in K, w z ∂planeArea = ∫ z, w z ∂planeArea :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hw
  have hInt {w : ℂ → ℂ} (hw : ContinuousOn w K) (hw0 : ∀ z ∉ K, w z = 0) :
      Integrable w planeArea := by
    have hi := hw.integrableOn_compact hφc (μ := planeArea)
    exact hi.integrable_of_forall_notMem_eq_zero hw0
  have h0 z (hz : z ∉ K) : φ z = 0 :=
    Function.notMem_support.mp fun h => hz (subset_tsupport _ h)
  have h1 z (hz : z ∉ K) : fderiv ℝ φ z e = 0 := fderiv_apply_zero_off hz e
  have hf' : ContinuousOn (fun z => fderiv ℝ f z e) K :=
    (((hf.fderiv_of_isOpen hW (m := 0) (by simp)).continuousOn).clm_apply
      continuousOn_const).mono hφW
  have hφ' : Continuous (fun z => fderiv ℝ φ z e) :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [hr (fun z hz => by simp [h0 z hz]), hr (fun z hz => by simp [h1 z hz])]
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := planeArea)
    (hInt (hf'.mul hφs.continuous.continuousOn) (fun z hz => by simp [h0 z hz]))
    (hInt ((hf.continuousOn.mono hφW).mul hφ'.continuousOn) (fun z hz => by simp [h1 z hz]))
    (hInt ((hf.continuousOn.mono hφW).mul hφs.continuous.continuousOn)
      (fun z hz => by simp [h0 z hz]))
    (fun z hz => (hf.differentiableOn (by simp) z (hφW hz)).differentiableAt
      (hW.mem_nhds (hφW hz)))
    (fun z _ => hφs.differentiable (by simp) z)
  simpa using congrArg (fun x : ℂ => -x) hparts.symm

private theorem tendsto_pairing {ι : Type*} {l : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f φ : ℂ → ℂ}
    (hK : IsCompact K) (hφ : ContinuousOn φ K)
    (hf : IntegrableOn f K planeArea)
    (hF : ∀ᶠ i in l, IntegrableOn (F i) K planeArea)
    (hlim : Tendsto (fun i => eLpNorm (F i - f) 1 (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => ∫ z in K, F i z * φ z ∂planeArea) l
      (𝓝 (∫ z in K, f z * φ z ∂planeArea)) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  have hupper : Tendsto (fun i => ENNReal.ofReal C * eLpNorm (F i - f) 1
      (planeArea.restrict K)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (a := ENNReal.ofReal C)
      (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact Eventually.of_forall fun _ => bot_le
  filter_upwards [hF] with i hi
  rw [← integral_sub (hi.mul_continuousOn hφ hK) (hf.mul_continuousOn hφ hK)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [eLpNorm_one_eq_lintegral_enorm]
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
    dsimp only [Pi.sub_apply]
    rw [← sub_mul, enorm_mul, mul_comm]
    exact mul_le_mul_left (by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal (hC z hz)) _
  · exact (hi.sub hf).aestronglyMeasurable

private theorem locallyL2_locallyIntegrable {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : LocallyL2On U f) : LocallyIntegrableOn f U planeArea := by
  apply (locallyIntegrableOn_iff hU.isLocallyClosed).mpr
  intro K hKU hK
  let : IsFiniteMeasure (planeArea.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private theorem smallRadii_neBot : Mollify.smallRadii.NeBot := by
  unfold Mollify.smallRadii Specs.YeChenExp.Mollify.smallRadii
  rw [Filter.comap_neBot_iff_frequently, Subtype.range_coe_subtype, ← mem_closure_iff_frequently]
  change (0 : ℝ) ∈ closure (Ioi 0)
  simp

private theorem partial_of_local_approximation {U : Set ℂ} {f v : ℂ → ℂ} (e : ℂ)
    (hU : IsOpen U) (hf : LocallyIntegrableOn f U planeArea)
    (hv : LocallyIntegrableOn v U planeArea)
    (happrox : ∀ K, IsCompact K → K ⊆ U →
      ∃ (F : Mollify.Radius → ℂ → ℂ) (W : Mollify.Radius → Set ℂ),
        (∀ᶠ r in Mollify.smallRadii, IsOpen (W r) ∧ K ⊆ W r ∧ ContDiffOn ℝ ∞ (F r) (W r)) ∧
        Tendsto (fun r => eLpNorm (F r - f) 1 (planeArea.restrict K)) Mollify.smallRadii (𝓝 0) ∧
        Tendsto (fun r => eLpNorm ((fun z => fderiv ℝ (F r) z e) - v) 1
          (planeArea.restrict K)) Mollify.smallRadii (𝓝 0)) :
    HasWeakPartialOn U e f v := by
  refine ⟨hU, hf, hv, ?_⟩
  intro φ hφ
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  let K := tsupport φ
  obtain ⟨F, W, hs, hlim, hdlim⟩ := happrox K hφc hφU
  have hvpair := tendsto_pairing (K := K) hφc hφs.continuous.continuousOn
    (hv.integrableOn_compact_subset hφU hφc) (by
      filter_upwards [hs] with r hr
      exact (((hr.2.2.fderiv_of_isOpen hr.1 (m := 0) (by simp)).continuousOn.clm_apply
        continuousOn_const).mono hr.2.1).integrableOn_compact hφc) hdlim
  have hφ' : Continuous (fun z => fderiv ℝ φ z e) :=
    (hφs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hfpair := tendsto_pairing (K := K) hφc hφ'.continuousOn
    (hf.integrableOn_compact_subset hφU hφc) (by
      filter_upwards [hs] with r hr
      exact (hr.2.2.continuousOn.mono hr.2.1).integrableOn_compact hφc) hlim
  have := smallRadii_neBot
  have heq : (fun r => ∫ z in K, fderiv ℝ (F r) z e * φ z ∂planeArea) =ᶠ[Mollify.smallRadii]
      fun r => -(∫ z in K, F r z * fderiv ℝ φ z e ∂planeArea) := by
    filter_upwards [hs] with r hr
    exact classical_partial_pairing e hr.1 hr.2.2 ⟨hφs, hφc, hr.2.1⟩
  convert tendsto_nhds_unique hvpair (hfpair.neg.congr' heq.symm) using 1
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro z hz
      rw [Function.notMem_support.mp (fun h => hz (subset_tsupport _ h)), mul_zero]
    · intro z hz
      rw [Function.notMem_support.mp (fun h => hz (hφU (subset_tsupport _ h))), mul_zero]
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro z hz
      rw [fderiv_apply_zero_off hz, mul_zero]
    · intro z hz
      rw [fderiv_apply_zero_off (fun h => hz (hφU h)), mul_zero]

private theorem measure_bound_of_jacobian {g : ℂ → ℂ} {K : Set ℂ}
    (hK : MeasurableSet K) (hg : AEMeasurable g (planeArea.restrict K))
    (hd : ∀ z ∈ K, HasFDerivWithinAt g (fderiv ℝ g z) K z)
    (hi : InjOn g K) {δ : ℝ} (hδ : 0 < δ)
    (hJac : ∀ z ∈ K, δ ≤ |(fderiv ℝ g z).det|) :
    (planeArea.restrict K).map g ≤ (ENNReal.ofReal δ)⁻¹ • planeArea.restrict (g '' K) := by
  refine Measure.le_iff.mpr fun A hA => ?_

  let χ : ℂ → ℝ≥0∞ := A.indicator 1
  have hχ : Measurable χ := measurable_const.indicator hA
  have h1 (μ : Measure ℂ) : ∫⁻ y, χ y ∂μ = μ A := lintegral_indicator_one hA
  have hδ₀ : ENNReal.ofReal δ ≠ 0 := by simp [hδ.not_ge]
  have hdensity : ENNReal.ofReal δ * (planeArea.restrict K).map g A ≤
      planeArea.restrict (g '' K) A := by
    rw [← h1 ((planeArea.restrict K).map g), ← h1 (planeArea.restrict (g '' K)),
      lintegral_map' hχ.aemeasurable hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_image_eq_lintegral_abs_det_fderiv_mul planeArea hK hd hi χ]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := planeArea) hK] with z hz
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hJac z hz)) _
  change _ ≤ (ENNReal.ofReal δ)⁻¹ * planeArea.restrict (g '' K) A
  calc
    _ = (ENNReal.ofReal δ)⁻¹ * (ENNReal.ofReal δ * (planeArea.restrict K).map g A) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hδ₀ ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := mul_le_mul_right hdensity _


private theorem compact_map_bound {g : ℂ → ℂ} {K U : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ U) (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hdet : ∀ z ∈ U, (fderiv ℝ g z).det ≠ 0)
    (hinj : ∀ z ∈ K, ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ InjOn g W) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (planeArea.restrict K).map g ≤ C • planeArea.restrict (g '' K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp, by simp⟩
  have hcont : ContinuousOn (fun z => |(fderiv ℝ g z).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hg.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.mono hKU)).abs
  obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hcont
  let δ : ℝ := |(fderiv ℝ g x).det|
  have hδ : 0 < δ := abs_pos.mpr (hdet x (hKU hx))
  choose W hW hmem hi using (fun z : K => hinj z z.property)
  have hcov : K ⊆ ⋃ z : K, W z := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hmem ⟨z,hz⟩⟩
  obtain ⟨J, hJ⟩ := hK.elim_finite_subcover W hW hcov
  let T := fun j : K => K ∩ W j
  have hTm j : MeasurableSet (T j) := hK.measurableSet.inter (hW j).measurableSet
  have hmeas : AEMeasurable g (planeArea.restrict K) :=
    (hg.continuousOn.mono hKU).aemeasurable hK.measurableSet
  have hb j : (planeArea.restrict (T j)).map g ≤
      (ENNReal.ofReal δ)⁻¹ • planeArea.restrict (g '' K) := by
    apply (measure_bound_of_jacobian (hTm j)
      ((hg.continuousOn.mono (inter_subset_left.trans hKU)).aemeasurable (hTm j))
      (fun z hz => ((hg.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hKU hz.1))).hasFDerivAt.hasFDerivWithinAt)
      ((hi j).mono inter_subset_right) hδ (fun z hz => hmin hz.1)).trans
    intro A
    simpa only [Measure.smul_apply, smul_eq_mul] using
      mul_le_mul_right (Measure.restrict_mono (image_mono (f := g)
        (inter_subset_left : T j ⊆ K)) (le_rfl : planeArea ≤ planeArea) A)
          (ENNReal.ofReal δ)⁻¹
  refine ⟨(J.card : ℝ≥0∞) * (ENNReal.ofReal δ)⁻¹,
    ENNReal.mul_ne_top (by simp) (by simp [hδ.not_ge]), ?_⟩
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable hmeas hA, Measure.restrict_apply' hK.measurableSet]
  have hs : g ⁻¹' A ∩ K ⊆ ⋃ j ∈ J, g ⁻¹' A ∩ T j := by
    intro z hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp (hJ hz.2)
    exact mem_iUnion₂.mpr ⟨j, hj, hz.1, hz.2, hzj⟩
  calc
    _ ≤ planeArea (⋃ j ∈ J, g ⁻¹' A ∩ T j) := measure_mono hs
    _ ≤ ∑ j ∈ J, planeArea (g ⁻¹' A ∩ T j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J, (ENNReal.ofReal δ)⁻¹ * planeArea.restrict (g '' K) A := by
      apply Finset.sum_le_sum
      intro j _
      have hm : AEMeasurable g (planeArea.restrict (T j)) :=
        hmeas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
      rw [← Measure.restrict_apply' (hTm j), ← Measure.map_apply_of_aemeasurable hm hA]
      exact hb j A
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

private theorem compact_pullback_Lp {g v : ℂ → ℂ} {K : Set ℂ} {p C : ℝ≥0∞}
    (hg : AEMeasurable g (planeArea.restrict K)) (hC : C ≠ ⊤)
    (hbound : (planeArea.restrict K).map g ≤ C • planeArea.restrict (g '' K))
    (hv : MemLp v p (planeArea.restrict (g '' K))) :
    MemLp (v ∘ g) p (planeArea.restrict K) ∧
      eLpNorm (v ∘ g) p (planeArea.restrict K) ≤
        C ^ ((1 / p).toReal) * eLpNorm v p (planeArea.restrict (g '' K)) := by
  have hm := (hv.smul_measure hC).mono_measure hbound
  exact ⟨hm.comp_of_map hg, by
    rw [← eLpNorm_map_measure hm.aestronglyMeasurable hg]
    exact (eLpNorm_mono_measure v hbound).trans (by simpa only [smul_eq_mul] using eLpNorm_smul_measure_le C v p (planeArea.restrict (g '' K)))⟩

private theorem mollify_locally_L1 {U K : Set ℂ} {v : ℂ → ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hv : LocallyIntegrableOn v U planeArea) :
    Tendsto (fun r => eLpNorm (Mollify.localSmooth U r v - v) 1 (planeArea.restrict K))
      Mollify.smallRadii (𝓝 0) :=
  Mollify.tendsto_local_lp le_rfl (by simp) hU
    (fun _ hA hAU => memLp_one_iff_integrable.mpr (hv.integrableOn_compact_subset hAU hA))
    K hK hKU

private theorem tendsto_uniform_L1 {ι : Type*} {l : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ}
    (hK : IsCompact K) (hf : ContinuousOn f K)
    (hF : ∀ᶠ i in l, ContinuousOn (F i) K)
    (ht : TendstoUniformlyOn F f l K) :
    Tendsto (fun i => eLpNorm (F i - f) 1 (planeArea.restrict K)) l (𝓝 0) := by
  have hfin : planeArea K ≠ ⊤ := hK.measure_lt_top.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hfin hε.ne'
  filter_upwards [hF, Metric.tendstoUniformlyOn_iff.mp ht η (by exact_mod_cast hη)] with i hi hib
  rw [eLpNorm_one_eq_lintegral_enorm ((hi.sub hf).aestronglyMeasurable hK.measurableSet)]
  calc
    _ ≤ ∫⁻ _ : ℂ, (η : ℝ≥0∞) ∂planeArea.restrict K := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
      have hd : ‖F i z - f z‖ ≤ (η : ℝ) := by
        simpa [dist_eq_norm, norm_sub_rev] using (hib z hz).le
      simpa [← ofReal_norm] using ENNReal.ofReal_le_ofReal hd
    _ ≤ ε := by simpa [Measure.restrict_apply_univ] using hηε.le

private theorem dbar_chain_holomorphic {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f (g z)) (hg : DifferentiableAt ℂ g z) :
    dbar (f ∘ g) z = dbar f (g z) * starRingEnd ℂ (deriv g z) := by
  have hd : HasFDerivAt g _ z := hg.hasDerivAt.restrictScalars (𝕜 := ℝ)
  have hD := hf.hasFDerivAt.comp z hd
  rw [dbar, hD.fderiv, dbar]
  let A := fderiv ℝ f (g z)
  let a := deriv g z
  change wirtingerBar (A (1 * a)) (A (Complex.I * a)) =
    wirtingerBar (A 1) (A Complex.I) * starRingEnd ℂ a
  have expand (v : ℂ) : A v = v.re • A 1 + v.im • A Complex.I := by
    have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
      simp [Complex.real_smul]
    conv_lhs => rw [← hv, map_add, map_smul, map_smul]
  rw [one_mul, expand a, expand (Complex.I * a)]
  have hconj : starRingEnd ℂ a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hconj]
  simp [Specs.YeChenExp.WeakData.wirtingerBar, Complex.mul_re, Complex.mul_im,
    Complex.real_smul]
  linear_combination ((a.im : ℂ) * A Complex.I / 2) * (Complex.I_sq)

private theorem classical_dbar_pairing {W : Set ℂ} {f φ : ℂ → ℂ}
    (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (hφ : IsWeakTest W φ) :
    (∫ z in tsupport φ, dbar f z * φ z ∂planeArea) =
      -(∫ z in tsupport φ, f z * dbar φ z ∂planeArea) := by
  let K := tsupport φ
  have hA (e : ℂ) : IntegrableOn (fun z => fderiv ℝ f z e * φ z) K planeArea := by
    refine ContinuousOn.integrableOn_compact hφ.2.1 ?_
    exact (((hf.fderiv_of_isOpen hW (m := 0) (by simp)).continuousOn.clm_apply
      continuousOn_const).mono hφ.2.2).mul hφ.1.continuous.continuousOn
  have hB (e : ℂ) : IntegrableOn (fun z => f z * fderiv ℝ φ z e) K planeArea :=
    ((hf.continuousOn.mono hφ.2.2).mul
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn)
        |>.integrableOn_compact hφ.2.1
  have hleft z : dbar f z * φ z =
      (1 / 2 : ℂ) * (fderiv ℝ f z 1 * φ z) +
      (Complex.I / 2) * (fderiv ℝ f z Complex.I * φ z) := by
    simp only [dbar, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
    ring
  have hright z : f z * dbar φ z =
      (1 / 2 : ℂ) * (f z * fderiv ℝ φ z 1) +
      (Complex.I / 2) * (f z * fderiv ℝ φ z Complex.I) := by
    simp only [dbar, wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
    ring
  simp_rw [hleft, hright]
  rw [integral_add ((hA 1).const_mul _) ((hA Complex.I).const_mul _),
    integral_add ((hB 1).const_mul _) ((hB Complex.I).const_mul _)]
  simp_rw [integral_const_mul]
  rw [classical_partial_pairing 1 hW hf hφ, classical_partial_pairing Complex.I hW hf hφ]
  ring

private theorem bounded_multiplier_L1 {ι : Type*} {l : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f m : ℂ → ℂ}
    (hK : IsCompact K) (hm : ContinuousOn m K)
    (hf : IntegrableOn f K planeArea)
    (hF : ∀ᶠ i in l, IntegrableOn (F i) K planeArea)
    (hlim : Tendsto (fun i => eLpNorm (F i - f) 1 (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((fun z => F i z * m z) - (fun z => f z * m z)) 1
      (planeArea.restrict K)) l (𝓝 0) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hm
  have hupper : Tendsto (fun i => ENNReal.ofReal C * eLpNorm (F i - f) 1
      (planeArea.restrict K)) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hlim (a := ENNReal.ofReal C)
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hF] with i hi
  rw [eLpNorm_one_eq_lintegral_enorm
    (((hi.mul_continuousOn hm hK).sub (hf.mul_continuousOn hm hK)).aestronglyMeasurable),
    eLpNorm_one_eq_lintegral_enorm (hi.sub hf).aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
  simp only [Pi.sub_apply, ← sub_mul, enorm_mul]
  rw [mul_comm]
  exact mul_le_mul_left (by simpa [ofReal_norm] using ENNReal.ofReal_le_ofReal (hC z hz)) _


private theorem compact_integrable_pullback {g v : ℂ → ℂ} {K : Set ℂ} {C : ℝ≥0∞}
    (hg : AEMeasurable g (planeArea.restrict K)) (hC : C ≠ ⊤)
    (hbound : (planeArea.restrict K).map g ≤ C • planeArea.restrict (g '' K))
    (hv : IntegrableOn v (g '' K) planeArea) :
    IntegrableOn (v ∘ g) K planeArea :=
  memLp_one_iff_integrable.mp (compact_pullback_Lp hg hC hbound
    (memLp_one_iff_integrable.mpr hv)).1

private theorem tendsto_compact_L1_pullback {ι : Type*} {l : Filter ι} {g v : ℂ → ℂ}
    {F : ι → ℂ → ℂ} {K : Set ℂ} {C : ℝ≥0∞}
    (hg : AEMeasurable g (planeArea.restrict K)) (hC : C ≠ ⊤)
    (hbound : (planeArea.restrict K).map g ≤ C • planeArea.restrict (g '' K))
    (hv : IntegrableOn v (g '' K) planeArea)
    (hF : ∀ᶠ i in l, IntegrableOn (F i) (g '' K) planeArea)
    (ht : Tendsto (fun i => eLpNorm (F i - v) 1 (planeArea.restrict (g '' K))) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i ∘ g - v ∘ g) 1 (planeArea.restrict K)) l (𝓝 0) := by
  have hupper : Tendsto (fun i => C * eLpNorm (F i - v) 1
      (planeArea.restrict (g '' K))) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ht (a := C) (Or.inr hC)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hF] with i hi
  change eLpNorm ((F i - v) ∘ g) 1 _ ≤ _
  simpa using (compact_pullback_Lp hg hC hbound (memLp_one_iff_integrable.mpr (hi.sub hv))).2

theorem weak_dbar_pullback : weak_dbar_pullback_type := by
  intro U V g u ν hg hUV hreg hu hweak
  obtain ⟨hV, hui, hνi, _⟩ := (show HasWeakDbarOn V u ν from hweak)
  have hgs : ContDiffOn ℝ ∞ g U := (holomorphic_smooth_complex hg).restrict_scalars ℝ
  have hgc : ContinuousOn g U := hgs.continuousOn
  have hphase : ContinuousOn (fun z => starRingEnd ℂ (deriv g z)) U :=
    Complex.continuous_conj.comp_continuousOn
      ((holomorphic_smooth_complex hg).continuousOn_deriv_of_isOpen hg.1 (by simp))
  have hdet z (hz : z ∈ U) : (fderiv ℝ g z).det ≠ 0 := by
    rw [show (fderiv ℝ g z).det = ‖deriv g z‖ ^ 2 from
      D12Complex.ConformalArea.real_jacobian U g hg z hz]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hreg z hz))
  have hinj z (hz : z ∈ U) : ∃ W : Set ℂ, IsOpen W ∧ z ∈ W ∧ InjOn g W := by
    have ha := (DifferentiableOn.analyticOnNhd
      (fun x hx => (hg.2 x hx).differentiableWithinAt) hg.1) z hz
    let e := (ha.hasStrictDerivAt.hasStrictFDerivAt_equiv (hreg z hz)).toOpenPartialHomeomorph g
    exact ⟨e.source, e.open_source, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, e.injOn⟩
  have hKdata (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
      IsCompact (g '' K) ∧ g '' K ⊆ V ∧
        AEMeasurable g (planeArea.restrict K) ∧
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
          (planeArea.restrict K).map g ≤ C • planeArea.restrict (g '' K) :=
    ⟨hK.image_of_continuousOn (hgc.mono hKU), ((hUV.mono hKU Subset.rfl).image_subset),
      (hgc.mono hKU).aemeasurable hK.measurableSet,
      compact_map_bound hK hKU hg.1 hgs hdet (fun z hz => hinj z (hKU hz))⟩
  let v : ℂ → ℂ := fun z => ν (g z) * starRingEnd ℂ (deriv g z)
  have hf : LocallyIntegrableOn (u ∘ g) U planeArea :=
    (hu.comp hgc hUV).locallyIntegrableOn hg.1.measurableSet
  have hv : LocallyIntegrableOn v U planeArea := by
    refine (locallyIntegrableOn_iff hg.1.isLocallyClosed).mpr fun K hKU hK => ?_
    obtain ⟨hKg, hKV, hgm, C, hC, hb⟩ := hKdata K hK hKU
    exact (compact_integrable_pullback hgm hC hb
      (hνi.integrableOn_compact_subset hKV hKg)).mul_continuousOn (hphase.mono hKU) hK
  refine ⟨hg.1, hf, hv, ?_⟩
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K ⊆ U := hφ.2.2
  obtain ⟨hKg, hKV, hgm, C, hC, hb⟩ := hKdata K hK hKU
  let W (r : Mollify.Radius) := U ∩ g ⁻¹' Mollify.innerDomain V r
  let F (r : Mollify.Radius) := Mollify.localSmooth V r u ∘ g
  let N (r : Mollify.Radius) := Mollify.localSmooth V r ν ∘ g
  have hW (r : Mollify.Radius) : IsOpen (W r) :=
    hgc.isOpen_inter_preimage hg.1 (Mollify.isOpen_innerDomain V r)
  have hs : ∀ᶠ r in Mollify.smallRadii, K ⊆ W r := by
    filter_upwards [Mollify.eventually_subset_innerDomain hV hKg hKV] with r hr z hz
    exact ⟨hKU hz, hr (mem_image_of_mem g hz)⟩
  have hsm (r : Mollify.Radius) : ContDiffOn ℝ ∞ (F r) (W r) :=
    (Mollify.smooth_locally_integrable hV hui r).comp (hgs.mono inter_subset_left)
      (fun _ hz => hz.2)
  have hsmν (r : Mollify.Radius) : ContDiffOn ℝ ∞ (N r) (W r) :=
    (Mollify.smooth_locally_integrable hV hνi r).comp (hgs.mono inter_subset_left)
      (fun _ hz => hz.2)
  have hνK : IntegrableOn (ν ∘ g) K planeArea :=
    compact_integrable_pullback hgm hC hb (hνi.integrableOn_compact_subset hKV hKg)
  have hNr : ∀ᶠ r in Mollify.smallRadii, IntegrableOn (N r) K planeArea := by
    filter_upwards [hs] with r hr
    exact ((hsmν r).continuousOn.mono hr).integrableOn_compact hK
  have hn := tendsto_compact_L1_pullback hgm hC hb (hνi.integrableOn_compact_subset hKV hKg)
    (by
      filter_upwards [Mollify.eventually_subset_innerDomain hV hKg hKV] with r hr
      exact ContinuousOn.integrableOn_compact hKg
        ((Mollify.smooth_locally_integrable hV hνi r).continuousOn.mono hr))
    (mollify_locally_L1 hV hKg hKV hνi)
  have hdlim : Tendsto (fun r => eLpNorm (dbar (F r) - v) 1 (planeArea.restrict K))
      Mollify.smallRadii (𝓝 0) := by
    apply (bounded_multiplier_L1 hK (hphase.mono hKU) hνK hNr hn).congr'
    filter_upwards [hs] with r hr
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
    have hzW := hr hz
    simp only [Pi.sub_apply]
    congr 1
    rw [show dbar (F r) z = dbar (Mollify.localSmooth V r u) (g z) *
        starRingEnd ℂ (deriv g z) from
      dbar_chain_holomorphic
        (((Mollify.smooth_locally_integrable hV hui r).differentiableOn (by simp)).differentiableAt
          ((Mollify.isOpen_innerDomain V r).mem_nhds hzW.2)) (hg.2 z hzW.1)]
    rw [show dbar (Mollify.localSmooth V r u) (g z) = Mollify.localSmooth V r ν (g z) from
      Mollify.commute_weak_dbar hweak r (g z) hzW.2]
    rfl
  have hFt : TendstoUniformlyOn F (u ∘ g) Mollify.smallRadii K :=
    ((Mollify.tendsto_uniformly_on_compacts hV hu (g '' K) hKg hKV).comp g)
      |>.mono (fun z hz => mem_image_of_mem g hz)
  have hlim := tendsto_uniform_L1 hK ((hu.comp hgc hUV).mono hKU)
    (hs.mono fun r hr => (hsm r).continuousOn.mono hr) hFt
  have htestD : Continuous (dbar φ) :=
    (((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const).add
      (continuous_const.mul ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)))
        |>.div_const 2
  have hvpair := tendsto_pairing hK hφ.1.continuous.continuousOn
    (hv.integrableOn_compact_subset hKU hK)
    (by
      filter_upwards [hs] with r hr
      have hDr := ((hsm r).fderiv_of_isOpen (hW r) (m := 0) (by simp)).continuousOn
      exact (((hDr.clm_apply continuousOn_const).add
        (continuousOn_const.mul (hDr.clm_apply continuousOn_const))).div_const 2
          |>.mono hr).integrableOn_compact hK) hdlim
  have hfpair := tendsto_pairing hK htestD.continuousOn
    (hf.integrableOn_compact_subset hKU hK)
    (hs.mono fun r hr => ((hsm r).continuousOn.mono hr).integrableOn_compact hK) hlim
  have := smallRadii_neBot
  have heq : (fun r => ∫ z in K, dbar (F r) z * φ z ∂planeArea) =ᶠ[Mollify.smallRadii]
      fun r => -(∫ z in K, F r z * dbar φ z ∂planeArea) :=
    hs.mono fun r hr => classical_dbar_pairing (hW r) (hsm r) ⟨hφ.1, hK, hr⟩
  change (∫ z in U, v z * φ z ∂planeArea) = -(∫ z in U, (u ∘ g) z * dbar φ z ∂planeArea)
  convert tendsto_nhds_unique hvpair (hfpair.neg.congr' heq.symm) using 1
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro z hz
      rw [Function.notMem_support.mp (fun h => hz (subset_tsupport _ h)), mul_zero]
    · intro z hz
      rw [Function.notMem_support.mp (fun h => hz (hKU (subset_tsupport _ h))), mul_zero]
  · have hD z (hz : z ∉ K) : dbar φ z = 0 := by
      simp [dbar, Specs.YeChenExp.WeakData.wirtingerBar, fderiv_apply_zero_off hz]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro z hz
      rw [hD z hz, mul_zero]
    · intro z hz
      rw [hD z (fun h => hz (hKU h)), mul_zero]


private theorem weak_dbar_congr {U : Set ℂ} {f f' v v' : ℂ → ℂ}
    (h : HasWeakDbarOn U f v) (hf : EqOn f f' U) (hv : EqOn v v' U) :
    HasWeakDbarOn U f' v' := by
  obtain ⟨hU, hfi, hvi, htest⟩ := h
  refine ⟨hU, hfi.congr (ae_restrict_of_forall_mem hU.measurableSet hf),
    hvi.congr (ae_restrict_of_forall_mem hU.measurableSet hv), ?_⟩
  intro φ hφ
  calc
    _ = ∫ z in U, v z * φ z ∂planeArea :=
      setIntegral_congr_fun hU.measurableSet fun z hz => by rw [← hv hz]
    _ = _ := (htest φ hφ).trans (congrArg Neg.neg
      (setIntegral_congr_fun hU.measurableSet fun z hz => by rw [hf hz]))

theorem weak_vector_transition : weak_vector_transition_type := by
  intro U V g u ν hg hUV hreg hu hν
  have hdiff : DifferentiableOn ℂ g U := fun z hz => (hg.2 z hz).differentiableWithinAt
  have hh : D12Complex.HolomorphicOn U (fun z => (deriv g z)⁻¹) :=
    ⟨hg.1, fun z hz => ((hdiff.deriv hg.1).differentiableAt (hg.1.mem_nhds hz)).inv (hreg z hz)⟩
  refine weak_dbar_congr (weak_dbar_holomorphic_mul hh
    (weak_dbar_pullback hg hUV hreg hu hν)) ?_ ?_
  · intro z _
    simp [div_eq_mul_inv, mul_comm]
  · intro z _
    simp [Specs.YeChenExp.Field.pullback, div_eq_mul_inv]
    ring

theorem weak_sphere_vector_overlap : weak_sphere_vector_overlap_type := by
  intro V ν hcont hw
  let U : Set ℂ := {0}ᶜ
  have hhol : D12Complex.HolomorphicOn U (fun z : ℂ => z⁻¹) :=
    ⟨isOpen_compl_singleton, fun z hz => (hasDerivAt_inv (show z ≠ 0 from hz)).differentiableAt⟩
  have hn (z : ℂ) (hz : z ∈ U) : deriv (fun z : ℂ => z⁻¹) z ≠ 0 := by
    rw [(hasDerivAt_inv (show z ≠ 0 from hz)).deriv]
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz))
  refine weak_dbar_congr (weak_vector_transition hhol (mapsTo_univ _ _) hn hcont.continuousOn hw) ?_ ?_
  · intro z hz
    have hnz : z ≠ 0 := hz
    dsimp only
    rw [(hasDerivAt_inv hnz).deriv]
    simp [Specs.YeChenExp.WeakData.vectorInChart, hnz, div_eq_mul_inv, mul_comm]
  · intro z _
    rfl


private theorem continuousOn_memLp_top {E : Type*} [NormedAddCommGroup E]
    {K : Set ℂ} {f : ℂ → E} (hK : IsCompact K) (hf : ContinuousOn f K) :
    MemLp f ⊤ (planeArea.restrict K) := by
  have : IsFiniteMeasure (planeArea.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    (ae_restrict_of_forall_mem hK.measurableSet hC)

private theorem tendsto_add_L1 {ι : Type*} {l : Filter ι} {μ : Measure ℂ}
    {F G : ι → ℂ → ℂ}
    (htF : Tendsto (fun i => eLpNorm (F i) 1 μ) l (𝓝 0))
    (htG : Tendsto (fun i => eLpNorm (G i) 1 μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (F i + G i) 1 μ) l (𝓝 0) := by
  have ht : Tendsto (fun i => eLpNorm (F i) 1 μ + eLpNorm (G i) 1 μ) l (𝓝 0) := by
    simpa using htF.add htG
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
    (Eventually.of_forall fun _ => eLpNorm_add_le le_rfl)

private theorem uniform_comp_on_compact {ι : Type*} {l : Filter ι}
    {K V : Set ℂ} {F : ι → ℂ → ℂ} {u : ℂ → ℂ}
    {E : Type*} [PseudoMetricSpace E] {h : ℂ → E} (hV : IsOpen V)
    (hK : IsCompact K) (hu : ContinuousOn u K) (hmap : MapsTo u K V)
    (hh : ContinuousOn h V) (ht : TendstoUniformlyOn F u l K) :
    (∀ᶠ i in l, MapsTo (F i) K V) ∧
      TendstoUniformlyOn (fun i => h ∘ F i) (h ∘ u) l K := by
  have hA := hK.image_of_continuousOn hu
  obtain ⟨R, hR, hsub⟩ := hA.exists_cthickening_subset_open hV hmap.image_subset
  have hcr := hA.cthickening (r := R)
  have hm := (Metric.tendstoUniformlyOn_iff.mp ht R hR).mono fun i hi z hz =>
    hsub (Metric.mem_cthickening_of_dist_le (F i z) (u z) _ _ (mem_image_of_mem u hz)
      (by simpa only [dist_comm (F i z) (u z)] using (hi z hz).le))
  refine ⟨hm, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hUC := hcr.uniformContinuousOn_of_continuous (hh.mono hsub)
  obtain ⟨δ, hδ, hδe⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht (min δ R) (lt_min hδ hR)] with i hi z hz
  have hzA := mem_image_of_mem u hz
  have hh₀ := Metric.mem_cthickening_of_dist_le (F i z) (u z) R (u '' K) hzA
    (by simpa only [dist_comm (F i z) (u z)] using (le_of_lt ((hi z hz).trans_le (min_le_right δ R))))
  exact hδe _ (Metric.self_subset_cthickening _ hzA) _ hh₀
    ((hi z hz).trans_le (min_le_left _ _))

private theorem aesm_apply {μ : Measure ℂ} {A : ℂ → ℂ →L[ℝ] ℂ} {v : ℂ → ℂ}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun z => A z (v z)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable₂ hA hv

private theorem apply_Lp_on_compact {K : Set ℂ} {p : ℝ≥0∞}
    {A : ℂ → ℂ →L[ℝ] ℂ} {v : ℂ → ℂ}
    (hK : IsCompact K) (hA : ContinuousOn A K) (hv : MemLp v p (planeArea.restrict K)) :
    MemLp (fun z => A z (v z)) p (planeArea.restrict K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA
  exact hv.of_le_mul (aesm_apply (hA.aestronglyMeasurable hK.measurableSet) hv.aestronglyMeasurable)
    (ae_restrict_of_forall_mem hK.measurableSet fun z hz =>
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hC z hz) (norm_nonneg _)))

private theorem tendsto_apply_L1 {ι : Type*} {l : Filter ι} {K : Set ℂ}
    {A : ℂ → ℂ →L[ℝ] ℂ} {B : ι → ℂ → ℂ →L[ℝ] ℂ}
    {v : ℂ → ℂ} {F : ι → ℂ → ℂ}
    (hK : IsCompact K) (hA : ContinuousOn A K)
    (hB : ∀ᶠ i in l, ContinuousOn (B i) K)
    (hv : MemLp v 1 (planeArea.restrict K)) (hF : ∀ᶠ i in l, MemLp (F i) 1 (planeArea.restrict K))
    (hBt : TendstoUniformlyOn B A l K)
    (hFt : Tendsto (fun i => eLpNorm (F i - v) 1 (planeArea.restrict K)) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm ((fun z => B i z (F i z)) - (fun z => A z (v z))) 1
      (planeArea.restrict K)) l (𝓝 0) := by
  let μ := planeArea.restrict K
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA
  have hBa : ∀ᶠ i in l, ∀ z ∈ K, ‖B i z‖ ≤ C + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hBt 1 zero_lt_one] with i hi z hz
    have htmp : ‖B i z - A z‖ ≤ 1 := by simpa [dist_eq_norm, norm_sub_rev] using (hi z hz).le
    calc
      _ = ‖(A z) + (B i z - A z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖A z‖ + ‖B i z - A z‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hC z hz) htmp
  have hfirst : Tendsto (fun i => eLpNorm (fun z => B i z (F i z - v z)) 1 μ) l (𝓝 0) := by
    have hupper : Tendsto (fun i => ENNReal.ofReal (C + 1) * eLpNorm (F i - v) 1 μ) l (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hFt (a := ENNReal.ofReal (C + 1))
        (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hB, hBa, hF] with i hBi hbound hFi
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (aesm_apply (hBi.aestronglyMeasurable hK.measurableSet) (hFi.sub hv).aestronglyMeasurable)
      (ae_restrict_of_forall_mem hK.measurableSet fun z hz =>
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hbound z hz) (norm_nonneg _))) 1
  have hsecond : Tendsto (fun i => eLpNorm (fun z => (B i z - A z) (v z)) 1 μ) l (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hv.eLpNorm_lt_top.ne hε.ne'
    filter_upwards [hB, Metric.tendstoUniformlyOn_iff.mp hBt η (by exact_mod_cast hη)] with i hBi hi
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (aesm_apply ((hBi.sub hA).aestronglyMeasurable hK.measurableSet) hv.aestronglyMeasurable)
      (ae_restrict_of_forall_mem hK.measurableSet fun z hz =>
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (show ‖B i z - A z‖ ≤ (η : ℝ) by simpa [dist_eq_norm, norm_sub_rev] using (hi z hz).le)
          (norm_nonneg _))) 1).trans (by simpa using hηε.le)
  apply (tendsto_add_L1 hfirst hsecond).congr
  intro i
  congr 1
  ext z
  simp only [Pi.add_apply, Pi.sub_apply, map_sub, sub_apply]
  abel


theorem weak_target_chain : weak_target_chain_type := by
  intro U V h u dx dy hV hh hmap hu hgrad
  have hx := hgrad.2.2.2.1
  have hy := hgrad.2.2.2.2
  have hU := hx.1
  have hui := hx.2.1
  let A := fun z => fderiv ℝ h (u z)
  have hA₀ : ContinuousOn (fderiv ℝ h) V :=
    (hh.fderiv_of_isOpen hV (m := 0) (by simp)).continuousOn
  have hA : ContinuousOn A U := hA₀.comp hu hmap
  have hc : ContinuousOn (h ∘ u) U := hh.continuousOn.comp hu hmap
  have hLp : LocallyL2On U (h ∘ u) := by
    intro K hK hKU
    have : IsFiniteMeasure (planeArea.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact (continuousOn_memLp_top hK (hc.mono hKU)).mono_exponent le_top
  have hLp' {v : ℂ → ℂ} (hv : LocallyL2On U v) : LocallyL2On U (fun z => A z (v z)) :=
    fun K hK hKU => apply_Lp_on_compact hK (hA.mono hKU) (hv K hK hKU)
  have he (e : ℂ) (v : ℂ → ℂ) (hv : LocallyL2On U v) (hwe : HasWeakPartialOn U e u v) :
      HasWeakPartialOn U e (h ∘ u) (fun z => A z (v z)) := by
    apply partial_of_local_approximation e hU (hc.locallyIntegrableOn hU.measurableSet)
      (locallyL2_locallyIntegrable hU (hLp' hv))
    intro K hK hKU
    let S (r : Mollify.Radius) := Mollify.localSmooth U r u
    let P (r : Mollify.Radius) := Mollify.localSmooth U r v
    let W (r : Mollify.Radius) := Mollify.innerDomain U r ∩ S r ⁻¹' V
    have hsm r : ContDiffOn ℝ ∞ (S r) (Mollify.innerDomain U r) :=
      Mollify.smooth_locally_integrable hU hui r
    have hpm r : ContDiffOn ℝ ∞ (P r) (Mollify.innerDomain U r) :=
      Mollify.smooth_locally_integrable hU hwe.2.2.1 r
    have hW r : IsOpen (W r) :=
      (hsm r).continuousOn.isOpen_inter_preimage (Mollify.isOpen_innerDomain U r) hV
    have htS := Mollify.tendsto_uniformly_on_compacts hU hu K hK hKU
    have hmt := uniform_comp_on_compact hV hK (hu.mono hKU) (hmap.mono hKU Subset.rfl)
      hh.continuousOn htS
    have hBt := (uniform_comp_on_compact hV hK (hu.mono hKU) (hmap.mono hKU Subset.rfl)
      hA₀ htS).2
    have hkin := Mollify.eventually_subset_innerDomain hU hK hKU
    have hkinW : ∀ᶠ r in Mollify.smallRadii, K ⊆ W r :=
      (hkin.and hmt.1).mono fun _ hr z hz => ⟨hr.1 hz, hr.2 hz⟩
    have hcm r : ContDiffOn ℝ ∞ (h ∘ S r) (W r) :=
      hh.comp ((hsm r).mono inter_subset_left) (fun _ hz => hz.2)
    refine ⟨fun r => h ∘ S r, W,
      hkinW.mono fun r hr => ⟨hW r, hr, hcm r⟩,
      tendsto_uniform_L1 hK (hc.mono hKU)
        (hkinW.mono fun r hr => (hcm r).continuousOn.mono hr) hmt.2, ?_⟩
    have hvi := hwe.2.2.1.integrableOn_compact_subset hKU hK
    have hPt := mollify_locally_L1 hU hK hKU hwe.2.2.1
    have hPlp : ∀ᶠ r in Mollify.smallRadii, MemLp (P r) 1 (planeArea.restrict K) :=
      hkin.mono fun r hr => memLp_one_iff_integrable.mpr
        (ContinuousOn.integrableOn_compact hK ((hpm r).continuousOn.mono hr))
    have hBs : ∀ᶠ r in Mollify.smallRadii, ContinuousOn (fderiv ℝ h ∘ S r) K :=
      (hkin.and hmt.1).mono fun r hr => hA₀.comp ((hsm r).continuousOn.mono hr.1) hr.2
    apply (tendsto_apply_L1 hK (hA.mono hKU) hBs (memLp_one_iff_integrable.mpr hvi)
      hPlp hBt hPt).congr'
    filter_upwards [hkinW] with r hr
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
    have hzW := hr hz
    have hdiffS := (hsm r).differentiableOn (by simp) z hzW.1 |>.differentiableAt
      ((Mollify.isOpen_innerDomain U r).mem_nhds hzW.1)
    have hdiffH := hh.differentiableOn (by simp) (S r z) hzW.2 |>.differentiableAt
      (hV.mem_nhds hzW.2)
    have hcol : fderiv ℝ (S r) z e = P r z := Mollify.commute_weak_partial hwe r z hzW.1
    simp only [Pi.sub_apply, Function.comp_apply]
    rw [((hdiffH.hasFDerivAt.comp z hdiffS.hasFDerivAt).fderiv),
      ContinuousLinearMap.comp_apply, hcol]
  exact ⟨hLp, hLp' hgrad.2.1, hLp' hgrad.2.2.1, he 1 dx hgrad.2.1 hx,
    he Complex.I dy hgrad.2.2.1 hy⟩


private theorem columns_of_clm (A : ℂ →L[ℝ] ℂ) (z : ℂ) :
    columns (A 1) (A Complex.I) z = A z := by
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by simp [Complex.real_smul]
  change z.re • A 1 + z.im • A Complex.I = A z
  conv_rhs => rw [← hz, map_add, map_smul, map_smul]

private theorem columns_as_mul (x y z : ℂ) :
    columns x y z = x * z.re + y * z.im := by
  simp [columns, Specs.YeChenExp.WeakCoordinates.columns, Complex.real_smul, mul_comm]

theorem weak_source_chain : weak_source_chain_type := by
  intro g u dx dy hg hg' hu hgrad
  let U := g.source
  let V := g.target
  have hU : IsOpen U := g.open_source
  have hV : IsOpen V := g.open_target
  have hreg z (hz : z ∈ U) : (fderiv ℝ (g : ℂ → ℂ) z).det ≠ 0 := by
    have hf := (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
    have hfinv := (hg'.differentiableOn (by simp)).differentiableAt (hV.mem_nhds (g.map_source hz))
    have hloc : ((g.symm : ℂ → ℂ) ∘ g) =ᶠ[𝓝 z] id := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact g.left_inv hw
    have hd := (hfinv.hasFDerivAt.comp z hf.hasFDerivAt).congr_of_eventuallyEq hloc.symm
    have heq := congrArg ContinuousLinearMap.det (hd.fderiv.symm.trans (fderiv_id (𝕜 := ℝ) (x := z)))
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.coe_id, LinearMap.det_id] at heq
    change LinearMap.det ((fderiv ℝ (g.symm : ℂ → ℂ) (g z)).toLinearMap.comp
      (fderiv ℝ (g : ℂ → ℂ) z).toLinearMap) = 1 at heq
    rw [LinearMap.det_comp] at heq
    intro hzero
    change LinearMap.det (fderiv ℝ (g : ℂ → ℂ) z).toLinearMap = 0 at hzero
    rw [hzero, mul_zero] at heq
    exact zero_ne_one heq
  have hdata (K : Set ℂ) (hK : IsCompact K) (hKU : K ⊆ U) :
      IsCompact (g '' K) ∧ g '' K ⊆ V ∧ AEMeasurable g (planeArea.restrict K) ∧
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
        (planeArea.restrict K).map g ≤ C • planeArea.restrict (g '' K) :=
    ⟨hK.image_of_continuousOn (hg.continuousOn.mono hKU),
      (g.mapsTo.mono hKU Subset.rfl).image_subset,
      (hg.continuousOn.mono hKU).aemeasurable hK.measurableSet,
      compact_map_bound hK hKU hU hg hreg (fun z hz => ⟨U, hU, hKU hz, g.injOn⟩)⟩
  let d e z := fderiv ℝ (g : ℂ → ℂ) z e
  have hD (e : ℂ) : ContinuousOn (d e) U :=
    (hg.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn.clm_apply continuousOn_const
  let R e z : ℂ := (d e z).re
  let I e z : ℂ := (d e z).im
  have hR e : ContinuousOn (R e) U := Complex.continuous_ofReal.comp_continuousOn
    (Complex.continuous_re.comp_continuousOn (hD e))
  have hI e : ContinuousOn (I e) U := Complex.continuous_ofReal.comp_continuousOn
    (Complex.continuous_im.comp_continuousOn (hD e))
  let D e z := columns (dx (g z)) (dy (g z)) (d e z)
  have hLp {v : ℂ → ℂ} (hv : LocallyL2On V v) : LocallyL2On U (v ∘ g) := by
    intro K hK hKU
    obtain ⟨hKg, hKV, hgm, C, hC, hb⟩ := hdata K hK hKU
    exact (compact_pullback_Lp hgm hC hb (hv (g '' K) hKg hKV)).1
  have hLpD e : LocallyL2On U (D e) := by
    intro K hK hKU
    rw [show D e = (dx ∘ g) * R e + (dy ∘ g) * I e from
      funext fun z => columns_as_mul _ _ _]
    exact ((hLp hgrad.2.1 K hK hKU).mul (continuousOn_memLp_top hK ((hR e).mono hKU))).add
      ((hLp hgrad.2.2.1 K hK hKU).mul (continuousOn_memLp_top hK ((hI e).mono hKU)))
  have he (e : ℂ) : HasWeakPartialOn U e (u ∘ g) (D e) := by
    apply partial_of_local_approximation e hU (locallyL2_locallyIntegrable hU (hLp hgrad.1))
      (locallyL2_locallyIntegrable hU (hLpD e))
    intro K hK hKU
    obtain ⟨hKg, hKV, hgm, C, hC, hb⟩ := hdata K hK hKU
    let S (r : Mollify.Radius) := Mollify.localSmooth V r u
    let F (r : Mollify.Radius) := S r ∘ g
    let W (r : Mollify.Radius) := U ∩ g ⁻¹' Mollify.innerDomain V r
    have hs := Mollify.eventually_subset_innerDomain hV hKg hKV
    have hW r : IsOpen (W r) :=
      hg.continuousOn.isOpen_inter_preimage hU (Mollify.isOpen_innerDomain V r)
    have hsm r : ContDiffOn ℝ ∞ (S r) (Mollify.innerDomain V r) :=
      Mollify.smooth_locally_integrable hV hgrad.2.2.2.1.2.1 r
    have hcm r : ContDiffOn ℝ ∞ (F r) (W r) :=
      (hsm r).comp (hg.mono inter_subset_left) (fun _ hz => hz.2)
    have hKin : ∀ᶠ r in Mollify.smallRadii, K ⊆ W r :=
      hs.mono fun _ hr z hz => ⟨hKU hz, hr (mem_image_of_mem _ hz)⟩
    have hFt : TendstoUniformlyOn F (u ∘ g) Mollify.smallRadii K :=
      ((Mollify.tendsto_uniformly_on_compacts hV hu (g '' K) hKg hKV).comp g).mono
        (fun z hz => mem_image_of_mem _ hz)
    refine ⟨F, W, hKin.mono fun r hr => ⟨hW r, hr, hcm r⟩,
      tendsto_uniform_L1 hK ((hu.comp hg.continuousOn g.mapsTo).mono hKU)
        (hKin.mono fun r hr => (hcm r).continuousOn.mono hr) hFt, ?_⟩
    have hc {v : ℂ → ℂ} (hvi : LocallyIntegrableOn v V planeArea) {m : ℂ → ℂ}
        (hm : ContinuousOn m K) :
        Tendsto (fun r => eLpNorm ((fun z => Mollify.localSmooth V r v (g z) * m z) -
          (fun z => v (g z) * m z)) 1 (planeArea.restrict K)) Mollify.smallRadii (𝓝 0) := by
      have hvK := hvi.integrableOn_compact_subset hKV hKg
      have hvr : ∀ᶠ r in Mollify.smallRadii, IntegrableOn (Mollify.localSmooth V r v)
          (g '' K) planeArea := hs.mono fun r hr =>
        ContinuousOn.integrableOn_compact hKg
          ((Mollify.smooth_locally_integrable hV hvi r).continuousOn.mono hr)
      exact bounded_multiplier_L1 hK hm (compact_integrable_pullback hgm hC hb hvK)
        (hvr.mono fun _ hr => compact_integrable_pullback hgm hC hb hr)
        (tendsto_compact_L1_pullback hgm hC hb hvK hvr (mollify_locally_L1 hV hKg hKV hvi))
    apply (tendsto_add_L1 (hc hgrad.2.2.2.1.2.2.1 ((hR e).mono hKU))
      (hc hgrad.2.2.2.2.2.2.1 ((hI e).mono hKU))).congr'
    filter_upwards [hKin] with r hr
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
    have hzW := hr hz
    have hds := (hsm r).differentiableOn (by simp) (g z) hzW.2 |>.differentiableAt
      ((Mollify.isOpen_innerDomain V r).mem_nhds hzW.2)
    have hdg := (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzW.1)
    have hdiff : fderiv ℝ (F r) z e =
        columns (Mollify.localSmooth V r dx (g z)) (Mollify.localSmooth V r dy (g z)) (d e z) := by
      rw [show F r = S r ∘ g from rfl, (hds.hasFDerivAt.comp z hdg.hasFDerivAt).fderiv]
      change fderiv ℝ (S r) (g z) (d e z) = _
      rw [← columns_of_clm (fderiv ℝ (S r) (g z)) (d e z)]
      rw [Mollify.commute_weak_partial hgrad.2.2.2.1 r _ hzW.2,
        Mollify.commute_weak_partial hgrad.2.2.2.2 r _ hzW.2]
    simp only [Pi.add_apply, Pi.sub_apply, hdiff, D, columns_as_mul, R, I]
    ring
  exact ⟨hLp hgrad.1, hLpD 1, hLpD Complex.I, he 1, he Complex.I⟩

private theorem locallyL2_mul_continuous {U : Set ℂ} {u v : ℂ → ℂ}
    (hu : LocallyL2On U u) (hv : ContinuousOn v U) :
    LocallyL2On U (fun z => u z * v z) := by
  intro K hK hKU
  exact (hu K hK hKU).mul (continuousOn_memLp_top hK (hv.mono hKU))

private theorem locallyL2_add {U : Set ℂ} {u v : ℂ → ℂ}
    (hu : LocallyL2On U u) (hv : LocallyL2On U v) : LocallyL2On U (fun z => u z + v z) :=
  fun K hK hKU => (hu K hK hKU).add (hv K hK hKU)

set_option maxHeartbeats 600000 in
private theorem localSmooth_product_L1 {U K : Set ℂ} {u v : ℂ → ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hu : ContinuousOn u U) (hv : LocallyIntegrableOn v U planeArea) :
    Tendsto (fun r => eLpNorm ((fun z => Mollify.localSmooth U r u z * Mollify.localSmooth U r v z) -
      (fun z => u z * v z)) 1 (planeArea.restrict K)) Mollify.smallRadii (𝓝 0) := by
  let A := ContinuousLinearMap.mul ℝ ℂ
  have huc := hu.locallyIntegrableOn hU.measurableSet (μ := planeArea)
  have hAC : ContinuousOn (A ∘ u) K := A.continuous.comp_continuousOn (hu.mono hKU)
  have hs := Mollify.eventually_subset_innerDomain hU hK hKU
  have hBC : ∀ᶠ r in Mollify.smallRadii, ContinuousOn (A ∘ Mollify.localSmooth U r u) K :=
    hs.mono fun r hr => A.continuous.comp_continuousOn
      ((Mollify.smooth_locally_integrable hU huc r).continuousOn.mono hr)
  have hF : ∀ᶠ r in Mollify.smallRadii, MemLp (Mollify.localSmooth U r v) 1 (planeArea.restrict K) :=
    hs.mono fun r hr => memLp_one_iff_integrable.mpr (ContinuousOn.integrableOn_compact hK
      ((Mollify.smooth_locally_integrable hU hv r).continuousOn.mono hr))
  have hBt : TendstoUniformlyOn (fun r => A ∘ Mollify.localSmooth U r u)
      (A ∘ u) Mollify.smallRadii K :=
    A.uniformContinuous.comp_tendstoUniformlyOn
      (Mollify.tendsto_uniformly_on_compacts hU hu K hK hKU)
  exact tendsto_apply_L1 (A := A ∘ u) (B := fun r => A ∘ Mollify.localSmooth U r u)
    (v := v) (F := fun r => Mollify.localSmooth U r v) hK hAC hBC
    (memLp_one_iff_integrable.mpr (hv.integrableOn_compact_subset hKU hK)) hF hBt
    (mollify_locally_L1 hU hK hKU hv)

theorem weak_product : weak_product_type := by
  intro U u v ux uy vx vy hu hv hgu hgv
  have hU := hgu.2.2.2.1.1
  have hui := hgu.2.2.2.1.2.1
  have hvi := hgv.2.2.2.1.2.1
  let D (a b : ℂ → ℂ) z := a z * v z + u z * b z
  have hLp : LocallyL2On U (fun z => u z * v z) := locallyL2_mul_continuous hgu.1 hv
  have hLpD {a b : ℂ → ℂ} (ha : LocallyL2On U a) (hb : LocallyL2On U b) :
      LocallyL2On U (D a b) := by
    simpa only [D, mul_comm (u _) (b _)] using
      locallyL2_add (locallyL2_mul_continuous ha hv) (locallyL2_mul_continuous hb hu)
  have he (e : ℂ) (a b : ℂ → ℂ) (ha : LocallyL2On U a) (hb : LocallyL2On U b)
      (hwa : HasWeakPartialOn U e u a) (hwb : HasWeakPartialOn U e v b) :
      HasWeakPartialOn U e (fun z => u z * v z) (D a b) := by
    apply partial_of_local_approximation e hU (locallyL2_locallyIntegrable hU hLp)
      (locallyL2_locallyIntegrable hU (hLpD ha hb))
    intro K hK hKU
    let S (r : Mollify.Radius) := Mollify.localSmooth U r u
    let T (r : Mollify.Radius) := Mollify.localSmooth U r v
    let W := Mollify.innerDomain U
    have hsm r : ContDiffOn ℝ ∞ (S r) (W r) := Mollify.smooth_locally_integrable hU hui r
    have htm r : ContDiffOn ℝ ∞ (T r) (W r) := Mollify.smooth_locally_integrable hU hvi r
    have hW r : IsOpen (W r) := Mollify.isOpen_innerDomain U r
    have hs := Mollify.eventually_subset_innerDomain hU hK hKU
    refine ⟨fun r => S r * T r, W, hs.mono fun r hr => ⟨hW r, hr, (hsm r).mul (htm r)⟩,
      localSmooth_product_L1 hU hK hKU hu hvi, ?_⟩
    apply (tendsto_add_L1 (localSmooth_product_L1 hU hK hKU hv hwa.2.2.1)
      (localSmooth_product_L1 hU hK hKU hu hwb.2.2.1)).congr'
    filter_upwards [hs] with r hr
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := planeArea) hK.measurableSet] with z hz
    have hzW := hr hz
    have hS := (hsm r).differentiableOn (by simp) z hzW |>.differentiableAt (hW r |>.mem_nhds hzW)
    have hT := (htm r).differentiableOn (by simp) z hzW |>.differentiableAt (hW r |>.mem_nhds hzW)
    simp only [Pi.sub_apply, Pi.add_apply, (hS.hasFDerivAt.mul hT.hasFDerivAt).fderiv,
      add_apply, smul_apply, smul_eq_mul, D]
    change _ = _ + _ - _
    rw [show fderiv ℝ (S r) z e = Mollify.localSmooth U r a z from
      Mollify.commute_weak_partial hwa r z hzW,
      show fderiv ℝ (T r) z e = Mollify.localSmooth U r b z from
        Mollify.commute_weak_partial hwb r z hzW]
    dsimp only [S, T]
    ring
  exact ⟨hLp, hLpD hgu.2.1 hgv.2.1, hLpD hgu.2.2.1 hgv.2.2.1,
    he 1 ux vx hgu.2.1 hgv.2.1 hgu.2.2.2.1 hgv.2.2.2.1,
    he Complex.I uy vy hgu.2.2.1 hgv.2.2.1 hgu.2.2.2.2 hgv.2.2.2.2⟩


private theorem wirtinger_mul_left (b x y : ℂ) :
    wirtinger (b * x) (b * y) = b * wirtinger x y := by
  simp only [wirtinger, Specs.YeChenExp.WeakData.wirtinger]
  ring

private theorem wirtingerBar_mul_left (b x y : ℂ) :
    wirtingerBar (b * x) (b * y) = b * wirtingerBar x y := by
  simp only [wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
  ring

/-- Re-express the weighted plane energy in the reciprocal target chart.
The columns are those supplied by the weak target chain rule for inversion. -/
theorem reciprocal_target_energy {U : Set ℂ} {u dx dy : ℂ → ℂ} (hU : MeasurableSet U)
    (hu : ∀ z ∈ U, u z ≠ 0) :
    ∫⁻ z in U, ENNReal.ofReal ((sphericalScale (u z)⁻¹) ^ 2 *
      (‖reciprocalDerivative (u z) * dx z‖ ^ 2 +
        ‖reciprocalDerivative (u z) * dy z‖ ^ 2)) ∂planeArea =
    ∫⁻ z in U, ENNReal.ofReal ((sphericalScale (u z)) ^ 2 *
      (‖dx z‖ ^ 2 + ‖dy z‖ ^ 2)) ∂planeArea := by
  apply setLIntegral_congr_fun hU
  intro z hz
  have h := sphericalHilbertSchmidtSq_target_inv 0 (u z)
    (wirtinger (dx z) (dy z)) (wirtingerBar (dx z) (dy z)) (hu z hz)
  have hcol (w x y : ℂ) :
      Specs.YeChenExp.WeakData.sphericalHilbertSchmidtSq 0 w
        (wirtinger x y) (wirtingerBar x y) = (sphericalScale w) ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have hzero : sphericalScale 0 = 1 := by simp [sphericalScale, Specs.YeChenExp.WeakData.sphericalScale]
    simpa only [hzero, div_one] using sphericalHilbertSchmidtSq_columns 0 w x y
  rw [← wirtinger_mul_left, ← wirtingerBar_mul_left, hcol, hcol] at h
  exact congrArg ENNReal.ofReal h

private theorem columns_wirtinger (x y a : ℂ) :
    columns x y a = wirtinger x y * a + wirtingerBar x y * starRingEnd ℂ a := by
  have ha := Complex.re_add_im a
  have hc : starRingEnd ℂ a = (a.re : ℂ) - (a.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hc, columns_as_mul]
  simp only [wirtinger, Specs.YeChenExp.WeakData.wirtinger,
    wirtingerBar, Specs.YeChenExp.WeakData.wirtingerBar]
  linear_combination ((x - Complex.I * y) / 2) * ha +
    (y * (a.im : ℂ)) * Complex.I_sq

private theorem wirtinger_source (x y a : ℂ) :
    wirtinger (columns x y a) (columns x y (a * Complex.I)) = wirtinger x y * a := by
  rw [columns_wirtinger, columns_wirtinger, map_mul, Complex.conj_I]
  let p := wirtinger x y
  let q := wirtingerBar x y
  let c := starRingEnd ℂ a
  change ((p * a + q * c) - Complex.I * (p * (a * Complex.I) + q * (c * -Complex.I))) / 2 =
    p * a
  linear_combination (q * c - p * a) / 2 * Complex.I_sq

private theorem wirtingerBar_source (x y a : ℂ) :
    wirtingerBar (columns x y a) (columns x y (a * Complex.I)) =
      wirtingerBar x y * starRingEnd ℂ a := by
  rw [columns_wirtinger, columns_wirtinger, map_mul, Complex.conj_I]
  let p := wirtinger x y
  let q := wirtingerBar x y
  let c := starRingEnd ℂ a
  change ((p * a + q * c) + Complex.I * (p * (a * Complex.I) + q * (c * -Complex.I))) / 2 =
    q * c
  linear_combination (p * a - q * c) / 2 * Complex.I_sq

theorem weak_beltrami_transition : weak_beltrami_transition_type := by
  intro g V h u β hg hg' hreg hh _ hmap hu hsolve
  obtain ⟨dx, dy, hgrad, hβ⟩ := hsolve
  let X z := columns (dx (g z)) (dy (g z)) (fderiv ℝ (g : ℂ → ℂ) z 1)
  let Y z := columns (dx (g z)) (dy (g z)) (fderiv ℝ (g : ℂ → ℂ) z Complex.I)
  have hs : HasWeakGradientOn g.source (u ∘ g) X Y :=
    weak_source_chain g ((holomorphic_smooth_complex hg).restrict_scalars ℝ)
      ((holomorphic_smooth_complex hg').restrict_scalars ℝ) hu hgrad
  have ht := weak_target_chain hh.1 ((holomorphic_smooth_complex hh).restrict_scalars ℝ)
    (hmap.comp g.mapsTo) (hu.comp g.continuousOn g.mapsTo) hs
  refine ⟨_, _, ht, ?_⟩
  let P w := wirtingerBar (dx w) (dy w) = β w * wirtinger (dx w) (dy w)
  let bad := {w ∈ g.target | ¬ P w}
  have hbad : planeArea bad = 0 := by
    rw [ae_restrict_iff' g.open_target.measurableSet, ae_iff] at hβ
    rw [show bad = {w | ¬ (w ∈ g.target → P w)} by
      ext w
      simp [bad]]
    exact hβ
  have hpre := conformal_pullback_null _ (g : ℂ → ℂ) hg hreg bad hbad
  have heq : ∀ᵐ z ∂planeArea.restrict g.source, P (g z) := by
    rw [ae_restrict_iff' g.open_source.measurableSet, ae_iff]
    rw [show {z | ¬ (z ∈ g.source → P (g z))} = g.source ∩ g ⁻¹' bad by
      ext z
      simp only [mem_ofPred_eq, not_imp, mem_inter_iff, mem_preimage, bad]
      exact ⟨fun hz => ⟨hz.1, g.map_source hz.1, hz.2⟩, fun hz => ⟨hz.1, hz.2.2⟩⟩]
    exact hpre
  filter_upwards [heq, ae_restrict_mem (μ := planeArea) g.open_source.measurableSet] with z hz hzU
  let a := deriv (g : ℂ → ℂ) z
  let b := deriv h (u (g z))
  have hga (e : ℂ) : fderiv ℝ (g : ℂ → ℂ) z e = a * e := by
    have hgD : HasFDerivAt (g : ℂ → ℂ) _ z :=
      (hg.2 z hzU).hasDerivAt.restrictScalars (𝕜 := ℝ)
    rw [hgD.fderiv]
    simp [a, mul_comm]
  have hhb (e : ℂ) : fderiv ℝ h (u (g z)) e = b * e := by
    have hhD : HasFDerivAt h _ (u (g z)) :=
      (hh.2 _ (hmap (g.map_source hzU))).hasDerivAt.restrictScalars (𝕜 := ℝ)
    rw [hhD.fderiv]
    simp [b, mul_comm]
  change wirtingerBar (fderiv ℝ h (u (g z)) (X z)) (fderiv ℝ h (u (g z)) (Y z)) =
    Specs.YeChenExp.Field.pullback g β z *
      wirtinger (fderiv ℝ h (u (g z)) (X z)) (fderiv ℝ h (u (g z)) (Y z))
  simp only [hhb]
  rw [wirtinger_mul_left, wirtingerBar_mul_left]
  simp only [X, Y, hga, mul_one, wirtinger_source, wirtingerBar_source]
  change wirtingerBar (dx (g z)) (dy (g z)) = _ at hz
  rw [hz]
  change _ = (β (g z) * (starRingEnd ℂ a / a)) * _
  have ha : a ≠ 0 := hreg z hzU
  field_simp

end YeChenExp.WeakCoordinates
