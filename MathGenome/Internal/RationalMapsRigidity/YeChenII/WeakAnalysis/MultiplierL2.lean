import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.MultiplierL2
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Fourier.Plancherel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Topology FourierTransform RealInnerProductSpace ComplexConjugate

namespace YeChenII.MultiplierL2

open MultiplierL2Spec ExpandedFA.Fourier DiskSpec QcSpec

local instance : planeArea.IsAddHaarMeasure := inferInstanceAs (volume : Measure ℂ).IsAddHaarMeasure

abbrev coordinates := MultiplierL2Spec.coordinates
abbrev toCoordinates := MultiplierL2Spec.toCoordinates
abbrev fourier := MultiplierL2Spec.fourier
abbrev planeIntegral := MultiplierL2Spec.planeIntegral
abbrev dzSymbol := MultiplierL2Spec.dzSymbol
abbrev dbarSymbol := MultiplierL2Spec.dbarSymbol
abbrev symbol := MultiplierL2Spec.symbol
abbrev beurling := MultiplierL2Spec.beurling
abbrev translate := MultiplierL2Spec.translate

theorem symbol_norm : symbol_norm_type := norm_symbol

theorem fourier_beurling : fourier_beurling_type := by
  intro u
  change (fourier (fourier.symm (mulPhase symbol measurable_symbol norm_symbol (fourier u))) :
    Frequency → ℂ) =ᵐ[volume] _
  rw [fourier.apply_symm_apply]
  exact (mulPhaseMemLp measurable_symbol norm_symbol (fourier u)).coeFn_toLp

private theorem inner_coordinates (z : ℂ) (ξ : Frequency) :
    ⟪coordinates z, ξ⟫ = z.re * ξ 0 + z.im * ξ 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [MultiplierL2Spec.coordinates, Complex.orthonormalBasisOneI_repr_apply,
    RCLike.inner_apply]
  ring

private theorem inner_coordinates_symm (z : ℂ) (ξ : Frequency) :
    ⟪z, coordinates.symm ξ⟫ = z.re * ξ 0 + z.im * ξ 1 := by
  rw [← coordinates.inner_map_map z (coordinates.symm ξ), coordinates.apply_symm_apply]
  exact inner_coordinates z ξ

private theorem planeIntegral_eq (f : ℂ → ℂ) (ξ : Frequency) :
    planeIntegral f ξ = 𝓕 f (coordinates.symm ξ) := by
  change MultiplierL2Spec.planeIntegral f ξ = _
  rw [Real.fourier_eq', MultiplierL2Spec.planeIntegral]
  apply integral_congr_ae
  filter_upwards with z
  rw [inner_coordinates_symm, smul_eq_mul]
  push_cast
  ring_nf

private theorem integralFourier_coordinates (f : ℂ → ℂ) (ξ : Frequency) :
    integralFourier (f ∘ coordinates.symm) ξ = planeIntegral f ξ := by
  change _ = MultiplierL2Spec.planeIntegral f ξ
  unfold integralFourier MultiplierL2Spec.planeIntegral
  have hp := Change.volume_coordinates
  change MeasurePreserving coordinates planeArea volume at hp
  rw [← hp.integral_comp coordinates.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with z
  rw [inner_coordinates]
  simp [Function.comp_apply]

theorem integral_agreement : integral_agreement_type := by
  intro f h₁ h₂
  have hp : MeasurePreserving coordinates.symm volume planeArea :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have h₂' := h₂.comp_measurePreserving hp
  change (ExpandedFA.Fourier.Plancherel.unitary 2
    (Lp.compMeasurePreserving coordinates.symm hp (h₂.toLp f)) : Frequency → ℂ) =ᵐ[volume] _
  rw [Lp.toLp_compMeasurePreserving]
  exact (Plancherel.integral_agreement 2 _ (hp.integrable_comp_of_integrable h₁) h₂').trans
    (Eventually.of_forall (integralFourier_coordinates f))

private theorem partial_continuous {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (e : ℂ) :
    Continuous (planePartial e v) :=
  (hv.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_fourier {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v)
    (hs : HasCompactSupport v) (e w : ℂ) :
    𝓕 (planePartial e v) w = (2 * (Real.pi : ℂ) * Complex.I * (⟪w, e⟫ : ℝ)) * 𝓕 v w := by
  have hfd : Integrable (fderiv ℝ v) :=
    (hv.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ))
  unfold planePartial
  rw [← Real.fourier_continuousLinearMap_apply hfd,
    Real.fourier_fderiv (hv.continuous.integrable_of_hasCompactSupport hs)
      (hv.differentiable (by simp)) hfd]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
    neg_smul, Complex.real_smul, smul_eq_mul]
  ring

private theorem fourier_const_mul (c : ℂ) (v : ℂ → ℂ) (w : ℂ) :
    𝓕 (fun z => c * v z) w = c * 𝓕 v w :=
  congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ ℂ) v c) w

private theorem fourier_add_fun {u v : ℂ → ℂ} (hu : Integrable u) (hv : Integrable v)
    (w : ℂ) : 𝓕 (fun z => u z + v z) w = 𝓕 u w + 𝓕 v w :=
  congrFun (VectorFourier.fourierIntegral_add (L := innerₗ ℂ)
    Real.continuous_fourierChar continuous_inner hu hv) w

theorem compact_symbols : compact_symbols_type := by
  intro v hv hs ξ
  have hx : Integrable (planePartial 1 v) :=
    (partial_continuous hv 1).integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hs 1)
  have hy : Integrable (planePartial Complex.I v) :=
    (partial_continuous hv Complex.I).integrable_of_hasCompactSupport (HasCompactSupport.fderiv_apply ℝ hs _)
  have h₀ : ⟪coordinates.symm ξ, (1 : ℂ)⟫ = ξ 0 := by
    rw [real_inner_comm, inner_coordinates_symm]
    simp
  have h₁ : ⟪coordinates.symm ξ, Complex.I⟫ = ξ 1 := by
    rw [real_inner_comm, inner_coordinates_symm]
    simp
  have hd : planeDz v = fun z => (2 : ℂ)⁻¹ *
      (planePartial 1 v z + (-Complex.I) * planePartial Complex.I v z) := by
    funext z
    unfold planeDz wirtingerZ
    ring
  have hb : planeDbar v = fun z => (2 : ℂ)⁻¹ *
      (planePartial 1 v z + Complex.I * planePartial Complex.I v z) := by
    funext z
    unfold planeDbar wirtingerBar
    ring
  simp only [planeIntegral_eq, hd, hb]
  constructor <;> rw [fourier_const_mul, fourier_add_fun hx (hy.const_mul _), fourier_const_mul,
    partial_fourier hv hs, partial_fourier hv hs, h₀, h₁] <;>
    simp only [MultiplierL2Spec.dzSymbol, MultiplierL2Spec.dbarSymbol] <;> ring

private theorem wirtinger_continuous {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) :
    Continuous (planeDz v) ∧ Continuous (planeDbar v) := by
  have h₁ := partial_continuous hv 1
  have hi := partial_continuous hv Complex.I
  unfold planeDz planeDbar wirtingerZ wirtingerBar
  exact ⟨(h₁.sub (continuous_const.mul hi)).div_const _,
    (h₁.add (continuous_const.mul hi)).div_const _⟩

private theorem wirtinger_compact {v : ℂ → ℂ} (hs : HasCompactSupport v) :
    HasCompactSupport (planeDz v) ∧ HasCompactSupport (planeDbar v) := by
  have h₁ := HasCompactSupport.fderiv_apply ℝ hs 1
  have hi := HasCompactSupport.fderiv_apply ℝ hs Complex.I
  refine ⟨?_, ?_⟩
  · exact (h₁.sub (hi.mul_left (f := fun _ => Complex.I))).comp_left (g := fun w => w / 2) (zero_div _)
  · exact (h₁.add (hi.mul_left (f := fun _ => Complex.I))).comp_left (g := fun w => w / 2) (zero_div _)

private theorem symbol_mul_dbar (ξ : Frequency) : symbol ξ * dbarSymbol ξ = dzSymbol ξ := by
  change MultiplierL2Spec.symbol ξ * MultiplierL2Spec.dbarSymbol ξ = MultiplierL2Spec.dzSymbol ξ
  by_cases h : ξ = 0
  · subst ξ
    simp [MultiplierL2Spec.symbol, MultiplierL2Spec.dbarSymbol, MultiplierL2Spec.dzSymbol]
  · rw [MultiplierL2Spec.symbol, ite_eq_right h,
      div_mul_cancel₀ _ (dbarSymbol_ne_zero h)]

theorem compact_derivatives : compact_derivatives_type := by
  intro S hS v hv hs
  have hcont := wirtinger_continuous hv
  have hc := wirtinger_compact hs
  have hz : MemLp (planeDz v) 2 planeArea := hcont.1.memLp_of_hasCompactSupport hc.1
  have hb : MemLp (planeDbar v) 2 planeArea := hcont.2.memLp_of_hasCompactSupport hc.2
  refine ⟨hz, hb, fourier.injective (Lp.ext ?_)⟩
  filter_upwards [integral_agreement _ (hcont.1.integrable_of_hasCompactSupport hc.1) hz,
    integral_agreement _ (hcont.2.integrable_of_hasCompactSupport hc.2) hb,
    hS (hb.toLp (planeDbar v))] with ξ hξz hξb hξS
  rw [hξz, hξS, hξb, (compact_symbols v hv hs ξ).1, (compact_symbols v hv hs ξ).2,
    ← mul_assoc, symbol_mul_dbar]


private def translationPhase (h : ℂ) (ξ : Frequency) : ℂ :=
  (Real.fourierChar ⟪h, coordinates.symm ξ⟫ : ℂ)

private theorem translationPhase_measurable (h : ℂ) : Measurable (translationPhase h) :=
  ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
    (continuous_const.inner coordinates.symm.continuous)).measurable

private theorem translationPhase_norm (h : ℂ) (ξ : Frequency) :
    ‖translationPhase h ξ‖ = 1 :=
  Circle.norm_coe _

private theorem integral_translate (h : ℂ) (f : ℂ → ℂ) (ξ : Frequency) :
    planeIntegral (f ∘ fun z => z + h) ξ = translationPhase h ξ * planeIntegral f ξ := by
  simp only [planeIntegral_eq, translationPhase]
  exact congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℂ) f h) (coordinates.symm ξ)

private theorem fourier_translate_integrable (h : ℂ) (f : ℂ → ℂ)
    (h₁ : Integrable f planeArea) (h₂ : MemLp f 2 planeArea) :
    (fourier (translate h (h₂.toLp f)) : Frequency → ℂ) =ᵐ[volume]
      fun ξ => translationPhase h ξ * fourier (h₂.toLp f) ξ := by
  have hp := measurePreserving_add_right planeArea h
  change (fourier (Lp.compMeasurePreserving (fun z => z + h) hp (h₂.toLp f)) :
    Frequency → ℂ) =ᵐ[volume] _
  rw [Lp.toLp_compMeasurePreserving]
  filter_upwards [integral_agreement _ (hp.integrable_comp_of_integrable h₁)
    (h₂.comp_measurePreserving hp), integral_agreement f h₁ h₂] with ξ ha hb
  rw [ha, hb]
  exact integral_translate h f ξ

private theorem fourier_translate (h : ℂ) (u : PlaneL2) :
    (fourier (translate h u) : Frequency → ℂ) =ᵐ[volume]
      fun ξ => translationPhase h ξ * fourier u ξ := by
  let M := mulPhase (translationPhase h) (translationPhase_measurable h) (translationPhase_norm h)
  suffices hh : fourier (translate h u) = M (fourier u) by
    rw [hh]
    exact (mulPhaseMemLp (translationPhase_measurable h) (translationPhase_norm h)
      (fourier u)).coeFn_toLp
  let embed : ExpandedFA.Fourier.Schwartz ℂ 2 → PlaneL2 :=
    fun φ => toCoordinates.symm (φ.toLp 2)
  have hd : DenseRange embed :=
    toCoordinates.symm.surjective.denseRange.comp
      (SchwartzMap.denseRange_toLpCLM (E := Frequency) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top)
      toCoordinates.symm.continuous
  have he := hd.equalizer (fourier.continuous.comp (translate h).continuous)
    (M.continuous.comp fourier.continuous) ?_
  · exact congrFun he u
  · funext φ
    change fourier (translate h (embed φ)) = M (fourier (embed φ))
    have hp : MeasurePreserving coordinates planeArea volume := Change.volume_coordinates
    have hf := hp.integrable_comp_of_integrable φ.integrable
    have h₂ := (φ.memLp 2).comp_measurePreserving hp
    have hEmbed : embed φ = h₂.toLp (φ ∘ coordinates) := rfl
    rw [hEmbed]
    apply Lp.ext
    exact (fourier_translate_integrable h _ hf h₂).trans
      (mulPhaseMemLp (translationPhase_measurable h) (translationPhase_norm h)
        (fourier (h₂.toLp (φ ∘ coordinates)))).coeFn_toLp.symm

theorem commutes_translation : commutes_translation_type := by
  intro S hS h u
  apply fourier.injective
  apply Lp.ext
  filter_upwards [hS (translate h u), hS u, fourier_translate h (S u),
    fourier_translate h u] with ξ ha hb hc hd
  rw [ha, hc, hb, hd]
  ring


private theorem tendsto_lp_of_dominated_eventually_eq {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, MemLp (f n) 2 planeArea) (hg : MemLp g 2 planeArea)
    {bound : ℂ → ℝ} (hbound : MemLp bound 2 planeArea)
    (hle : ∀ n z, ‖f n z - g z‖ ≤ ‖bound z‖)
    (heq : ∀ z, ∀ᶠ n in atTop, f n z = g z) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
  have hFin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
    (p := 2) (by norm_num) (by norm_num) hbound.eLpNorm_lt_top
  have hlim : Tendsto (fun n => ∫⁻ z, ‖f n z - g z‖ₑ ^ (2 : ℝ) ∂planeArea)
      atTop (𝓝 0) := by
    simpa using (tendsto_lintegral_of_dominated_convergence'
      (μ := planeArea) (f := fun _ => 0) (fun z => ‖bound z‖ₑ ^ (2 : ℝ))
      (fun n => ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).enorm.pow_const _)
      (fun n => Eventually.of_forall fun z => ENNReal.rpow_le_rpow
        (enorm_le_iff_norm_le.mpr (hle n z)) (by norm_num))
      (by simpa using hFin.ne)
      (Eventually.of_forall fun z => tendsto_const_nhds.congr' ((heq z).mono fun n hn => by simp [hn])))
  have heq' (n : ℕ) := eLpNorm_eq_lintegral_rpow_enorm_toReal (p := 2)
    (by norm_num) (by norm_num) ((hf n).sub hg).aestronglyMeasurable
  simp_rw [heq', ENNReal.toReal_ofNat]
  simpa only [Function.comp_def, Pi.sub_apply, ENNReal.zero_rpow_of_pos
    (by norm_num : (0 : ℝ) < 1 / 2)] using
    (ENNReal.continuous_rpow_const (y := 1 / 2).tendsto 0).comp hlim

private def scaled (χ : ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ := χ (r⁻¹ • z)

private theorem scaled_partial {χ : ℂ → ℂ} (hχ : Differentiable ℝ χ) (r : ℝ) (e z : ℂ) :
    planePartial e (scaled χ r) z = r⁻¹ • planePartial e χ (r⁻¹ • z) := by
  let L : ℂ →L[ℝ] ℂ := r⁻¹ • ContinuousLinearMap.id ℝ ℂ
  change fderiv ℝ (χ ∘ L) z e = _
  rw [fderiv_comp z (hχ _) L.differentiableAt, L.fderiv]
  simp [L, planePartial]

private def combinedPartial (c : ℂ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  (planePartial 1 v z + c * planePartial Complex.I v z) / 2

private theorem combinedPartial_scaled {χ : ℂ → ℂ} (hχ : Differentiable ℝ χ)
    (c : ℂ) (r : ℝ) (z : ℂ) :
    combinedPartial c (scaled χ r) z = r⁻¹ • combinedPartial c χ (r⁻¹ • z) := by
  simp only [combinedPartial, scaled_partial hχ, Complex.real_smul]
  ring

private theorem combinedPartial_mul {f g : ℂ → ℂ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (c z : ℂ) :
    combinedPartial c (f * g) z =
      f z * combinedPartial c g z + combinedPartial c f z * g z := by
  simp only [combinedPartial, planePartial, fderiv_mul (hf z) (hg z),
    add_apply, smul_apply, smul_eq_mul]
  ring

private theorem combinedPartial_eq_zero {χ : ℂ → ℂ} {z a : ℂ}
    (h : χ =ᶠ[𝓝 z] fun _ => a) (c : ℂ) :
    combinedPartial c χ z = 0 := by
  simp [combinedPartial, planePartial, h.fderiv_eq]

private theorem scaled_contDiff {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (r : ℝ) :
    ContDiff ℝ ∞ (scaled χ r) := by
  unfold scaled
  exact hχ.comp (show ContDiff ℝ ∞ (fun z : ℂ => r⁻¹ • z) by fun_prop)

private theorem scaled_compact {χ : ℂ → ℂ} (hs : HasCompactSupport χ) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (scaled χ r) := by
  let T : ℂ ≃ₜ ℂ := Homeomorph.smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hr.ne')).unit
  exact hs.comp_isClosedEmbedding T.isClosedEmbedding

private theorem bracket_memLp : MemLp (fun z : ℂ => ((1 + ‖z‖) ^ 2)⁻¹) 2 planeArea := by
  apply (integrable_norm_rpow_iff (by fun_prop) (by norm_num) (by norm_num)).mp
  have h : Integrable (fun z : ℂ => (1 + ‖z‖) ^ (-(4 : ℝ))) planeArea :=
    integrable_one_add_norm (μ := planeArea) (by simp; norm_num)
  convert h using 1
  ext z
  have hz : 0 ≤ 1 + ‖z‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ENNReal.toReal_ofNat, Real.rpow_ofNat,
    Real.rpow_neg hz, Real.rpow_ofNat, ← inv_pow, ← pow_mul]
  norm_num


private theorem combinedPartial_continuous {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (c : ℂ) :
    Continuous (combinedPartial c v) :=
  ((partial_continuous hv 1).add (continuous_const.mul (partial_continuous hv _))).div_const _

private theorem combinedPartial_compact {v : ℂ → ℂ} (hs : HasCompactSupport v) (c : ℂ) :
    HasCompactSupport (combinedPartial c v) :=
  ((HasCompactSupport.fderiv_apply ℝ hs 1).add
    ((HasCompactSupport.fderiv_apply ℝ hs Complex.I).mul_left (f := fun _ => c))).comp_left
      (g := fun w => w / 2) (zero_div _)

private theorem cutoff_error_bound {v χ : ℂ → ℂ} {C B M r : ℝ}
    (hC : 0 ≤ C) (hM : 0 ≤ M) (hr : 1 ≤ r) (hrB : B ≤ r)
    (hv : ∀ z, B ≤ ‖z‖ → ‖v z‖ ≤ C / ‖z‖)
    (hχ : Differentiable ℝ χ) (c : ℂ)
    (hinner : EqOn χ 1 (Metric.ball 0 1))
    (houter : tsupport χ ⊆ Metric.ball 0 2)
    (hderiv : ∀ w, ‖combinedPartial c χ w‖ ≤ M) (z : ℂ) :
    ‖combinedPartial c (scaled χ r) z * v z‖ ≤ (8 * M * C) * ((1 + ‖z‖) ^ 2)⁻¹ := by
  rw [combinedPartial_scaled hχ, norm_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < r⁻¹)]
  have hw : ‖r⁻¹ • z‖ = ‖z‖ / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r⁻¹)]
    ring
  by_cases hi : ‖z‖ < r
  · have hmem : r⁻¹ • z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, hw, div_lt_iff₀ (by positivity)]
      simpa using hi
    have he : χ =ᶠ[𝓝 (r⁻¹ • z)] (fun _ => 1) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) hinner
    rw [combinedPartial_eq_zero he, norm_zero, mul_zero, zero_mul]
    positivity
  by_cases ho : 2 * r < ‖z‖
  · have hmem : r⁻¹ • z ∉ tsupport χ := by
      intro hm
      have := houter hm
      rw [Metric.mem_ball, dist_zero_right, hw, div_lt_iff₀ (by positivity)] at this
      linarith
    have he : χ =ᶠ[𝓝 (r⁻¹ • z)] (fun _ => 0) :=
      Filter.mem_of_superset ((isClosed_tsupport χ).isOpen_compl.mem_nhds hmem)
        fun w hw' => image_eq_zero_of_notMem_tsupport hw'
    rw [combinedPartial_eq_zero he, norm_zero, mul_zero, zero_mul]
    positivity
  have hzr := le_of_not_gt hi
  have hzp : 0 < ‖z‖ := by linarith
  have hrp : 0 < r := by linarith
  have hsq : (1 + ‖z‖) ^ 2 ≤ 8 * (r * ‖z‖) := calc
    (1 + ‖z‖) ^ 2 ≤ (2 * ‖z‖) ^ 2 := by
      gcongr
      linarith
    _ = 4 * (‖z‖ * ‖z‖) := by ring
    _ ≤ 4 * ((2 * r) * ‖z‖) := by gcongr; exact le_of_not_gt ho
    _ = 8 * (r * ‖z‖) := by ring
  calc
    _ ≤ r⁻¹ * M * (C / ‖z‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hderiv _) (by positivity))
        (hv z (hrB.trans hzr)) (norm_nonneg _) (by positivity)
    _ = (M * C) / (r * ‖z‖) := by ring
    _ ≤ (8 * M * C) * ((1 + ‖z‖) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      convert mul_le_mul_of_nonneg_left hsq (mul_nonneg hM hC) using 1
      ring

private theorem cutoff_convergence {v χ : ℂ → ℂ} {C B : ℝ}
    (hv : ContDiff ℝ ∞ v) (hC : 0 ≤ C) (hvDecay : ∀ z, B ≤ ‖z‖ → ‖v z‖ ≤ C / ‖z‖)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχrange : ∀ w, ‖χ w - 1‖ ≤ 1)
    (hinner : EqOn χ 1 (Metric.ball 0 1)) (houter : tsupport χ ⊆ Metric.ball 0 2)
    (r : ℕ → ℝ) (hr : ∀ n, 1 ≤ r n) (hrB : ∀ n, B ≤ r n)
    (hrLim : Tendsto r atTop atTop)
    (c : ℂ) (hg : MemLp (combinedPartial c v) 2 planeArea) :
    ∃ hf : ∀ n, MemLp (combinedPartial c (scaled χ (r n) * v)) 2 planeArea,
      Tendsto (fun n => (hf n).toLp (combinedPartial c (scaled χ (r n) * v))) atTop
        (𝓝 (hg.toLp (combinedPartial c v))) := by
  have hsc n := scaled_contDiff hχ (r n)
  have hcs n := (scaled_compact hχc (r n) (lt_of_lt_of_le zero_lt_one (hr n))).mul_right (f' := v)
  refine ⟨fun n => (combinedPartial_continuous ((hsc n).mul hv) c).memLp_of_hasCompactSupport
    (combinedPartial_compact (hcs n) c), ?_⟩
  obtain ⟨M, hM⟩ := (combinedPartial_compact hχc c).exists_bound_of_continuous
    (combinedPartial_continuous hχ c)
  have hMn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  let J : ℂ → ℝ := fun z => ((1 + ‖z‖) ^ 2)⁻¹
  let b : ℂ → ℝ := fun z => ‖combinedPartial c v z‖ + (8 * M * C) * J z
  have hb : MemLp b 2 planeArea := hg.norm.add (bracket_memLp.const_mul _)
  apply tendsto_lp_of_dominated_eventually_eq _ hg hb
  · intro n z
    rw [combinedPartial_mul ((hsc n).differentiable (by simp)) (hv.differentiable (by simp))]
    have he : scaled χ (r n) z * combinedPartial c v z +
        combinedPartial c (scaled χ (r n)) z * v z - combinedPartial c v z =
        (scaled χ (r n) z - 1) * combinedPartial c v z +
          combinedPartial c (scaled χ (r n)) z * v z := by ring
    rw [he, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ b z by dsimp [b, J]; positivity)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      simpa only [one_mul, scaled] using mul_le_mul_of_nonneg_right (hχrange ((r n)⁻¹ • z))
        (norm_nonneg (combinedPartial c v z))
    · exact cutoff_error_bound hC hMn (hr n) (hrB n) hvDecay
        (hχ.differentiable (by simp)) c hinner houter hM z
  · intro z
    filter_upwards [hrLim.eventually (eventually_gt_atTop ‖z‖)] with n hn
    have hrp : 0 < r n := lt_of_lt_of_le zero_lt_one (hr n)
    have hmem : (r n)⁻¹ • z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hrp), inv_mul_eq_div, div_lt_iff₀ hrp, one_mul]
      exact hn
    have he : χ =ᶠ[𝓝 ((r n)⁻¹ • z)] (fun _ => 1) :=
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) hinner
    rw [combinedPartial_mul ((hsc n).differentiable (by simp)) (hv.differentiable (by simp)),
      combinedPartial_scaled (hχ.differentiable (by simp)), combinedPartial_eq_zero he]
    have hval : scaled χ (r n) z = 1 := hinner hmem
    simp [hval]

theorem decaying_derivatives : decaying_derivatives_type := by
  intro S hS v hv hdec hz hb
  obtain ⟨C, B, hC, hB, hdec⟩ := hdec
  obtain ⟨η, hη, hηc, hηsupp, hηrange, V, hV, hKV, hηV⟩ :=
    Mollify.exists_cutoff (K := Metric.closedBall (0 : ℂ) 1) (U := Metric.ball 0 2)
      (isCompact_closedBall _ _) Metric.isOpen_ball (Metric.closedBall_subset_ball (by norm_num))
  let χ : ℂ → ℂ := fun z => η z
  have hχ : ContDiff ℝ ∞ χ := Complex.ofRealCLM.contDiff.comp hη
  have hχc : HasCompactSupport χ := hηc.comp_left (g := Complex.ofReal) (by simp)
  have hχrange (w : ℂ) : ‖χ w - 1‖ ≤ 1 := by
    change ‖(η w : ℂ) - 1‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (hηrange w).2)]
    linarith [(hηrange w).1]
  have hinner : EqOn χ 1 (Metric.ball 0 1) := by
    intro w hw
    simpa [χ] using hηV (hKV (Metric.ball_subset_closedBall hw))
  have houter : tsupport χ ⊆ Metric.ball 0 2 := by
    refine (closure_mono ?_).trans hηsupp
    intro w hw
    exact fun hh => hw (by simp [χ, hh])
  let r (n : ℕ) : ℝ := n + max B 1
  have hr (n : ℕ) : 1 ≤ r n := by dsimp [r]; linarith [le_max_right B (1 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hrB (n : ℕ) : B ≤ r n := by dsimp [r]; linarith [le_max_left B (1 : ℝ), Nat.cast_nonneg (α := ℝ) n]
  have hrLim : Tendsto r atTop atTop := tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hdz (w : ℂ → ℂ) : combinedPartial (-Complex.I) w = planeDz w := by
    funext z
    unfold combinedPartial planeDz wirtingerZ
    ring
  have hdb (w : ℂ → ℂ) : combinedPartial Complex.I w = planeDbar w := rfl
  obtain ⟨hzn, hzt⟩ := cutoff_convergence hv hC hdec hχ hχc hχrange hinner houter
    r hr hrB hrLim (-Complex.I) (by simpa only [hdz] using hz)
  obtain ⟨hbn, hbt⟩ := cutoff_convergence hv hC hdec hχ hχc hχrange hinner houter
    r hr hrB hrLim Complex.I (by simpa only [hdb] using hb)
  simp only [hdz] at hzn hzt
  simp only [hdb] at hbn hbt
  have hh (n : ℕ) :
      (hzn n).toLp (planeDz (scaled χ (r n) * v)) =
        S ((hbn n).toLp (planeDbar (scaled χ (r n) * v))) := by
    obtain ⟨_, _, he⟩ := compact_derivatives S hS _ ((scaled_contDiff hχ (r n)).mul hv)
      ((scaled_compact hχc (r n) (lt_of_lt_of_le zero_lt_one (hr n))).mul_right (f' := v))
    exact he
  exact tendsto_nhds_unique hzt ((S.continuous.tendsto _).comp hbt |>.congr fun n => (hh n).symm)

/-- Square integrability of the two real partials yields the stated Wirtinger identity. -/
theorem decaying_derivatives_of_partials (v : ℂ → ℂ) (hv : ContDiff ℝ ∞ v)
    (hdec : ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ z, R ≤ ‖z‖ → ‖v z‖ ≤ C / ‖z‖)
    (hx : MemLp (planePartial 1 v) 2 planeArea)
    (hy : MemLp (planePartial Complex.I v) 2 planeArea) :
    ∃ (hz : MemLp (planeDz v) 2 planeArea) (hb : MemLp (planeDbar v) 2 planeArea),
      hz.toLp (planeDz v) = beurling (hb.toLp (planeDbar v)) := by
  have hz : MemLp (planeDz v) 2 planeArea := by
    convert (hx.sub (hy.const_mul Complex.I)).mul_const (2 : ℂ)⁻¹ using 1
    ext z
    simp only [planeDz, wirtingerZ, Pi.sub_apply, div_eq_mul_inv]
  have hb : MemLp (planeDbar v) 2 planeArea := by
    convert (hx.add (hy.const_mul Complex.I)).mul_const (2 : ℂ)⁻¹ using 1
    ext z
    simp only [planeDbar, wirtingerBar, Pi.add_apply, div_eq_mul_inv]
  exact ⟨hz, hb, decaying_derivatives beurling fourier_beurling v hv hdec hz hb⟩

end YeChenII.MultiplierL2
