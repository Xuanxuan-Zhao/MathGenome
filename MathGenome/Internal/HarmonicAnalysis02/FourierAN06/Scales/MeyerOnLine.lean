import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.MeyerOnLine
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.MeyerMasks
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.MultiresolutionData

/-! The real-line scaling and wavelet spaces of the Meyer construction. -/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff FourierTransform InnerProductSpace ComplexConjugate Matrix

namespace FourierAN06.Meyer

noncomputable section

open AN06.Wavelets

private theorem inverseFourier_real (s : SchwartzMap ℝ ℂ)
    (hs : ∀ t, s (-t) = conj (s t)) (x : ℝ) :
    ((𝓕⁻ s : SchwartzMap ℝ ℂ) x).im = 0 := by
  rw [congrFun (SchwartzMap.fourierInv_coe s) x]
  have he (w : ℝ) :
      𝓕⁻ (s : ℝ → ℂ) w =
        ∫ t : ℝ, Complex.exp (↑(2 * Real.pi * (t * w)) * Complex.I) * s t := by
    rw [Real.fourierInv_eq']
    simp only [Real.inner_apply, smul_eq_mul]
  rw [he]
  let g (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * (t * x)) * Complex.I) * s t
  change (∫ t, g t).im = 0
  have hg (t : ℝ) : g (-t) = conj (g t) := by
    simp only [g, hs, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      neg_mul, mul_neg, Complex.ofReal_neg]
  have heq : conj (∫ t, g t) = ∫ t, g t := calc
    conj (∫ t, g t) = ∫ t, conj (g t) := by rw [integral_conj]
    _ = ∫ t, g (-t) := by simp_rw [hg]
    _ = ∫ t, g t := by simpa using MeasureTheory.Measure.integral_comp_mul_left g (-1)
  have him := congrArg Complex.im heq
  simp only [Complex.conj_im] at him
  linarith

private def scalingSpectrum : SchwartzMap ℝ ℂ :=
  scalingSymbolCompact.toSchwartzMap scalingSymbolSmooth

private def waveletSpectrum : SchwartzMap ℝ ℂ :=
  waveletSymbolCompact.toSchwartzMap waveletSymbolSmooth

/-- The actual real Schwartz functions with the Meyer frequency symbols. -/
theorem existsLineFunctions : Spec.existsLineFunctions := by
  let φ : SchwartzMap ℝ ℂ := 𝓕⁻ scalingSpectrum
  let ψ : SchwartzMap ℝ ℂ := 𝓕⁻ waveletSpectrum
  have hφ : (𝓕 φ : SchwartzMap ℝ ℂ).toFun = Spec.scalingSymbolValue := by
    rw [show φ = 𝓕⁻ scalingSpectrum from rfl, FourierTransform.fourier_fourierInv_eq]
    rfl
  have hψ : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun = Spec.waveletSymbolValue := by
    rw [show ψ = 𝓕⁻ waveletSpectrum from rfl, FourierTransform.fourier_fourierInv_eq]
    rfl
  refine ⟨φ, ψ, inverseFourier_real scalingSpectrum scalingSymbolSymmetric,
    inverseFourier_real waveletSpectrum waveletSymbolSymmetric, hφ, hψ, ?_, ?_, ?_⟩
  · rw [hφ]
    exact scalingSymbolCompact
  · rw [hψ]
    exact waveletSymbolCompact
  · rw [hψ]
    exact waveletSymbolVanishingNearZero

private abbrev Torus := UnitAddCircle

private abbrev TorusL2 := Lp ℂ 2 (volume : Measure Torus)

private theorem torus_volume :
    (volume : Measure Torus) = @AddCircle.haarAddCircle 1 _ := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

private theorem torus_int_shift (t : ℝ) (n : ℤ) :
    ((t + n : ℝ) : Torus) = (t : Torus) := by
  have h : ((n : ℝ) : Torus) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp [zsmul_eq_mul]⟩
  rw [AddCircle.coe_add, h, add_zero]

private theorem volume_lintegral_int_shifts (f : ℝ → ℝ≥0∞) (a : ℝ) :
    (∫⁻ t, f t) = ∑' n : ℤ, ∫⁻ t in Ioc a (a + 1), f (t + n) := by
  have h := (isAddFundamentalDomain_Ioc (T := (1 : ℝ)) zero_lt_one a).lintegral_eq_tsum'' f
  rw [h]
  let e := AddSubgroup.zmultiplesEquivInt (a := (1 : ℝ)) one_ne_zero
  refine (e.symm.toEquiv.tsum_eq _).symm.trans (tsum_congr fun n => ?_)
  have he : ((e.symm.toEquiv n : AddSubgroup.zmultiples (1 : ℝ)) : ℝ) = (n : ℝ) := by
    change (e.symm n : ℝ) = (n : ℝ)
    simp [e, zsmul_eq_mul]
  apply lintegral_congr
  intro t
  change f ((e.symm.toEquiv n : ℝ) + t) = f (t + n)
  rw [he, add_comm]

private theorem torus_ae_pullback {p : Torus → Prop} (h : ∀ᵐ y, p y) :
    ∀ᵐ t : ℝ, p (t : Torus) := by
  let s (n : ℤ) := Ioc (n : ℝ) ((n : ℝ) + 1)
  have hcover : (⋃ n : ℤ, s n) = univ := by
    apply eq_univ_of_forall
    intro t
    refine mem_iUnion.mpr ⟨⌈t⌉ - 1, ?_⟩
    simp only [s, Int.cast_sub, Int.cast_one, sub_add_cancel, mem_Ioc]
    exact ⟨by linarith [Int.ceil_lt_add_one t], Int.le_ceil t⟩
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), ← hcover, ae_restrict_iUnion_iff]
  exact fun n => (UnitAddCircle.measurePreserving_mk (n : ℝ)).quasiMeasurePreserving.ae h

private theorem torus_quasiMeasurePreserving :
    QuasiMeasurePreserving ((↑) : ℝ → Torus) volume volume := by
  refine ⟨AddCircle.measurable_mk', Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
  rw [Measure.map_apply AddCircle.measurable_mk' hs]
  have h : ∀ᵐ y : Torus, y ∉ s := by simpa only [ae_iff, not_not, ofPred_mem_eq] using hz
  have he := ae_iff.mp (torus_ae_pullback h)
  change volume {a : ℝ | (a : Torus) ∈ s} = 0
  simpa only [not_not] using he

private def windowed (A : Torus → ℂ) (t : ℝ) : ℂ :=
  scalingSymbol t * A (t : Torus)

private theorem lintegral_windowed (A : Torus → ℂ) (hA : AEStronglyMeasurable A volume) :
    (∫⁻ t : ℝ, ‖windowed A t‖ₑ ^ (2 : ℝ)) = ∫⁻ y : Torus, ‖A y‖ₑ ^ (2 : ℝ) := by
  rw [volume_lintegral_int_shifts _ 0, ← lintegral_tsum]
  · rw [← UnitAddCircle.lintegral_preimage 0]
    congr 1
    funext t
    simp only [windowed, torus_int_shift, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.tsum_mul_right]
    have hsum : (∑' n : ℤ, ‖scalingSymbol (t + n)‖ₑ ^ (2 : ℝ)) = 1 := by
      have hb := bPeriodization t
      have hs : Summable (fun n : ℤ => |b (t + n)| ^ 2) := by
        by_contra hn
        rw [tsum_eq_zero_of_not_summable hn] at hb
        norm_num at hb
      have h := ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs
      rw [hb, ENNReal.ofReal_one] at h
      rw [h]
      refine tsum_congr fun n => ?_
      rw [scalingSymbol, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _)]
    rw [hsum, one_mul]
  · intro n
    have hq := (measurePreserving_add_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving
    have hg : AEStronglyMeasurable (windowed A) volume :=
      scalingSymbolSmooth.continuous.aestronglyMeasurable.mul
        (hA.comp_quasiMeasurePreserving torus_quasiMeasurePreserving)
    exact ((hg.comp_quasiMeasurePreserving hq).enorm.pow_const _).restrict

private theorem eLpNorm_windowed (A : Torus → ℂ) (hA : AEStronglyMeasurable A volume) :
    eLpNorm (windowed A) 2 volume = eLpNorm A 2 volume := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
        (show AEStronglyMeasurable (windowed A) volume from scalingSymbolSmooth.continuous.aestronglyMeasurable.mul
          (hA.comp_quasiMeasurePreserving torus_quasiMeasurePreserving)),
      eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hA]
  simp only [eLpNorm', ENNReal.toReal_ofNat, lintegral_windowed A hA]

private theorem windowed_memLp (A : TorusL2) : MemLp (windowed A) 2 volume := by
  change eLpNorm (windowed A) 2 volume < (∞ : ℝ≥0∞)
  rw [eLpNorm_windowed A (Lp.aestronglyMeasurable A)]
  exact (Lp.memLp A).eLpNorm_lt_top

/-- Multiplication by the scaling window is an isometry from periodic Fourier coordinates. -/
private def windowEmbedding : TorusL2 →ₗᵢ[ℂ] L2 where
  toFun A := (windowed_memLp A).toLp (windowed A)
  map_add' A B := by
    apply Lp.ext
    filter_upwards [(windowed_memLp (A + B)).coeFn_toLp,
      Lp.coeFn_add ((windowed_memLp A).toLp _) ((windowed_memLp B).toLp _),
      (windowed_memLp A).coeFn_toLp, (windowed_memLp B).coeFn_toLp,
      torus_ae_pullback (Lp.coeFn_add A B)] with t h₁ h₂ h₃ h₄ h₅
    simp only [Pi.add_apply] at h₂ h₅
    rw [h₁, h₂, h₃, h₄]
    simp only [windowed, h₅, mul_add]
  map_smul' c A := by
    apply Lp.ext
    filter_upwards [(windowed_memLp (c • A)).coeFn_toLp,
      Lp.coeFn_smul c ((windowed_memLp A).toLp _), (windowed_memLp A).coeFn_toLp,
      torus_ae_pullback (Lp.coeFn_smul c A)] with t h₁ h₂ h₃ h₄
    simp only [Pi.smul_apply, smul_eq_mul] at h₂ h₄
    rw [RingHom.id_apply, h₁, h₂, h₃]
    simp only [windowed, h₄]
    ring
  norm_map' A := by
    change ‖(windowed_memLp A).toLp (windowed A)‖ = ‖A‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_windowed A (Lp.aestronglyMeasurable A)]

private theorem windowEmbedding_ae (A : TorusL2) :
    (windowEmbedding A : ℝ → ℂ) =ᵐ[volume] windowed A :=
  (windowed_memLp A).coeFn_toLp

private def affineSchwartz (j k : ℤ) (u : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  ((2 : ℝ) ^ ((j : ℝ) / 2)) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.smulOfNeZero ℝ ℝ ((2 : ℝ) ^ j) (by positivity)).toContinuousLinearEquiv
      (u.compSubConstCLM ℂ (k : ℝ))

private theorem affineSchwartz_apply (j k : ℤ) (u : SchwartzMap ℝ ℂ) (x : ℝ) :
    affineSchwartz j k u x = ((2 : ℝ) ^ ((j : ℝ) / 2)) • u ((2 : ℝ) ^ j * x - k) := rfl

private theorem affineSchwartz_toLp (j k : ℤ) (u : SchwartzMap ℝ ℂ) :
    (affineSchwartz j k u).toLp 2 = dyadicTranslate j k (u.toLp 2) := by
  apply Lp.ext
  filter_upwards [(affineSchwartz j k u).coeFn_toLp 2 volume,
    dyadicTranslate_ae j k (u.toLp 2) _ (u.coeFn_toLp 2 volume)] with x h₁ h₂
  rw [h₁, h₂, affineSchwartz_apply]

private def translatePhase (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (↑(-2 * Real.pi * (k : ℝ) * t) * Complex.I)

private theorem fourier_affineSchwartz (j k : ℤ) (u : SchwartzMap ℝ ℂ) (t : ℝ) :
    (𝓕 (affineSchwartz j k u) : SchwartzMap ℝ ℂ) t =
      ((2 : ℝ) ^ ((-(j : ℝ)) / 2)) •
        (translatePhase k ((2 : ℝ) ^ (-j) * t) *
          (𝓕 u : SchwartzMap ℝ ℂ) ((2 : ℝ) ^ (-j) * t)) := by
  rw [congrFun (SchwartzMap.fourier_coe _) t]
  let v := u.compSubConstCLM ℂ (k : ℝ)
  let a := (2 : ℝ) ^ j
  let c := (2 : ℝ) ^ ((j : ℝ) / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have hscale : 𝓕 (fun x : ℝ => c • v (a * x)) t =
      (c * a⁻¹) • 𝓕 (v : ℝ → ℂ) (a⁻¹ * t) := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
    let g (y : ℝ) : ℂ :=
      Complex.exp (↑(-2 * Real.pi * y * (a⁻¹ * t)) * Complex.I) • v y
    have hfun (x : ℝ) :
        Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) • (c • v (a * x)) =
          c • g (a * x) := by
      have harg : -2 * Real.pi * (a * x) * (a⁻¹ * t) = -2 * Real.pi * x * t := by
        field_simp
      dsimp only [g]
      rw [harg, smul_comm]
    simp_rw [hfun]
    rw [integral_smul, MeasureTheory.Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr ha), smul_smul]
  have hshift (z : ℝ) : 𝓕 (v : ℝ → ℂ) z = translatePhase k z * 𝓕 (u : ℝ → ℂ) z := by
    have h := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure ℝ) (u : ℝ → ℂ) (-(k : ℝ))) z
    have he (f : ℝ → ℂ) :
        𝓕 f z = Fourier.fourierIntegral Real.fourierChar volume f z :=
      (Real.fourier_real_eq f z).trans (Fourier.fourierIntegral_def _ _ _ _).symm
    rw [he, he]
    have hp : (Real.fourierChar (-(k : ℝ) * z) : ℂ) = translatePhase k z := by
      rw [Real.fourierChar_apply, translatePhase]
      have hr : 2 * Real.pi * (-(k : ℝ) * z) = -2 * Real.pi * (k : ℝ) * z := by ring
      rw [hr]
    change Fourier.fourierIntegral Real.fourierChar volume (fun x => u (x - k)) z = _
    simpa only [Function.comp_def, ← sub_eq_add_neg, Circle.smul_def, smul_eq_mul, hp] using h
  have hnorm : c * a⁻¹ = (2 : ℝ) ^ ((-(j : ℝ)) / 2) := by
    dsimp [a, c]
    rw [← Real.rpow_intCast, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [show (⇑(affineSchwartz j k u) : ℝ → ℂ) = fun x => c • v (a * x) from rfl,
    hscale, hshift, hnorm, zpow_neg, ← congrFun (SchwartzMap.fourier_coe _) (a⁻¹ * t)]

private theorem fourier_dyadicTranslate_ae (j k : ℤ) (u : SchwartzMap ℝ ℂ) :
    ((𝓕 (dyadicTranslate j k (u.toLp 2)) : L2) : ℝ → ℂ) =ᵐ[volume]
      fun t => ((2 : ℝ) ^ ((-(j : ℝ)) / 2)) •
        (translatePhase k ((2 : ℝ) ^ (-j) * t) *
          (𝓕 u : SchwartzMap ℝ ℂ) ((2 : ℝ) ^ (-j) * t)) := by
  rw [← affineSchwartz_toLp, SchwartzMap.toLp_fourier_eq]
  exact ((𝓕 (affineSchwartz j k u) : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume).trans
    (.of_forall (fourier_affineSchwartz j k u))

private theorem fourier_dyadicDilation (j : ℤ) (f : L2) :
    (𝓕 (dyadicDilation j f) : L2) = dyadicDilation (-j) (𝓕 f) := by
  let P (f : L2) : Prop := (𝓕 (dyadicDilation j f) : L2) = dyadicDilation (-j) (𝓕 f)
  apply DenseRange.induction_on (p := P)
    (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top) f
  · exact isClosed_eq
      ((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp (dyadicDilation j).continuous)
      ((dyadicDilation (-j)).continuous.comp (Lp.fourierTransformₗᵢ ℝ ℂ).continuous)
  intro u
  change (𝓕 (dyadicTranslate j 0 (u.toLp 2)) : L2) = dyadicTranslate (-j) 0 (𝓕 (u.toLp 2))
  rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [fourier_dyadicTranslate_ae j 0 u,
    dyadicTranslate_ae (-j) 0 ((𝓕 u : SchwartzMap ℝ ℂ).toLp 2) _
      ((𝓕 u : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume)] with t h₁ h₂
  rw [h₁, h₂]
  simp [translatePhase]

private def lowMask : Torus → ℂ := m₀Periodic.lift |> fun f x => (f x : ℂ)

private def highMask : Torus → ℂ := m₁Periodic.lift

private theorem lowMask_coe (t : ℝ) : lowMask (t : Torus) = (m₀ t : ℂ) := by
  simp [lowMask, Function.Periodic.lift_coe]

private theorem highMask_coe (t : ℝ) : highMask (t : Torus) = m₁ t :=
  m₁Periodic.lift_coe t

private theorem lowMask_continuous : Continuous lowMask := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun t : ℝ => lowMask (t : Torus))
  simp_rw [lowMask_coe]
  exact Complex.continuous_ofReal.comp m₀Smooth.continuous

private theorem highMask_continuous : Continuous highMask := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun t : ℝ => highMask (t : Torus))
  simp_rw [highMask_coe]
  exact m₁Smooth.continuous

private def halfPeriod : Torus := ((1 / 2 : ℝ) : Torus)

private theorem halfPeriod_add_self : halfPeriod + halfPeriod = 0 := by
  rw [halfPeriod, ← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  exact AddCircle.coe_period 1

private def double (x : Torus) : Torus := (2 : ℤ) • x

private theorem double_coe (t : ℝ) : double (t : Torus) = ((2 * t : ℝ) : Torus) := by
  rw [double, ← AddCircle.coe_zsmul]
  norm_num [zsmul_eq_mul]

private theorem double_halfPeriod (x : Torus) : double (x + halfPeriod) = double x := by
  change (2 : ℤ) • (x + halfPeriod) = (2 : ℤ) • x
  have hz : (2 : ℤ) • halfPeriod = 0 := by
    rw [two_zsmul, halfPeriod_add_self]
  rw [zsmul_add, hz, add_zero]

private theorem double_measurePreserving :
    MeasurePreserving double (volume : Measure Torus) volume :=
  MeasureTheory.Measure.measurePreserving_zsmul _ (by norm_num : (2 : ℤ) ≠ 0)

private def paired (A : Torus → ℂ) (x : Torus) : Fin 2 → ℂ :=
  ![A x, A (x + halfPeriod)]

private def bank (x : Torus) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => ![paired lowMask x, paired highMask x] i

private theorem bank_coe (t : ℝ) : bank (t : Torus) = filterMatrix t := by
  have hs : (t : Torus) + halfPeriod = ((t + 1 / 2 : ℝ) : Torus) :=
    (AddCircle.coe_add (1 : ℝ) t (1 / 2)).symm
  ext i k
  fin_cases i <;> fin_cases k
  · exact lowMask_coe t
  · change lowMask ((t : Torus) + halfPeriod) = (m₀ (t + 1 / 2) : ℂ)
    rw [hs, lowMask_coe]
  · exact highMask_coe t
  · change highMask ((t : Torus) + halfPeriod) = m₁ (t + 1 / 2)
    rw [hs, highMask_coe]

private theorem bank_unitary (x : Torus) : bank x ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [bank_coe]
  exact filtersUnitary t

private def rootTwo : ℂ := (Real.sqrt 2 : ℝ)

private theorem rootTwo_sq : rootTwo * rootTwo = 2 := by
  rw [rootTwo, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private theorem rootTwo_ne_zero : rootTwo ≠ 0 := by
  intro h
  have hs := rootTwo_sq
  simp [h] at hs

private def mixed (A B : Torus → ℂ) (x : Torus) : ℂ :=
  rootTwo * (lowMask x * A (double x) + highMask x * B (double x))

private theorem mixed_pair (A B : Torus → ℂ) (x : Torus) :
    paired (mixed A B) x =
      ![rootTwo * A (double x), rootTwo * B (double x)] ᵥ* bank x := by
  funext i
  fin_cases i <;> simp [paired, mixed, bank, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    double_halfPeriod] <;> ring

private theorem mixed_pair_inner (A B C D : Torus → ℂ) (x : Torus) :
    conj (mixed A B x) * mixed C D x +
      conj (mixed A B (x + halfPeriod)) * mixed C D (x + halfPeriod) =
      2 * (conj (A (double x)) * C (double x) + conj (B (double x)) * D (double x)) := by
  let v : Fin 2 → ℂ := ![rootTwo * A (double x), rootTwo * B (double x)]
  let w : Fin 2 → ℂ := ![rootTwo * C (double x), rootTwo * D (double x)]
  have h (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
      star (v ᵥ* M) ⬝ᵥ (w ᵥ* M) = star v ⬝ᵥ w := by
    rw [Matrix.star_vecMul, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hM, Matrix.vecMul_one,
      dotProduct_comm]
  have h₁ : star (paired (mixed A B) x) ⬝ᵥ paired (mixed C D) x = star v ⬝ᵥ w := by
    rw [mixed_pair, mixed_pair]
    exact h (bank x) (bank_unitary x)
  have h₂ : conj rootTwo = rootTwo := Complex.conj_ofReal _
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, paired, Matrix.cons_val_zero,
    Matrix.cons_val_one, v, w] at h₁
  change conj (mixed A B x) * mixed C D x + conj (mixed A B (x + halfPeriod)) *
      mixed C D (x + halfPeriod) =
    conj (rootTwo * A (double x)) * (rootTwo * C (double x)) +
      conj (rootTwo * B (double x)) * (rootTwo * D (double x)) at h₁
  simp only [map_mul, h₂] at h₁
  calc
    _ = (rootTwo * rootTwo) *
        (conj (A (double x)) * C (double x) + conj (B (double x)) * D (double x)) := by
      rw [h₁]
      ring
    _ = _ := by rw [rootTwo_sq]

private theorem memLp_continuous_mul {g : Torus → ℂ} (hg : Continuous g)
    {f : Torus → ℂ} (hf : MemLp f 2 volume) : MemLp (fun x => g x * f x) 2 volume := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  apply hf.of_le_mul (c := M) (hg.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact .of_forall fun x => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x trivial) (norm_nonneg _)

private theorem mixed_memLp (A B : TorusL2) : MemLp (mixed A B) 2 volume :=
  ((memLp_continuous_mul lowMask_continuous
      ((Lp.memLp A).comp_measurePreserving double_measurePreserving)).add
    (memLp_continuous_mul highMask_continuous
      ((Lp.memLp B).comp_measurePreserving double_measurePreserving))).const_mul rootTwo

private def synthesis (A B : TorusL2) : TorusL2 :=
  (mixed_memLp A B).toLp (mixed A B)

private theorem synthesis_ae (A B : TorusL2) : (synthesis A B : Torus → ℂ) =ᵐ[volume] mixed A B :=
  (mixed_memLp A B).coeFn_toLp

set_option maxHeartbeats 600000 in
private theorem synthesis_inner (A B C D : TorusL2) :
    ⟪synthesis A B, synthesis C D⟫_ℂ = ⟪A, C⟫_ℂ + ⟪B, D⟫_ℂ := by
  let p (x : Torus) := conj (mixed A B x) * mixed C D x
  let q (x : Torus) := conj (A x) * C x + conj (B x) * D x
  have hp : Integrable p :=
    ((mixed_memLp A B).star.integrable_mul (mixed_memLp C D))
  have hac : Integrable (fun x : Torus => conj (A x) * C x) :=
    (Lp.memLp A).star.integrable_mul (Lp.memLp C)
  have hbd : Integrable (fun x : Torus => conj (B x) * D x) :=
    (Lp.memLp B).star.integrable_mul (Lp.memLp D)
  have htranslate := measurePreserving_add_right (volume : Measure Torus) halfPeriod
  have hpsum : (∫ x : Torus, p x + p (x + halfPeriod)) = 2 * ∫ x : Torus, p x := by
    have hp' : Integrable (fun x : Torus => p (x + halfPeriod)) volume :=
      htranslate.integrable_comp_of_integrable (g := p) hp
    rw [integral_add hp hp']
    have ht : (∫ x : Torus, p (x + halfPeriod)) = ∫ x : Torus, p x :=
      integral_add_right_eq_self p halfPeriod
    rw [ht, two_mul]
  have hqsum : (∫ x : Torus, (2 : ℂ) * q (double x)) = 2 * ∫ x : Torus, q x := by
    rw [integral_const_mul]
    congr 1
    have hq : AEStronglyMeasurable q volume := (hac.add hbd).aestronglyMeasurable
    have hmap := double_measurePreserving.map_eq
    calc
      (∫ x : Torus, q (double x)) = ∫ x, q x ∂Measure.map double volume :=
        (integral_map (φ := double) (f := q) double_measurePreserving.measurable.aemeasurable
          (hmap.symm ▸ hq)).symm
      _ = ∫ x : Torus, q x := by rw [hmap]
  have hpq : (∫ x : Torus, p x) = ∫ x : Torus, q x := by
    have heq := congrArg (fun F : Torus → ℂ => ∫ x : Torus, F x)
      (funext (mixed_pair_inner A B C D))
    change (∫ x : Torus, p x + p (x + halfPeriod)) =
      ∫ x : Torus, (2 : ℂ) * q (double x) at heq
    rw [hpsum, hqsum] at heq
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) heq
  simp only [L2.inner_def, RCLike.inner_apply']
  rw [← integral_add hac hbd, ← hpq]
  apply integral_congr_ae
  filter_upwards [synthesis_ae A B, synthesis_ae C D] with x h₁ h₂
  simp only [p, h₁, h₂]

private theorem real_mul_quasiMeasurePreserving {a : ℝ} (ha : a ≠ 0) :
    QuasiMeasurePreserving (fun t : ℝ => a * t) volume volume :=
  ⟨measurable_const_mul _, by
    rw [Real.map_volume_mul_left ha]
    exact Measure.smul_absolutelyContinuous⟩

/-- A function invariant under the half-period shift descends through the doubling map. -/
private theorem exists_double_factor (F : Torus → ℂ) (hF : MemLp F 2 volume)
    (h : ∀ x, F (x + halfPeriod) = F x) :
    ∃ G : Torus → ℂ, MemLp G 2 volume ∧ ∀ x, G (double x) = F x := by
  let H (t : ℝ) := F ((t / 2 : ℝ) : Torus)
  have hH : Function.Periodic H 1 := by
    intro t
    change F (((t + 1) / 2 : ℝ) : Torus) = F (↑(t / 2))
    rw [show (t + 1) / 2 = t / 2 + 1 / 2 by ring, AddCircle.coe_add]
    exact h _
  let G : Torus → ℂ := hH.lift
  have hG (t : ℝ) : G (t : Torus) = H t := hH.lift_coe t
  have hGdouble (x : Torus) : G (double x) = F x := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [double_coe, hG]
    simp [H]
  have hHm : AEStronglyMeasurable H volume := by
    have hqm := torus_quasiMeasurePreserving.comp
      (real_mul_quasiMeasurePreserving (a := (1 / 2 : ℝ)) (by norm_num))
    simpa only [H, Function.comp_def, div_eq_inv_mul, one_div, mul_one] using
      hF.aestronglyMeasurable.comp_quasiMeasurePreserving hqm
  have hGm : AEStronglyMeasurable G volume := by
    have he : G = AddCircle.liftIoc (1 : ℝ) 0 H := by
      ext x
      let t := AddCircle.equivIoc (1 : ℝ) 0 x
      have ht : (↑(t : ℝ) : Torus) = x := (AddCircle.equivIoc (1 : ℝ) 0).symm_apply_apply x
      rw [← ht, hG, AddCircle.liftIoc_coe_apply t.property]
    rw [he]
    exact (hHm.restrict (s := Ioc (0 : ℝ) (0 + 1))).comp_measurePreserving
      ((measurePreserving_subtype_coe measurableSet_Ioc).comp
        (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := 0)))
  refine ⟨G, ?_, hGdouble⟩
  rw [← double_measurePreserving.map_eq] at hGm ⊢
  apply (memLp_map_measure_iff hGm double_measurePreserving.measurable.aemeasurable).mpr
  convert hF using 1
  exact funext hGdouble

private def analysisCoefficient (F M : Torus → ℂ) (x : Torus) : ℂ :=
  rootTwo⁻¹ * (conj (M x) * F x + conj (M (x + halfPeriod)) * F (x + halfPeriod))

private theorem analysisCoefficient_shift (F M : Torus → ℂ) (x : Torus) :
    analysisCoefficient F M (x + halfPeriod) = analysisCoefficient F M x := by
  simp only [analysisCoefficient, add_assoc, halfPeriod_add_self, add_zero]
  rw [add_comm]

private theorem analysisCoefficient_memLp {F M : Torus → ℂ} (hF : MemLp F 2 volume)
    (hM : Continuous M) : MemLp (analysisCoefficient F M) 2 volume := by
  have h := memLp_continuous_mul (Complex.continuous_conj.comp hM) hF
  exact (h.add (h.comp_measurePreserving
    (measurePreserving_add_right (volume : Measure Torus) halfPeriod))).const_mul _

private theorem filter_synthesis_inverse (F A B : Torus → ℂ) (x : Torus)
    (hA : A (double x) = analysisCoefficient F lowMask x)
    (hB : B (double x) = analysisCoefficient F highMask x) :
    mixed A B x = F x := by
  have hs : ![rootTwo * A (double x), rootTwo * B (double x)] =
      paired F x ᵥ* star (bank x) := by
    funext i
    fin_cases i <;>
      simp [hA, hB, analysisCoefficient, paired, bank, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Matrix.star_apply, rootTwo_ne_zero, mul_comm]
  have he := mixed_pair A B x
  rw [hs, Matrix.vecMul_vecMul, Matrix.mem_unitaryGroup_iff'.mp (bank_unitary x),
    Matrix.vecMul_one] at he
  exact congrFun he 0

private theorem synthesis_surjective (F : TorusL2) : ∃ A B : TorusL2, F = synthesis A B := by
  obtain ⟨A, hA, hAeq⟩ := exists_double_factor (analysisCoefficient F lowMask)
    (analysisCoefficient_memLp (Lp.memLp F) lowMask_continuous) (analysisCoefficient_shift _ _)
  obtain ⟨B, hB, hBeq⟩ := exists_double_factor (analysisCoefficient F highMask)
    (analysisCoefficient_memLp (Lp.memLp F) highMask_continuous) (analysisCoefficient_shift _ _)
  refine ⟨hA.toLp A, hB.toLp B, Lp.ext ?_⟩
  filter_upwards [synthesis_ae (hA.toLp A) (hB.toLp B),
    double_measurePreserving.quasiMeasurePreserving.ae hA.coeFn_toLp,
    double_measurePreserving.quasiMeasurePreserving.ae hB.coeFn_toLp] with x hs ha hb
  rw [hs]
  exact (filter_synthesis_inverse F _ _ x (ha.trans (hAeq x)) (hb.trans (hBeq x))).symm

private def synthesisLinear : TorusL2 × TorusL2 →ₗ[ℂ] TorusL2 where
  toFun v := synthesis v.1 v.2
  map_add' v w := by
    obtain ⟨A, B⟩ := v
    obtain ⟨C, D⟩ := w
    change synthesis (A + C) (B + D) = synthesis A B + synthesis C D
    apply Lp.ext
    filter_upwards [synthesis_ae (A + C) (B + D), synthesis_ae A B, synthesis_ae C D,
      Lp.coeFn_add (synthesis A B) (synthesis C D),
      double_measurePreserving.quasiMeasurePreserving.ae (Lp.coeFn_add A C),
      double_measurePreserving.quasiMeasurePreserving.ae (Lp.coeFn_add B D)] with x h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.add_apply] at h₄ h₅ h₆
    rw [h₁, h₄, h₂, h₃]
    simp only [mixed, h₅, h₆]
    ring
  map_smul' c v := by
    obtain ⟨A, B⟩ := v
    change synthesis (c • A) (c • B) = c • synthesis A B
    apply Lp.ext
    filter_upwards [synthesis_ae (c • A) (c • B), synthesis_ae A B,
      Lp.coeFn_smul c (synthesis A B),
      double_measurePreserving.quasiMeasurePreserving.ae (Lp.coeFn_smul c A),
      double_measurePreserving.quasiMeasurePreserving.ae (Lp.coeFn_smul c B)] with x h₁ h₂ h₃ h₄ h₅
    simp only [Pi.smul_apply, smul_eq_mul] at h₃ h₄ h₅
    rw [h₁, h₃, h₂]
    simp only [mixed, h₄, h₅]
    ring

private theorem synthesis_split (A B : TorusL2) : synthesis A B = synthesis A 0 + synthesis 0 B := by
  have h := synthesisLinear.map_add (A, 0) (0, B)
  simpa [synthesisLinear] using h

private def waveletChannel : TorusL2 →ₗᵢ[ℂ] TorusL2 :=
  (synthesisLinear.comp (LinearMap.inr ℂ TorusL2 TorusL2)).isometryOfInner fun A B => by
    change ⟪synthesis 0 A, synthesis 0 B⟫_ℂ = ⟪A, B⟫_ℂ
    rw [synthesis_inner, inner_zero_left, zero_add]

private theorem waveletChannel_apply (A : TorusL2) : waveletChannel A = synthesis 0 A := rfl

private def lineFourier := Lp.fourierTransformₗᵢ ℝ ℂ

private def physicalEmbedding (j : ℤ) : TorusL2 →ₗᵢ[ℂ] L2 :=
  (((dyadicDilation (-j)).trans lineFourier.symm).toLinearIsometry).comp windowEmbedding

private def lineLevel (j : ℤ) : Submodule ℂ L2 := (physicalEmbedding j).toLinearMap.range

private theorem physicalEmbedding_fourier (j : ℤ) (A : TorusL2) :
    lineFourier (physicalEmbedding j A) = dyadicDilation (-j) (windowEmbedding A) :=
  lineFourier.apply_symm_apply _

private theorem physicalEmbedding_fourier_ae (j : ℤ) (A : TorusL2) :
    (lineFourier (physicalEmbedding j A) : ℝ → ℂ) =ᵐ[volume]
      fun t => ((2 : ℝ) ^ ((-(j : ℝ)) / 2)) • windowed A ((2 : ℝ) ^ (-j) * t) := by
  rw [physicalEmbedding_fourier, dyadicDilation_apply]
  simpa only [Int.cast_neg, Int.cast_zero, sub_zero] using
    dyadicTranslate_ae (-j) 0 (windowEmbedding A) _ (windowEmbedding_ae A)

private theorem physicalEmbedding_scale (j l : ℤ) (A : TorusL2) :
    dyadicDilation j (physicalEmbedding l A) = physicalEmbedding (j + l) A := by
  apply lineFourier.injective
  rw [show lineFourier (dyadicDilation j (physicalEmbedding l A)) =
      dyadicDilation (-j) (lineFourier (physicalEmbedding l A)) from fourier_dyadicDilation j _,
    physicalEmbedding_fourier, physicalEmbedding_fourier]
  simp only [dyadicDilation_apply, dyadicTranslate_comp_dilation, neg_add]

private theorem lineLevel_scale (j l : ℤ) :
    (lineLevel l).map (dyadicDilation j).toLinearEquiv.toLinearMap = lineLevel (j + l) := by
  ext f
  constructor
  · rintro ⟨g, ⟨A, rfl⟩, rfl⟩
    exact ⟨A, (physicalEmbedding_scale j l A).symm⟩
  · rintro ⟨A, rfl⟩
    exact ⟨physicalEmbedding l A, ⟨A, rfl⟩, physicalEmbedding_scale j l A⟩

private theorem lineLevel_closed (j : ℤ) : IsClosed (lineLevel j : Set L2) :=
  (physicalEmbedding j).isometry.isClosedEmbedding.isClosed_range

private def circleBasisForMeasure (μ : Measure Torus) (hμ : μ = @AddCircle.haarAddCircle 1 _) :
    HilbertBasis ℤ ℂ (Lp ℂ 2 μ) :=
  hμ.symm ▸ fourierBasis

set_option maxHeartbeats 600000 in
private theorem circleBasisForMeasure_ae (μ : Measure Torus) (hμ : μ = @AddCircle.haarAddCircle 1 _)
    (k : ℤ) :
    (circleBasisForMeasure μ hμ k : Torus → ℂ) =ᵐ[μ] fourier k := by
  subst μ
  rw [show circleBasisForMeasure AddCircle.haarAddCircle rfl k =
      fourierLp 2 k from congrFun coe_fourierBasis k]
  exact @coeFn_fourierLp (1 : ℝ) _ 2 _ k

private def circleBasis : HilbertBasis ℤ ℂ TorusL2 :=
  circleBasisForMeasure volume torus_volume

private def exponentialBasis : HilbertBasis ℤ ℂ TorusL2 :=
  HilbertBasis.mk (v := fun k : ℤ => circleBasis (-k))
    (circleBasis.orthonormal.comp (fun k : ℤ => -k) neg_injective) (by
      rw [show Set.range (fun k : ℤ => circleBasis (-k)) = Set.range circleBasis by
        ext A
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨-k, rfl⟩
        · rintro ⟨k, rfl⟩
          exact ⟨-k, by simp⟩]
      exact circleBasis.dense_span.ge)

private theorem exponentialBasis_ae (k : ℤ) :
    (exponentialBasis k : Torus → ℂ) =ᵐ[volume] fourier (-k) := by
  rw [show exponentialBasis k = circleBasis (-k) from congrFun (HilbertBasis.coe_mk _ _) k]
  exact circleBasisForMeasure_ae volume torus_volume (-k)

private theorem fourier_character_phase (k : ℤ) (t : ℝ) :
    fourier (-k) (t : Torus) = translatePhase k t := by
  rw [fourier_coe_apply, translatePhase]
  congr 1
  push_cast
  ring

private theorem physicalEmbedding_zero_waveform (φ : SchwartzMap ℝ ℂ)
    (hφ : (𝓕 φ : SchwartzMap ℝ ℂ).toFun = Spec.scalingSymbolValue) (k : ℤ) :
    physicalEmbedding 0 (exponentialBasis k) = dyadicTranslate 0 k (φ.toLp 2) := by
  apply lineFourier.injective
  apply Lp.ext
  filter_upwards [physicalEmbedding_fourier_ae 0 (exponentialBasis k),
    fourier_dyadicTranslate_ae 0 k φ, torus_ae_pullback (exponentialBasis_ae k)] with t h₁ h₂ h₃
  change (lineFourier _ : ℝ → ℂ) t =
    ((𝓕 (dyadicTranslate 0 k (φ.toLp 2)) : L2) : ℝ → ℂ) t
  rw [h₁, h₂]
  simp only [Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, zpow_zero, one_mul, one_smul]
  change scalingSymbol t * exponentialBasis k (t : Torus) =
    translatePhase k t * (𝓕 φ : SchwartzMap ℝ ℂ).toFun t
  rw [h₃, fourier_character_phase, hφ, mul_comm]
  rfl

private theorem physicalEmbedding_one_formula (A B : TorusL2) :
    (lineFourier (physicalEmbedding 1 (synthesis A B)) : ℝ → ℂ) =ᵐ[volume]
      fun t => scalingSymbol (t / 2) *
        ((m₀ (t / 2) : ℂ) * A (t : Torus) + m₁ (t / 2) * B (t : Torus)) := by
  have hq := real_mul_quasiMeasurePreserving (a := (2 : ℝ) ^ (-1 : ℤ)) (by norm_num)
  have hs := hq.ae (torus_ae_pullback (synthesis_ae A B))
  filter_upwards [physicalEmbedding_fourier_ae 1 (synthesis A B), hs] with t h₁ h₂
  rw [h₁]
  have ht : (2 : ℝ) ^ (-(1 : ℤ)) * t = t / 2 := by norm_num [div_eq_inv_mul]
  rw [ht]
  rw [ht] at h₂
  simp only [windowed, Int.cast_one, h₂, mixed, lowMask_coe, highMask_coe, double_coe, show 2 * (t / 2) = t by ring]
  have hc : ((2 : ℝ) ^ ((-(1 : ℝ)) / 2)) = (Real.sqrt 2)⁻¹ := by
    rw [show (-(1 : ℝ)) / 2 = -(1 / 2) by ring, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  rw [Complex.real_smul, hc, Complex.ofReal_inv]
  change rootTwo⁻¹ * (_ * (rootTwo * _)) = _
  rw [← mul_left_comm, ← mul_assoc rootTwo⁻¹, inv_mul_cancel₀ rootTwo_ne_zero, one_mul]

private theorem physicalEmbedding_refine (A : TorusL2) :
    physicalEmbedding 1 (synthesis A 0) = physicalEmbedding 0 A := by
  apply lineFourier.injective
  apply Lp.ext
  filter_upwards [physicalEmbedding_one_formula A 0, physicalEmbedding_fourier_ae 0 A,
    torus_ae_pullback (Lp.coeFn_zero ℂ 2 (volume : Measure Torus))] with t h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  simp only [Pi.zero_apply, mul_zero, add_zero, windowed, Int.cast_zero, neg_zero, zero_div,
    Real.rpow_zero, zpow_zero, one_mul, one_smul]
  have hb : scalingSymbol t = (m₀ (t / 2) : ℂ) * scalingSymbol (t / 2) := by
    have h := refinement (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    simpa only [scalingSymbol, Complex.ofReal_mul] using congrArg (fun x : ℝ => (x : ℂ)) h
  rw [hb]
  ring

private theorem physicalEmbedding_one_waveform (ψ : SchwartzMap ℝ ℂ)
    (hψ : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun = Spec.waveletSymbolValue) (k : ℤ) :
    physicalEmbedding 1 (waveletChannel (exponentialBasis k)) = dyadicTranslate 0 k (ψ.toLp 2) := by
  rw [waveletChannel_apply]
  apply lineFourier.injective
  apply Lp.ext
  filter_upwards [physicalEmbedding_one_formula 0 (exponentialBasis k),
    fourier_dyadicTranslate_ae 0 k ψ, torus_ae_pullback (exponentialBasis_ae k),
    torus_ae_pullback (Lp.coeFn_zero ℂ 2 (volume : Measure Torus))] with t h₁ h₂ h₃ h₄
  change (lineFourier _ : ℝ → ℂ) t =
    ((𝓕 (dyadicTranslate 0 k (ψ.toLp 2)) : L2) : ℝ → ℂ) t
  rw [h₁, h₂, h₃, h₄, fourier_character_phase]
  simp only [Int.cast_zero, neg_zero, zero_div, Real.rpow_zero, zpow_zero, one_mul, one_smul,
    Pi.zero_apply, mul_zero, zero_add]
  change _ = translatePhase k t * (𝓕 ψ : SchwartzMap ℝ ℂ).toFun t
  rw [hψ]
  change _ = translatePhase k t * (m₁ (t / 2) * scalingSymbol (t / 2))
  ring

private theorem lineLevel_zero_le_one : lineLevel 0 ≤ lineLevel 1 := by
  rintro _ ⟨A, rfl⟩
  exact ⟨synthesis A 0, physicalEmbedding_refine A⟩

private theorem lineLevel_monotone : Monotone lineLevel := by
  apply monotone_int_of_le_succ
  intro j
  have h := Submodule.map_mono (f := (dyadicDilation j).toLinearEquiv.toLinearMap)
    lineLevel_zero_le_one
  simpa only [lineLevel_scale, add_zero] using h

private def baseDetailEmbedding : TorusL2 →ₗᵢ[ℂ] L2 :=
  (physicalEmbedding 1).comp waveletChannel

private theorem baseDetailEmbedding_range :
    baseDetailEmbedding.toLinearMap.range = detailSpace lineLevel 0 := by
  ext f
  constructor
  · rintro ⟨B, rfl⟩
    change physicalEmbedding 1 (synthesis 0 B) ∈ lineLevel 1 ⊓ (lineLevel 0)ᗮ
    refine ⟨⟨synthesis 0 B, rfl⟩, (Submodule.mem_orthogonal _ _).mpr ?_⟩
    rintro _ ⟨A, rfl⟩
    change ⟪physicalEmbedding 0 A, physicalEmbedding 1 (synthesis 0 B)⟫_ℂ = 0
    rw [← physicalEmbedding_refine A, (physicalEmbedding 1).inner_map_map,
      synthesis_inner, inner_zero_right, inner_zero_left, add_zero]
  · rintro ⟨⟨F, rfl⟩, ho⟩
    obtain ⟨A, B, rfl⟩ := synthesis_surjective F
    have hz := (Submodule.mem_orthogonal _ _).mp ho (physicalEmbedding 0 A) ⟨A, rfl⟩
    change ⟪physicalEmbedding 0 A, physicalEmbedding 1 (synthesis A B)⟫_ℂ = 0 at hz
    rw [← physicalEmbedding_refine A, (physicalEmbedding 1).inner_map_map, synthesis_inner,
      inner_zero_left, add_zero] at hz
    have ha : A = 0 := inner_self_eq_zero.mp hz
    subst A
    exact ⟨B, rfl⟩

private theorem detailSpace_scale (j : ℤ) :
    (detailSpace lineLevel 0).map (dyadicDilation j).toLinearEquiv.toLinearMap =
      detailSpace lineLevel j := by
  change (lineLevel 1 ⊓ (lineLevel 0)ᗮ).map (dyadicDilation j).toLinearEquiv.toLinearMap = _
  rw [Submodule.map_inf _ (dyadicDilation j).injective, Submodule.map_orthogonal_equiv,
    lineLevel_scale, lineLevel_scale, add_zero]
  rfl

private def levelDetailEmbedding (j : ℤ) : TorusL2 →ₗᵢ[ℂ] L2 :=
  (dyadicDilation j).toLinearIsometry.comp baseDetailEmbedding

private theorem levelDetailEmbedding_range (j : ℤ) :
    (levelDetailEmbedding j).toLinearMap.range = detailSpace lineLevel j := by
  rw [← detailSpace_scale j, ← baseDetailEmbedding_range]
  change (((dyadicDilation j).toLinearEquiv.toLinearMap).comp
    baseDetailEmbedding.toLinearMap).range = _
  exact LinearMap.range_comp _ _

private theorem transportedBasis_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (B : HilbertBasis ℤ ℂ E) (e : E ≃ₗᵢ[ℂ] F) (k : ℤ) :
    HilbertBasis.ofRepr (e.symm.trans B.repr) k = e (B k) := by
  classical
  let C := HilbertBasis.ofRepr (e.symm.trans B.repr)
  change C k = e (B k)
  apply C.repr.injective
  rw [C.repr_self]
  change _ = B.repr (e.symm (e (B k)))
  rw [e.symm_apply_apply, B.repr_self]

private def rangeBasis (J : TorusL2 →ₗᵢ[ℂ] L2) :
    HilbertBasis ℤ ℂ (LinearMap.range J.toLinearMap) :=
  HilbertBasis.ofRepr (J.equivRange.symm.trans exponentialBasis.repr)

private theorem rangeBasis_apply (J : TorusL2 →ₗᵢ[ℂ] L2) (k : ℤ) :
    (rangeBasis J k : L2) = J (exponentialBasis k) := by
  unfold rangeBasis
  rw [transportedBasis_apply]
  rfl

private theorem lineLevel_basis (φ : SchwartzMap ℝ ℂ)
    (hφ : (𝓕 φ : SchwartzMap ℝ ℂ).toFun = Spec.scalingSymbolValue) (j : ℤ) :
    ∃ B : HilbertBasis ℤ ℂ (lineLevel j), ∀ k, (B k : L2) = dyadicTranslate j k (φ.toLp 2) := by
  refine ⟨rangeBasis (physicalEmbedding j), fun k => ?_⟩
  calc
    _ = physicalEmbedding j (exponentialBasis k) := rangeBasis_apply _ _
    _ = dyadicDilation j (physicalEmbedding 0 (exponentialBasis k)) := by
      rw [physicalEmbedding_scale, add_zero]
    _ = _ := by rw [physicalEmbedding_zero_waveform φ hφ, dyadicDilation_apply,
      dyadicTranslate_comp_dilation, add_zero]

private theorem lineDetail_basis (ψ : SchwartzMap ℝ ℂ)
    (hψ : (𝓕 ψ : SchwartzMap ℝ ℂ).toFun = Spec.waveletSymbolValue) (j : ℤ) :
    ∃ B : HilbertBasis ℤ ℂ (detailSpace lineLevel j),
      ∀ k, (B k : L2) = dyadicTranslate j k (ψ.toLp 2) := by
  let J := levelDetailEmbedding j
  let e := LinearIsometryEquiv.ofEq _ _ (levelDetailEmbedding_range j)
  use HilbertBasis.ofRepr (e.symm.trans (rangeBasis J).repr)
  intro k
  calc
    _ = (e (rangeBasis J k) : L2) :=
      congrArg Subtype.val (transportedBasis_apply _ e k)
    _ = J (exponentialBasis k) := rangeBasis_apply J k
    _ = _ := by
      change dyadicDilation j (physicalEmbedding 1 (waveletChannel (exponentialBasis k))) = _
      rw [physicalEmbedding_one_waveform ψ hψ, dyadicDilation_apply, dyadicTranslate_comp_dilation,
        add_zero]

private theorem windowEmbedding_of_small_support (f : L2)
    (hf : ∀ᵐ t : ℝ, (1 / 3 : ℝ) < |t| → f t = 0) :
    ∃ A : TorusL2, windowEmbedding A = f := by
  let s := {t : ℝ | |t| ≤ 1 / 3}
  have hs : MeasurableSet s := (isClosed_le continuous_abs continuous_const).measurableSet
  let g := s.indicator (f : ℝ → ℂ)
  have hg : MemLp g 2 volume := (Lp.memLp f).indicator hs.nullMeasurableSet
  have hgzero (t : ℝ) (ht : (1 / 3 : ℝ) < |t|) : g t = 0 :=
    indicator_of_notMem (show t ∉ s from not_le.mpr ht) _
  have hga : g =ᵐ[volume] f := by
    filter_upwards [hf] with t ht
    by_cases h : t ∈ s
    · exact indicator_of_mem h _
    · change s.indicator (f : ℝ → ℂ) t = f t
      rw [indicator_of_notMem h, ht (lt_of_not_ge h)]
  let F := AddCircle.liftIoc (1 : ℝ) (-(1 / 2 : ℝ)) g
  have hF : MemLp F 2 (volume : Measure Torus) :=
    (hg.restrict (s := Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1))).memLp_liftIoc
  let A := hF.toLp F
  have hrepr (t : ℝ) : scalingSymbol t * F (t : Torus) = g t := by
    by_cases ht : |t| ≤ (1 / 3 : ℝ)
    · have hti : t ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) :=
        ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩
      rw [show F (t : Torus) = g t from AddCircle.liftIoc_coe_apply hti,
        scalingSymbol, bOne t ht, Complex.ofReal_one, one_mul]
    · obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc (show (0 : ℝ) < 1 by norm_num)
        t (-(1 / 2 : ℝ))
      have hti : t + (n : ℝ) ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2 : ℝ) + 1) := by
        simpa only [zsmul_eq_mul, mul_one] using hn
      rw [← torus_int_shift t n, show F ((t + n : ℝ) : Torus) = g (t + n) from
        AddCircle.liftIoc_coe_apply hti, hgzero t (lt_of_not_ge ht)]
      by_cases hu : |t + (n : ℝ)| ≤ (1 / 3 : ℝ)
      · have hnz : n ≠ 0 := by
          rintro rfl
          exact ht (by simpa only [Int.cast_zero, add_zero] using hu)
        have hna : (1 : ℝ) ≤ |(n : ℝ)| := by
          rw [← Int.cast_abs]
          have hpos : 0 < |n| := abs_pos.mpr hnz
          exact_mod_cast (show (1 : ℤ) ≤ |n| by omega)
        have hl := abs_sub (t + (n : ℝ)) t
        rw [add_sub_cancel_left] at hl
        rw [scalingSymbolZero t (by linarith), zero_mul]
      · rw [hgzero _ (lt_of_not_ge hu), mul_zero]
  refine ⟨A, Lp.ext ?_⟩
  filter_upwards [windowEmbedding_ae A, torus_ae_pullback hF.coeFn_toLp, hga] with t h₁ h₂ h₃
  rw [h₁]
  change scalingSymbol t * A (t : Torus) = f t
  rw [h₂, hrepr, h₃]

private theorem lineLevel_eventually_contains (f : L2) (R : ℝ)
    (hf : ∀ᵐ t : ℝ, R < |t| → lineFourier f t = 0) : ∃ j, f ∈ lineLevel j := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (3 * R) (show (1 : ℝ) < 2 by norm_num)
  let j : ℤ := n
  let g := dyadicDilation j (lineFourier f)
  have hj : 3 * R < (2 : ℝ) ^ j := by simpa only [j, zpow_natCast] using hn
  have hq := real_mul_quasiMeasurePreserving (a := (2 : ℝ) ^ j) (by positivity)
  have hcompact : ∀ᵐ t : ℝ, (1 / 3 : ℝ) < |t| → g t = 0 := by
    filter_upwards [coe_dyadicTranslate j 0 (lineFourier f), hq.ae hf] with t h₁ h₂ ht
    have hval : R < |(2 : ℝ) ^ j * t| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ j)]
      nlinarith [mul_pos (show 0 < (2 : ℝ) ^ j by positivity) (sub_pos.mpr ht)]
    have hz : lineFourier f ((2 : ℝ) ^ j * t) = 0 := h₂ hval
    change dyadicTranslate j 0 (lineFourier f) t = 0
    rw [h₁]
    simp only [Int.cast_zero, sub_zero, hz, smul_zero]
  obtain ⟨A, hA⟩ := windowEmbedding_of_small_support g hcompact
  refine ⟨j, ⟨A, lineFourier.injective ?_⟩⟩
  change lineFourier (physicalEmbedding j A) = lineFourier f
  rw [physicalEmbedding_fourier, hA]
  change dyadicTranslate (-j) 0 (dyadicTranslate j 0 (lineFourier f)) = lineFourier f
  rw [dyadicTranslate_comp_dilation, neg_add_cancel, dyadicTranslate_zero_zero]

private theorem lineLevel_fourier_support (j : ℤ) {f : L2} (hf : f ∈ lineLevel j) :
    ∀ᵐ t : ℝ, (2 / 3 : ℝ) ≤ |(2 : ℝ) ^ (-j) * t| → lineFourier f t = 0 := by
  obtain ⟨A, rfl⟩ := hf
  filter_upwards [physicalEmbedding_fourier_ae j A] with t ht h
  change lineFourier (physicalEmbedding j A) t = 0
  rw [ht]
  unfold windowed
  rw [scalingSymbolZero _ h, zero_mul, smul_zero]

private theorem lineLevel_zero_intersection : (⨅ j, lineLevel j) = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro f hf
  have hfor (j : ℤ) := lineLevel_fourier_support j ((iInf_le lineLevel j) hf)
  have hzeros := ae_all_iff.mpr hfor
  have hne : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff]
  have hzero : lineFourier f = 0 := by
    apply Lp.ext
    filter_upwards [hzeros, hne, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht ht' h₀
    rw [h₀]
    change lineFourier f t = 0
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |t|) (show (1 : ℝ) < 2 by norm_num)
    apply ht (-(n : ℤ))
    rw [neg_neg, zpow_natCast, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ n)]
    have hp : 0 < |t| := abs_pos.mpr ht'
    have hn' := (div_lt_iff₀ hp).mp hn
    linarith
  rw [Submodule.mem_bot]
  exact lineFourier.injective (hzero.trans lineFourier.map_zero.symm)

private theorem eq_zero_of_orthogonal_lineLevels {f : L2}
    (hf : ∀ j (g : L2), g ∈ lineLevel j → ⟪g, f⟫_ℂ = 0) : f = 0 := by
  let F := lineFourier f
  have hcut (n : ℕ) : ∀ᵐ t : ℝ, |t| ≤ n → F t = 0 := by
    let s := {t : ℝ | |t| ≤ (n : ℝ)}
    have hs : MeasurableSet s := (isClosed_le continuous_abs continuous_const).measurableSet
    let G := s.indicator (F : ℝ → ℂ)
    have hG : MemLp G 2 volume := (Lp.memLp F).indicator hs.nullMeasurableSet
    let g := lineFourier.symm (hG.toLp G)
    have hFg : lineFourier g = hG.toLp G := lineFourier.apply_symm_apply _
    have hae : (lineFourier g : ℝ → ℂ) =ᵐ[volume] G := by
      rw [hFg]
      exact hG.coeFn_toLp
    have hsupport : ∀ᵐ t : ℝ, (n : ℝ) < |t| → lineFourier g t = 0 := by
      filter_upwards [hae] with t ht h
      rw [ht]
      exact indicator_of_notMem (show t ∉ s from not_le.mpr h) _
    obtain ⟨j, hj⟩ := lineLevel_eventually_contains g n hsupport
    have hinner : ⟪lineFourier g, F⟫_ℂ = 0 := by
      rw [lineFourier.inner_map_map]
      exact hf j g hj
    have hnorm : ⟪lineFourier g, lineFourier g⟫_ℂ = ⟪lineFourier g, F⟫_ℂ := by
      simp only [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hae] with t ht
      rw [ht]
      by_cases h : t ∈ s
      · simp [G, indicator_of_mem h]
      · simp [G, indicator_of_notMem h]
    have hz : lineFourier g = 0 := inner_self_eq_zero.mp (hnorm.trans hinner)
    rw [hz] at hae
    filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht h₀ hn
    rw [h₀, Pi.zero_apply, show G t = F t from indicator_of_mem (show t ∈ s from hn) _] at ht
    exact ht.symm
  have hFzero : F = 0 := by
    apply Lp.ext
    filter_upwards [ae_all_iff.mpr hcut, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)] with t ht h₀
    obtain ⟨n, hn⟩ := exists_nat_ge |t|
    rw [h₀]
    exact ht n hn
  exact lineFourier.injective (hFzero.trans lineFourier.map_zero.symm)

private theorem lineLevel_dense : Dense (⋃ j : ℤ, (lineLevel j : Set L2)) := by
  let V : Submodule ℂ L2 := ⨆ j, lineLevel j
  have hbot : Vᗮ = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro f hf
    rw [Submodule.mem_bot]
    exact eq_zero_of_orthogonal_lineLevels fun j g hg =>
      (Submodule.mem_orthogonal _ _).mp hf _ ((le_iSup lineLevel j) hg)
  let : CompleteSpace V.topologicalClosure :=
    V.isClosed_topologicalClosure.completeSpace_coe
  have htop : V.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp (by rwa [Submodule.orthogonal_closure])
  rw [← Submodule.coe_iSup_of_directed _ lineLevel_monotone.directed_le]
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]

/-- The Meyer scaling function and wavelet give the closed multiresolution spaces on ℝ. -/
theorem existsLineMultiresolution : Spec.existsLineMultiresolution := by
  obtain ⟨φ, ψ, h⟩ := existsLineFunctions
  exact ⟨φ, ψ, lineLevel, h, lineLevel_closed, lineLevel_monotone, lineLevel_dense,
    lineLevel_zero_intersection, lineLevel_basis φ h.scaling_fourier,
    lineDetail_basis ψ h.wavelet_fourier⟩

end

end FourierAN06.Meyer
