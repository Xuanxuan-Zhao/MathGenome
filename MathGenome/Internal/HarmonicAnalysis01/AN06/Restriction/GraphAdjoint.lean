import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.GraphAdjoint
import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.GraphDispersion
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Plancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.FractionalIntegration

/-! The adjoint on Schwartz tests for a compactly supported curved graph patch. -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal ComplexInnerProductSpace

namespace AN06.Restriction.GraphAdjoint

open AN06.Fourier AN06.Oscillation AN06.Restriction.GraphDispersion
open Specs.AN06.Restriction.GraphAdjoint
  (graphAdjointType graphPairingType adjointMemLpType extensionPairingType squaredNormType
    adjointBoundType)

noncomputable section

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}

local notation "dx" => (volume : Measure (Euclidean d))
local notation "dt" => (volume : Measure ℝ)
local notation "dξ" => (Measure.restrict (volume : Measure (Euclidean d)) U)

abbrev graphAdjoint (φ : Euclidean d → ℝ) (χ : Euclidean d → ℂ)
    (F : SchwartzMap (Spacetime d) ℂ) (ξ : Euclidean d) : ℂ :=
  Specs.AN06.Restriction.GraphAdjoint.graphAdjoint φ χ F ξ

abbrev graphPairing (U : Set (Euclidean d)) (φ : Euclidean d → ℝ) (χ : Euclidean d → ℂ)
    (F : SchwartzMap (Spacetime d) ℂ) (p : ℝ × ℝ) : ℂ :=
  Specs.AN06.Restriction.GraphAdjoint.graphPairing U φ χ F p

private def phase (r : ℝ) : ℂ := Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I)

@[fun_prop]
private theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

@[simp]
private theorem norm_phase (r : ℝ) : ‖phase r‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (r s : ℝ) : phase (r + s) = phase r * phase s := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem star_phase (r : ℝ) : star (phase r) = phase (-r) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg]
  ring_nf

private theorem measurable_phaseOn (hU : IsOpen U) (hφ : ContinuousOn φ U) :
    Measurable (U.indicator φ) := by
  classical
  exact hφ.measurable_piecewise continuousOn_const hU.measurableSet

private theorem continuous_dot : Continuous (fun z : Euclidean d × Euclidean d => dot z.1 z.2) :=
  continuous_fst.inner (𝕜 := ℝ) continuous_snd

private theorem fourier_eq (f : Euclidean d → ℂ) (ξ : Euclidean d) :
    integralFourier f ξ = ∫ x, f x * phase (-dot x ξ) := by
  rw [integralFourier_apply]
  congr 1
  ext x
  congr 2
  push_cast
  ring

private def timeL1 (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ) : ℝ :=
  ∫ x, ‖F (t, x)‖ ∂dx

private local instance spacetimeSFinite : SFinite (spacetimeVolume d) := by
  change SFinite (Measure.prod dt dx)
  infer_instance

private local instance spacetimeTemperate : (spacetimeVolume d).HasTemperateGrowth := by
  change (Measure.prod dt dx).HasTemperateGrowth
  infer_instance

private theorem integrable_spacetime (F : SchwartzMap (Spacetime d) ℂ) :
    Integrable F (spacetimeVolume d) :=
  F.integrable

private theorem integrable_timeL1 (F : SchwartzMap (Spacetime d) ℂ) :
    Integrable (timeL1 F) dt :=
  (integrable_spacetime F).integral_norm_prod_left

private theorem timeL1_nonneg (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ) :
    0 ≤ timeL1 F t := integral_nonneg fun _ => norm_nonneg _

private theorem norm_fourier_slice_le (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ)
    (ξ : Euclidean d) :
    ‖integralFourier (fun x => F (t, x)) ξ‖ ≤ timeL1 F t := by
  rw [fourier_eq]
  simpa only [norm_mul, norm_phase, mul_one, timeL1] using
    (norm_integral_le_integral_norm (μ := dx) (fun x => F (t, x) * phase (-dot x ξ)))

private theorem measurable_fourier_slice (F : SchwartzMap (Spacetime d) ℂ) :
    Measurable (fun p : ℝ × Euclidean d => integralFourier (fun x => F (p.1, x)) p.2) := by
  simp_rw [fourier_eq]
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (ν := dx)
    (f := fun z : (ℝ × Euclidean d) × Euclidean d => F (z.1.1, z.2) * phase (-dot z.2 z.1.2))
  have hdot : Continuous (fun z : (ℝ × Euclidean d) × Euclidean d => dot z.2 z.1.2) :=
    (continuous_dot (d := d)).comp
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hF := F.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd :
    Continuous (fun z : (ℝ × Euclidean d) × Euclidean d => (z.1.1, z.2)))
  exact (hF.mul (continuous_phase.comp hdot.neg)).stronglyMeasurable

private def timeAmplitude (φ : Euclidean d → ℝ) (χ : Euclidean d → ℂ)
    (F : SchwartzMap (Spacetime d) ℂ) (p : ℝ × Euclidean d) : ℂ :=
  star (χ p.2) * (phase (-(p.1 * φ p.2)) * integralFourier (fun x => F (p.1, x)) p.2)

private theorem measurable_timeAmplitude (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (F : SchwartzMap (Spacetime d) ℂ) :
    Measurable (timeAmplitude φ χ F) := by
  have hχm := (smoothCompactAmplitude_contDiff hU hχ).continuous.measurable
  have hp := measurable_phaseOn hU hφ
  have h : timeAmplitude φ χ F = timeAmplitude (U.indicator φ) χ F := by
    funext p
    by_cases hp : p.2 ∈ U
    · simp [timeAmplitude, indicator_of_mem hp]
    · have hzero := image_eq_zero_of_notMem_tsupport (f := χ)
        (fun hs => hp (hχ.2.2 hs))
      simp [timeAmplitude, hzero]
  rw [h]
  exact (Complex.continuous_conj.measurable.comp (hχm.comp measurable_snd)).mul
    ((continuous_phase.measurable.comp (measurable_fst.mul (hp.comp measurable_snd)).neg).mul
      (measurable_fourier_slice F))

private theorem norm_timeAmplitude_le (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ)
    (ξ : Euclidean d) :
    ‖timeAmplitude φ χ F (t, ξ)‖ ≤ ‖χ ξ‖ * timeL1 F t := by
  simp only [timeAmplitude, norm_mul, norm_star, norm_phase, one_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourier_slice_le F t ξ) (norm_nonneg _)

private theorem integrable_timeAmplitude (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (F : SchwartzMap (Spacetime d) ℂ) (ξ : Euclidean d) :
    Integrable (fun t => timeAmplitude φ χ F (t, ξ)) dt := by
  refine ((integrable_timeL1 F).const_mul ‖χ ξ‖).mono
    (((measurable_timeAmplitude hU hφ hχ F).comp
      (measurable_id.prodMk (measurable_const (a := ξ)))).aestronglyMeasurable) (.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (timeL1_nonneg F t))]
  exact norm_timeAmplitude_le F t ξ

private theorem graphAdjoint_eq (F : SchwartzMap (Spacetime d) ℂ) (ξ : Euclidean d) :
    graphAdjoint φ χ F ξ = ∫ t, timeAmplitude φ χ F (t, ξ) ∂dt := by
  rw [graphAdjoint, Specs.AN06.Restriction.GraphAdjoint.graphAdjoint, ← integral_const_mul]
  congr 1
  ext t
  unfold timeAmplitude phase
  congr 3
  push_cast
  ring

private theorem norm_graphAdjoint_le (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (F : SchwartzMap (Spacetime d) ℂ) (ξ : Euclidean d) :
    ‖graphAdjoint φ χ F ξ‖ ≤ ‖χ ξ‖ * ∫ t, timeL1 F t ∂dt := by
  rw [graphAdjoint_eq, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono
    (integrable_timeAmplitude hU hφ hχ F ξ).norm
    ((integrable_timeL1 F).const_mul _) (fun t => norm_timeAmplitude_le F t ξ))

private theorem amplitude_memLp (hU : IsOpen U) (hχ : SmoothCompactAmplitude U χ) :
    MemLp χ 2 dξ :=
  (smoothCompactAmplitude_contDiff hU hχ).continuous.memLp_of_hasCompactSupport hχ.2.1

set_option maxHeartbeats 600000 in
theorem adjoint_memLp : adjointMemLpType := by
  intro d U φ χ h hχ F
  have hU := h.2.1
  have hφ := h.2.2.2.1.continuousOn
  refine ⟨fun ξ => ?_, ?_⟩
  · have ht : Measurable (fun t : ℝ => -(t * φ ξ)) :=
      (measurable_id.mul (measurable_const (a := φ ξ))).neg
    have hξ : Measurable (fun t : ℝ => (t, ξ)) := measurable_id.prodMk measurable_const
    have hFourier := (measurable_fourier_slice (d := d) F).comp hξ
    have hphase := continuous_phase.measurable.comp ht
    have hmeas := hphase.mul hFourier
    have hi : Integrable (fun t : ℝ => phase (-(t * φ ξ)) *
        integralFourier (fun x => F (t, x)) ξ) dt :=
      (integrable_timeL1 F).mono hmeas.aestronglyMeasurable (.of_forall fun t => by
        rw [norm_mul, norm_phase, one_mul, Real.norm_of_nonneg (timeL1_nonneg F t)]
        exact norm_fourier_slice_le F t ξ)
    have heq (t : ℝ) : ((-2 * Real.pi * (t * φ ξ) : ℝ) : ℂ) =
        ((2 * Real.pi * -(t * φ ξ) : ℝ) : ℂ) := by congr 1; ring
    simpa only [phase, heq] using hi
  · have hmeas : Measurable (graphAdjoint φ χ F) := by
      have hs := ((measurable_timeAmplitude hU hφ hχ F).comp measurable_swap).stronglyMeasurable
      rw [funext (graphAdjoint_eq (φ := φ) (χ := χ) F)]
      exact (StronglyMeasurable.integral_prod_right' (ν := dt) hs).measurable
    apply (((amplitude_memLp hU hχ).norm).mul_const (∫ t, timeL1 F t ∂dt)).mono'
      hmeas.aestronglyMeasurable
    exact .of_forall (norm_graphAdjoint_le hU hφ hχ F)


private theorem integral_star_eq {α : Type*} [MeasurableSpace α] {m : Measure α}
    (f : α → ℂ) :
    (∫ x, star (f x) ∂m) = star (∫ x, f x ∂m) :=
  integral_conj

private def wave (φ : Euclidean d → ℝ) (p : Spacetime d) (ξ : Euclidean d) : ℂ :=
  phase (dot p.2 ξ + p.1 * φ ξ)

private theorem integral_wave (F : SchwartzMap (Spacetime d) ℂ) (ξ : Euclidean d) :
    (∫ p, (wave φ p ξ * χ ξ) * star (F p) ∂spacetimeVolume d) =
      star (graphAdjoint φ χ F ξ) := by
  let f : Spacetime d → ℂ := fun p => (wave φ p ξ * χ ξ) * star (F p)
  have hfm : Continuous f := by
    have hw : Continuous (fun p : Spacetime d => wave φ p ξ) := by
      unfold wave
      exact continuous_phase.comp
        (((continuous_dot (d := d)).comp (continuous_snd.prodMk continuous_const)).add
          (continuous_fst.mul continuous_const))
    exact (hw.mul continuous_const).mul (Complex.continuous_conj.comp F.continuous)
  have hfi : Integrable f (spacetimeVolume d) :=
    ((integrable_spacetime F).norm.const_mul ‖χ ξ‖).mono hfm.aestronglyMeasurable
      (.of_forall fun p => by
        simp [f, wave, norm_mul])
  change (∫ p, f p ∂Measure.prod dt dx) = _
  rw [integral_prod f hfi, graphAdjoint_eq, ← integral_star_eq]
  apply integral_congr_ae
  filter_upwards [] with t
  change (∫ x, (wave φ (t, x) ξ * χ ξ) * star (F (t, x)) ∂dx) =
    star (timeAmplitude φ χ F (t, ξ))
  rw [timeAmplitude, star_mul, star_mul, star_star, star_phase, neg_neg, fourier_eq,
    ← integral_star_eq, ← integral_mul_const, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [wave, phase_add, star_mul, star_phase, neg_neg]
  ring

theorem extension_pairing : extensionPairingType := by
  intro d U φ χ h hχ F u
  have hU := h.2.1
  have hφ := h.2.2.2.1.continuousOn
  have hA := (adjoint_memLp h hχ F).2
  have hAm : MemLp (fun ξ => star (graphAdjoint φ χ F ξ)) 2 (volume.restrict U) :=
    hA.mono (Complex.continuous_conj.comp_aestronglyMeasurable hA.aestronglyMeasurable)
      (.of_forall fun ξ => by simp)
  have huv : Integrable (fun ξ => χ ξ * u ξ) (volume.restrict U) :=
    (amplitude_memLp hU hχ).integrable_mul (Lp.memLp u)
  let f : Spacetime d × Euclidean d → ℂ := fun z =>
    wave φ z.1 z.2 * (χ z.2 * u z.2) * star (F z.1)
  have hfm : Measurable f := by
    have heq : f = (fun z : Spacetime d × Euclidean d =>
        wave (U.indicator φ) z.1 z.2 * (χ z.2 * u z.2) * star (F z.1)) := by
      funext z
      by_cases hz : z.2 ∈ U
      · simp [f, wave, indicator_of_mem hz]
      · have hz' := image_eq_zero_of_notMem_tsupport (f := χ)
          (fun hs => hz (hχ.2.2 hs))
        simp [f, hz']
    rw [heq]
    have hw : Measurable (fun z : Spacetime d × Euclidean d =>
        wave (U.indicator φ) z.1 z.2) := by
      unfold wave
      exact continuous_phase.measurable.comp
        (((continuous_dot (d := d)).measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
          ((measurable_fst.comp measurable_fst).mul
            ((measurable_phaseOn hU hφ).comp measurable_snd)))
    exact (hw.mul
      (((smoothCompactAmplitude_contDiff hU hχ).continuous.measurable.comp measurable_snd).mul
        ((Lp.stronglyMeasurable u).measurable.comp measurable_snd))).mul
      (Complex.continuous_conj.measurable.comp (F.continuous.measurable.comp measurable_fst))
  have hfi : Integrable f ((spacetimeVolume d).prod (volume.restrict U)) :=
    ((integrable_spacetime F).norm.mul_prod huv.norm).mono hfm.aestronglyMeasurable
      (.of_forall fun z => by simp [f, wave, norm_mul, mul_comm])
  have hleft (p : Spacetime d) :
      (∫ ξ, f (p, ξ) ∂(volume.restrict U)) = graphExtension U φ χ u p * star (F p) := by
    change (∫ ξ, (wave φ p ξ * (χ ξ * u ξ)) * star (F p) ∂(volume.restrict U)) =
      (∫ ξ, wave φ p ξ * (χ ξ * u ξ) ∂(volume.restrict U)) * star (F p)
    exact integral_mul_const _ _
  have hright (ξ : Euclidean d) :
      (∫ p, f (p, ξ) ∂spacetimeVolume d) = u ξ * star (graphAdjoint φ χ F ξ) := by
    rw [← integral_wave F ξ, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp [f]
    ring
  refine ⟨?_, (Lp.memLp u).integrable_mul hAm, ?_⟩
  · simpa only [hleft] using hfi.integral_prod_left
  · simp_rw [← hleft, ← hright]
    rw [← integral_prod _ hfi, integral_prod_symm _ hfi]

private theorem continuous_slice (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ) :
    Continuous (fun x => F (t, x)) :=
  F.continuous.comp (continuous_const.prodMk continuous_id)

private theorem ae_memLp_slice (F : SchwartzMap (Spacetime d) ℂ) {p : ℝ≥0∞}
    (hp : p ≠ 0) (hpt : p ≠ ∞) : ∀ᵐ t ∂dt, MemLp (fun x => F (t, x)) p dx := by
  have hi := (F.memLp p (spacetimeVolume d)).integrable_norm_rpow hp hpt
  filter_upwards [hi.prod_right_ae] with t ht
  exact (integrable_norm_rpow_iff (continuous_slice F t).aestronglyMeasurable hp hpt).mp ht

private theorem graphPairing_eq_inner (h : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ)
    (F : SchwartzMap (Spacetime d) ℂ) (t s : ℝ) (hs₁ : Integrable (fun x => F (s, x)) dx)
    (hs₂ : MemLp (fun x => F (s, x)) 2 dx) (ht₂ : MemLp (fun x => F (t, x)) 2 dx) :
    graphPairing U φ χ F (t, s) =
      ⟪ht₂.toLp _,
        spatialMultiplier h.2.1 h.2.2.2.1.continuousOn hχ (t-s) (hs₂.toLp _)⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [spatialMultiplier_eq_convolution h.1 h.2.1 h.2.2.2.1 hχ (t - s)
    (fun x => F (s, x)) hs₂ hs₁, ht₂.coeFn_toLp] with x hx htx
  simp only [RCLike.inner_apply, hx, htx]
  rfl

/-- The frequency integrand in the squared adjoint norm, with time order `(t, s)`. -/
private def frequencyPairing (φ : Euclidean d → ℝ) (χ : Euclidean d → ℂ)
    (F : SchwartzMap (Spacetime d) ℂ) (z : (ℝ × ℝ) × Euclidean d) : ℂ :=
  timeAmplitude φ χ F (z.1.2, z.2) * star (timeAmplitude φ χ F (z.1.1, z.2))

private theorem integrable_frequencyPairing (h : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ)
    (F : SchwartzMap (Spacetime d) ℂ) :
    Integrable (frequencyPairing φ χ F) (Measure.prod (Measure.prod dt dt) dξ) := by
  have hm := measurable_timeAmplitude h.2.1 h.2.2.2.1.continuousOn hχ F
  have hmeas : Measurable (frequencyPairing φ χ F) :=
    (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hχi : Integrable (fun ξ => ‖χ ξ‖ ^ 2) dξ := by
    simpa [Real.rpow_two] using (amplitude_memLp h.2.1 hχ).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
  refine (((integrable_timeL1 F).mul_prod (integrable_timeL1 F)).mul_prod hχi).mono
    hmeas.aestronglyMeasurable (.of_forall fun z => ?_)
  obtain ⟨⟨t,s⟩,ξ⟩ := z
  simp only [frequencyPairing, norm_mul, norm_star]
  calc
    ‖timeAmplitude φ χ F (s, ξ)‖ * ‖timeAmplitude φ χ F (t, ξ)‖ ≤
        (‖χ ξ‖ * timeL1 F s) * (‖χ ξ‖ * timeL1 F t) :=
      mul_le_mul (norm_timeAmplitude_le F s ξ) (norm_timeAmplitude_le F t ξ)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (timeL1_nonneg F s))
    _ = |timeL1 F t| * |timeL1 F s| * |‖χ ξ‖ ^ 2| := by
      rw [abs_of_nonneg (timeL1_nonneg F t), abs_of_nonneg (timeL1_nonneg F s),
        abs_of_nonneg (sq_nonneg _)]
      ring

private theorem graphPairing_eq_frequency (h : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ)
    (F : SchwartzMap (Spacetime d) ℂ) (t s : ℝ) (hs₁ : Integrable (fun x => F (s, x)) dx)
    (ht₁ : Integrable (fun x => F (t, x)) dx)
    (hs₂ : MemLp (fun x => F (s, x)) 2 dx) (ht₂ : MemLp (fun x => F (t, x)) 2 dx) :
    graphPairing U φ χ F (t, s) = ∫ ξ, frequencyPairing φ χ F ((t,s), ξ) ∂dξ := by
  rw [graphPairing_eq_inner h hχ F t s hs₁ hs₂ ht₂,
    ← Plancherel.inner_preservation h.1, MeasureTheory.L2.inner_def,
    ← integral_indicator h.2.1.measurableSet]
  have hs := Plancherel.integral_compatibility h.1 _ hs₂ hs₁
  have ht := Plancherel.integral_compatibility h.1 _ ht₂ ht₁
  have hm := spatialMultiplier_fourier_ae h.2.1 h.2.2.2.1.continuousOn hχ (t-s) (hs₂.toLp _)
  apply integral_congr_ae
  filter_upwards [hs, ht, hm] with ξ hsξ htξ hmξ
  rw [RCLike.inner_apply, hmξ, hsξ, htξ]
  by_cases hξ : ξ ∈ U
  · rw [indicator_of_mem hξ, graphSymbol, Specs.AN06.Oscillation.graphSymbol, indicator_of_mem hξ]
    change (phase ((t-s) * φ ξ) * (‖χ ξ‖ ^ 2 : ℝ) * integralFourier (fun x => F (s,x)) ξ) *
        star (integralFourier (fun x => F (t,x)) ξ) = _
    rw [show (t-s) * φ ξ = -(s * φ ξ) + t * φ ξ by ring, phase_add]
    simp only [frequencyPairing, timeAmplitude, star_mul, star_star, star_phase, neg_neg]
    have hc : ((‖χ ξ‖ ^ 2 : ℝ) : ℂ) = χ ξ * star (χ ξ) := by
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' (χ ξ)).symm
    rw [hc]
    ring
  · rw [indicator_of_notMem hξ, graphSymbol, Specs.AN06.Oscillation.graphSymbol,
      indicator_of_notMem hξ, zero_mul, zero_mul]

theorem squared_norm : squaredNormType := by
  intro d U φ χ h hχ F
  have hK := integrable_frequencyPairing h hχ F
  have hs₁ := (integrable_spacetime F).prod_right_ae
  have hs₂ := ae_memLp_slice F (p := 2) two_ne_zero ENNReal.ofNat_ne_top
  have hf := Measure.quasiMeasurePreserving_fst (μ := dt) (ν := dt)
  have hg := Measure.quasiMeasurePreserving_snd (μ := dt) (ν := dt)
  have heq : graphPairing U φ χ F =ᵐ[Measure.prod dt dt]
      (fun p => ∫ ξ, frequencyPairing φ χ F (p, ξ) ∂(volume.restrict U)) := by
    filter_upwards [hf.ae hs₁, hg.ae hs₁, hf.ae hs₂, hg.ae hs₂] with p ht₁ hs₁ ht₂ hs₂
    exact graphPairing_eq_frequency h hχ F p.1 p.2 hs₁ ht₁ hs₂ ht₂
  have hP := hK.integral_prod_left.congr heq.symm
  have hA := (adjoint_memLp h hχ F).2
  let a := hA.toLp (graphAdjoint φ χ F)
  refine ⟨hP, ?_⟩
  change (((eLpNorm (graphAdjoint φ χ F) 2 (volume.restrict U)).toReal ^ 2 : ℝ) : ℂ) =
    ∫ t, ∫ s, graphPairing U φ χ F (t,s) ∂dt ∂dt
  have hself : (↑(‖a‖ ^ 2) : ℂ) = ⟪a,a⟫ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a).symm
  calc
    _ = (↑(‖a‖ ^ 2) : ℂ) := by rw [show ‖a‖ = _ from Lp.norm_toLp _ hA]
    _ = ⟪a,a⟫ := hself
    _ = _ := by
      rw [MeasureTheory.L2.inner_def, ← integral_prod _ hP, integral_congr_ae heq,
        ← integral_prod _ hK, integral_prod_symm _ hK]
      apply integral_congr_ae
      filter_upwards [hA.coeFn_toLp] with ξ hξ
      change ⟪a ξ,a ξ⟫ = _
      rw [RCLike.inner_apply, hξ]
      change graphAdjoint φ χ F ξ * star (graphAdjoint φ χ F ξ) = _
      rw [graphAdjoint_eq]
      rw [← integral_star_eq, mul_comm]
      simpa only [frequencyPairing, mul_comm] using
        (integral_prod_mul (μ := dt) (ν := dt) (fun t => star (timeAmplitude φ χ F (t, ξ)))
          (fun s => timeAmplitude φ χ F (s, ξ))).symm


private theorem toReal_eLpNorm_eq_moment {X V : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] {m : Measure X} {f : X → V} {p : ℝ}
    (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) m) :
    (eLpNorm f (ENNReal.ofReal p) m).toReal = (∫ x, ‖f x‖ ^ p ∂m) ^ p⁻¹ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by simp [hp]) (by simp),
    ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _

private theorem holder_norms {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {m : Measure X} {f g : X → V} {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf : MemLp f (ENNReal.ofReal p) m) (hg : MemLp g (ENNReal.ofReal q) m) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂m) ≤
      (eLpNorm f (ENNReal.ofReal p) m).toReal * (eLpNorm g (ENNReal.ofReal q) m).toReal := by
  rw [toReal_eLpNorm_eq_moment hpq.pos hf, toReal_eLpNorm_eq_moment hpq.symm.pos hg]
  simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq hpq hf hg

private def timeNorm (p : ℝ) (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ) : ℝ :=
  (∫ x, ‖F (t, x)‖ ^ p ∂dx) ^ p⁻¹

private theorem timeNorm_nonneg (p : ℝ) (F : SchwartzMap (Spacetime d) ℂ) (t : ℝ) :
    0 ≤ timeNorm p F t := by
  unfold timeNorm
  positivity

private theorem timeNorm_eq {p : ℝ} (hp : 0 < p) (F : SchwartzMap (Spacetime d) ℂ)
    (t : ℝ) (ht : MemLp (fun x => F (t,x)) (ENNReal.ofReal p) dx) :
    (eLpNorm (fun x => F (t,x)) (ENNReal.ofReal p) dx).toReal = timeNorm p F t :=
  toReal_eLpNorm_eq_moment hp ht

private theorem timeNorm_memLp {p : ℝ} (hp : 0 < p) (F : SchwartzMap (Spacetime d) ℂ) :
    MemLp (timeNorm p F) (ENNReal.ofReal p) dt ∧
      (eLpNorm (timeNorm p F) (ENNReal.ofReal p) dt).toReal =
        (eLpNorm F (ENNReal.ofReal p) (spacetimeVolume d)).toReal := by
  have hp₀ : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hF := F.memLp (ENNReal.ofReal p) (spacetimeVolume d)
  let f : Spacetime d → ℝ := fun z => ‖F z‖ ^ p
  have hfi : Integrable f (Measure.prod dt dx) := by
    change Integrable f (spacetimeVolume d)
    simpa [f, ENNReal.toReal_ofReal hp.le] using
      hF.integrable_norm_rpow hp₀ ENNReal.ofReal_ne_top
  have hfm : StronglyMeasurable f :=
    (F.continuous.norm.measurable.pow_const _).stronglyMeasurable
  have hm : Measurable (timeNorm p F) :=
    (StronglyMeasurable.integral_prod_right' (ν := dx) hfm).measurable.pow_const _
  have heq (t : ℝ) : ‖timeNorm p F t‖ ^ p = ∫ x, f (t,x) ∂dx := by
    rw [Real.norm_of_nonneg (timeNorm_nonneg p F t), timeNorm,
      ← Real.rpow_mul (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)),
      inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hi : Integrable (fun t => ‖timeNorm p F t‖ ^ (ENNReal.ofReal p).toReal) dt := by
    simp_rw [ENNReal.toReal_ofReal hp.le, heq]
    exact hfi.integral_prod_left
  have hG := (integrable_norm_rpow_iff hm.aestronglyMeasurable hp₀ ENNReal.ofReal_ne_top).mp hi
  refine ⟨hG, ?_⟩
  rw [toReal_eLpNorm_eq_moment hp hG, toReal_eLpNorm_eq_moment hp hF]
  simp_rw [heq]
  rw [← integral_prod _ hfi]
  rfl

private def timePotential (γ : ℝ) (G : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s, |t - s| ^ (γ - 1) * G s ∂dt

open AN06.SingularIntegrals.FractionalIntegration in
/-- Transport the one-dimensional Riesz potential to Lebesgue measure on the time line. -/
private theorem timePotential_bound {γ p q : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    (hp : 1 < p) (hp' : p < 1 / γ) (hq : 1 / q = 1 / p - γ) :
    ∃ C : ℝ≥0, ∀ G : ℝ → ℝ, MemLp G (ENNReal.ofReal p) dt →
      (∀ᵐ t ∂dt, Integrable (fun s => |t-s| ^ (γ-1) * G s) dt) ∧
      MemLp (timePotential γ G) (ENNReal.ofReal q) dt ∧
      (eLpNorm (timePotential γ G) (ENNReal.ofReal q) dt).toReal ≤
        (C : ℝ) * (eLpNorm G (ENNReal.ofReal p) dt).toReal := by
  obtain ⟨C, hC⟩ := strong_bound 1 γ hγ (by simpa using hγ₁) p q hp
    (by simpa using hp') (by simpa using hq)
  refine ⟨C, fun G hG => ?_⟩
  let b := OrthonormalBasis.singleton (Fin 1) ℝ
  let e : ℝ ≃ₗᵢ[ℝ] Euclidean 1 := b.repr
  have he : MeasurePreserving e dt volume := b.measurePreserving_repr
  have he' : MeasurePreserving e.symm volume dt := b.measurePreserving_repr_symm
  let g : Euclidean 1 → ℝ := G ∘ e.symm
  obtain ⟨hi, hJ, hb⟩ := hC g (hG.comp_measurePreserving he')
  have hk (t s : ℝ) :
      kernel γ (e t - e s) • g (e s) = |t - s| ^ (γ - 1) * G s := by
    rw [← map_sub]
    change ‖e (t-s)‖ ^ (γ - (↑(1 : ℕ) : ℝ)) * G (e.symm (e s)) = _
    rw [e.norm_map, e.symm_apply_apply, Nat.cast_one, Real.norm_eq_abs]
  have hJ' : potential γ g ∘ e = timePotential γ G := by
    funext t
    change (∫ y, kernel γ (e t - y) • g y) = _
    rw [← he.integral_comp b.measurableEquiv.measurableEmbedding]
    exact integral_congr_ae (.of_forall (hk t))
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [he.quasiMeasurePreserving.ae hi] with t ht
    have ht' := (memLp_one_iff_integrable.mpr ht).comp_measurePreserving he
    exact (memLp_one_iff_integrable.mp ht').congr (.of_forall (hk t))
  · rw [← hJ']
    exact hJ.comp_measurePreserving he
  · rw [← hJ', eLpNorm_comp_measurePreserving hJ.aestronglyMeasurable he]
    rw [← eLpNorm_comp_measurePreserving hG.aestronglyMeasurable he']
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (hG.comp_measurePreserving he').eLpNorm_ne_top) hb

private def inputPower (d : ℕ) : ℝ := 2 * ((d : ℝ) + 2) / ((d : ℝ) + 4)
private def outputPower (d : ℕ) : ℝ := 2 * ((d : ℝ) + 2) / d

private theorem graph_power_conditions (hd : 0 < d) :
    (inputPower d).HolderConjugate (outputPower d) ∧ 2 < outputPower d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  unfold inputPower outputPower
  refine ⟨Real.holderConjugate_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · apply (lt_div_iff₀ (by positivity)).mpr
    linarith
  · field_simp
    ring
  · apply (lt_div_iff₀ hd').mpr
    linarith

private theorem graphPairing_norm_le
    (h : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ)
    (t s : ℝ) (F : SchwartzMap (Spacetime d) ℂ)
    (hs₁ : Integrable (fun x => F (s, x)) dx) (hs₂ : MemLp (fun x => F (s, x)) 2 dx)
    (hp : MemLp (fun x => F (s, x)) (graphInputExponent d) dx)
    (hp' : MemLp (fun x => F (t, x)) (graphInputExponent d) dx)
    (C : ℝ)
    (hu : MemLp (spatialMultiplier h.2.1 h.2.2.2.1.continuousOn hχ (t - s) (hs₂.toLp _) :
      Euclidean d → ℂ) (graphOutputExponent d) dx)
    (hb : (eLpNorm (spatialMultiplier h.2.1 h.2.2.2.1.continuousOn hχ (t - s) (hs₂.toLp _))
      (graphOutputExponent d) dx).toReal ≤ C * |t - s| ^ (-(2 / (outputPower d))) *
        (eLpNorm (fun x => F (s, x)) (graphInputExponent d) dx).toReal) :
    ‖graphPairing U φ χ F (t,s)‖ ≤
      C * |t - s| ^ (-(2 / (outputPower d))) * timeNorm (inputPower d) F s *
        timeNorm (inputPower d) F t := by
  let u := spatialMultiplier h.2.1 h.2.2.2.1.continuousOn hχ (t - s) (hs₂.toLp _)
  have heq : graphPairing U φ χ F (t,s) = ∫ x, u x * star (F (t,x)) := by
    apply integral_congr_ae
    filter_upwards [spatialMultiplier_eq_convolution h.1 h.2.1 h.2.2.2.1 hχ (t-s)
      (fun x => F (s,x)) hs₂ hs₁] with x hx
    exact congrArg (fun z : ℂ => z * star (F (t,x))) hx.symm
  have hc := (graph_power_conditions h.1).1
  rw [heq]
  calc
    _ ≤ ∫ x, ‖u x‖ * ‖F (t,x)‖ := by
      simpa only [norm_mul, norm_star] using
        norm_integral_le_integral_norm (μ := dx) (fun x => u x * star (F (t,x)))
    _ ≤ (eLpNorm u (graphOutputExponent d) dx).toReal *
        (eLpNorm (fun x => F (t,x)) (graphInputExponent d) dx).toReal :=
      holder_norms hc.symm hu hp'
    _ ≤ _ := by
      rw [← timeNorm_eq hc.pos F s hp, ← timeNorm_eq hc.pos F t hp']
      exact mul_le_mul_of_nonneg_right hb ENNReal.toReal_nonneg

private theorem time_pairing_le {p q γ C : ℝ} (hc : p.HolderConjugate q) (hC : 0 ≤ C)
    {G : ℝ → ℝ} (hG₀ : ∀ t, 0 ≤ G t) (hG : MemLp G (ENNReal.ofReal p) dt)
    (hJ : MemLp (timePotential γ G) (ENNReal.ofReal q) dt)
    (hJint : ∀ᵐ t ∂dt, Integrable (fun s => |t-s| ^ (γ-1) * G s) dt)
    {P : ℝ × ℝ → ℂ} (hP : Integrable P (Measure.prod dt dt))
    (hmajor : ∀ᵐ t ∂dt, ∀ᵐ s ∂dt,
      ‖P (t,s)‖ ≤ C * |t-s| ^ (γ-1) * G s * G t) :
    ‖∫ t, ∫ s, P (t,s) ∂dt ∂dt‖ ≤
      C * (eLpNorm (timePotential γ G) (ENNReal.ofReal q) dt).toReal *
        (eLpNorm G (ENNReal.ofReal p) dt).toReal := by
  have hJ₀ (t : ℝ) : 0 ≤ timePotential γ G t :=
    integral_nonneg fun s => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hG₀ s)
  let _ : ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p) :=
    ENNReal.holderConjugate_iff.mpr hc.symm.inv_add_inv_ennreal
  have hGi := (hJ.integrable_mul hG).const_mul C
  have hrow : ∀ᵐ t ∂dt, (∫ s, ‖P (t,s)‖ ∂dt) ≤ C * (timePotential γ G t * G t) := by
    filter_upwards [hP.prod_right_ae, hJint, hmajor] with t hPt hJt hMt
    rw [timePotential, ← integral_mul_const, ← integral_const_mul]
    refine integral_mono_ae hPt.norm ((hJt.mul_const _).const_mul _) ?_
    filter_upwards [hMt] with s hs
    convert hs using 1
    ring
  calc
    _ ≤ ∫ t, ‖∫ s, P (t,s) ∂dt‖ ∂dt := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ∫ s, ‖P (t,s)‖ ∂dt ∂dt :=
      integral_mono hP.integral_prod_left.norm hP.integral_norm_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ ≤ ∫ t, C * (timePotential γ G t * G t) ∂dt :=
      integral_mono_ae hP.integral_norm_prod_left hGi hrow
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [Real.norm_of_nonneg (hJ₀ _), Real.norm_of_nonneg (hG₀ _)] using
        holder_norms hc.symm hJ hG

set_option maxHeartbeats 800000 in
theorem adjoint_bound : adjointBoundType := by
  intro d U φ χ h hχ
  let p := inputPower d
  let q := outputPower d
  let γ := 1 - 2 / q
  have hconditions : p.HolderConjugate q ∧ 2 < q := graph_power_conditions h.1
  obtain ⟨hpq, hq⟩ := hconditions
  have hq₀ : 0 < q := by linarith
  have hγ : 0 < γ := sub_pos.mpr ((div_lt_iff₀ hq₀).mpr (by linarith))
  have hγ₁ : γ < 1 := sub_lt_self _ (div_pos (by norm_num) hq₀)
  have hrel : 1 / q = 1 / p - γ := by
    change 1 / q = 1 / p - (1 - 2 / q)
    have hh := hpq.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at hh
    rw [show 2 / q = 1 / q + 1 / q by ring]
    linarith
  have hpγ : p < 1 / γ := by
    have hh : γ < 1 / p := by linarith [div_pos (by norm_num : (0:ℝ) < 1) hq₀]
    exact (lt_div_iff₀ hγ).mpr (by
      rw [mul_comm]
      exact (lt_div_iff₀ hpq.pos).mp hh)
  obtain ⟨B, hB⟩ := timePotential_bound hγ hγ₁ hpq.lt hpγ hrel
  obtain ⟨C, hC, hdisp⟩ := spatialMultiplier_dispersion h hχ
  have hCB : 0 < C * (B : ℝ) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC.le B.coe_nonneg) zero_lt_one
  refine ⟨Real.sqrt (C * (B : ℝ) + 1), Real.sqrt_pos.2 hCB, fun F => ?_⟩
  let G := timeNorm p F
  obtain ⟨hG, hGnorm⟩ := timeNorm_memLp hpq.pos F
  obtain ⟨hJi, hJ, hJnorm⟩ := hB G hG
  have hQ : (graphOutputExponent d).toReal = q := ENNReal.toReal_ofReal hq₀.le
  have hk : γ - 1 = -(2 / q) := by dsimp [γ]; ring
  have hi := (integrable_spacetime F).prod_right_ae
  have h₂ := ae_memLp_slice F (p := 2) two_ne_zero ENNReal.ofNat_ne_top
  have hp := ae_memLp_slice F (p := graphInputExponent d)
    (show ENNReal.ofReal p ≠ 0 from by simp [hpq.pos])
    (show ENNReal.ofReal p ≠ ∞ from ENNReal.ofReal_ne_top)
  have hmajor : ∀ᵐ t ∂dt, ∀ᵐ s ∂dt,
      ‖graphPairing U φ χ F (t,s)‖ ≤ C * |t-s| ^ (γ-1) * G s * G t := by
    filter_upwards [hp] with t ht
    filter_upwards [hi, h₂, hp, (dt : Measure ℝ).ae_ne t] with s hs₁ hs₂ hsp hst
    let f := hs₂.toLp (fun x => F (s,x))
    have hfp : MemLp (f : Euclidean d → ℂ) (graphInputExponent d) volume :=
      (memLp_congr_ae hs₂.coeFn_toLp).mpr hsp
    obtain ⟨hu, hub⟩ := hdisp (t-s) (sub_ne_zero.mpr hst.symm) f hfp
    rw [hQ, eLpNorm_congr_ae hs₂.coeFn_toLp] at hub
    rw [hk]
    exact graphPairing_norm_le h hχ t s F hs₁ hs₂ hsp ht C hu hub
  obtain ⟨hP, hsq⟩ := squared_norm h hχ F
  have hb := time_pairing_le hpq hC.le (timeNorm_nonneg p F) hG hJ hJi hP hmajor
  rw [← hsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hb
  have hsq' := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJnorm hC.le) ENNReal.toReal_nonneg)
  rw [hGnorm] at hsq'
  let M := (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal
  let A := (eLpNorm (graphAdjoint φ χ F) 2 (volume.restrict U)).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hsq'' : A ^ 2 ≤ (C * (B : ℝ) + 1) * M ^ 2 := by
    calc
      A ^ 2 ≤ C * ((B : ℝ) * M) * M := hsq'
      _ = C * (B : ℝ) * M ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
  have hroot : Real.sqrt (C * (B : ℝ) + 1) ^ 2 = C * (B : ℝ) + 1 :=
    Real.sq_sqrt hCB.le
  have hprod : 0 ≤ Real.sqrt (C * (B : ℝ) + 1) * M :=
    mul_nonneg (Real.sqrt_nonneg _) hM
  exact (sq_le_sq₀ hA hprod).mp (by rw [mul_pow, hroot]; exact hsq'')

end

end AN06.Restriction.GraphAdjoint
