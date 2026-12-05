import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.ExactK
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.L1LInfinityInterpolation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The real interpolation norm of the couple `(L¹, L∞)` and its Lorentz expression. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation

noncomputable section

abbrev l1LInfinityInterpolationSize := @L1LInfinityInterpolationSpec.interpolationSizeValue

private theorem ae_pos_dtOverT : ∀ᵐ t ∂dtOverT, (0 : ℝ) < t :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (μ := volume) measurableSet_Ioi)

private theorem map_restrict_volume_mul_pos {u : ℝ} (hu : 0 < u)
    {s r : Set ℝ} (hr : MeasurableSet r) (hpre : (· * u) ⁻¹' r = s) :
    Measure.map (· * u) (volume.restrict s) =
      ENNReal.ofReal u⁻¹ • volume.restrict r := by
  rw [← hpre, ← Measure.restrict_map (by fun_prop) hr,
    Real.map_volume_mul_right hu.ne', abs_of_pos (inv_pos.mpr hu), Measure.restrict_smul]

private theorem lintegral_dilate_dtOverT {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {u : ℝ} (hu : 0 < u) :
    (∫⁻ t, F (t * u) ∂dtOverT) = ∫⁻ t, F t ∂dtOverT := by
  have hd : Measurable (· * u) := by fun_prop
  have hw : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
    ENNReal.continuous_ofReal.measurable.comp measurable_inv
  have hmap : Measure.map (· * u) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal u⁻¹ • volume.restrict (Ioi (0 : ℝ)) :=
    map_restrict_volume_mul_pos hu measurableSet_Ioi (by
      ext t
      exact mul_pos_iff_of_pos_right hu)
  change (∫⁻ t, F (t * u) ∂(volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun t => ENNReal.ofReal t⁻¹)) = _
  unfold dtOverT RearrangementSpec.dtOverTValue
  have hFd : Measurable (fun t => F (t * u)) := hF.comp hd
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hFd,
    lintegral_withDensity_eq_lintegral_mul _ hw hF]
  have hfactor (t : ℝ) :
      ENNReal.ofReal t⁻¹ * F (t * u) =
        ENNReal.ofReal u * (ENNReal.ofReal (t * u)⁻¹ * F (t * u)) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le]
    congr 2
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]
  simp only [Pi.mul_apply, hfactor]
  have hprod : Measurable (fun t => ENNReal.ofReal (t * u)⁻¹ * F (t * u)) :=
    (hw.mul hF).comp hd
  have hweighted : Measurable (fun t => ENNReal.ofReal t⁻¹ * F t) := hw.mul hF
  rw [lintegral_const_mul _ hprod, ← lintegral_map hweighted hd,
    hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hu.le,
    mul_inv_cancel₀ hu.ne', ENNReal.ofReal_one, one_mul]

private theorem map_dtOverT_mul_pos {u : ℝ} (hu : 0 < u) :
    Measure.map (· * u) dtOverT = dtOverT := by
  ext s hs
  have hd : Measurable (· * u) := by fun_prop
  have h := lintegral_dilate_dtOverT (measurable_const.indicator hs :
    Measurable (s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)))) hu
  rw [← lintegral_map (measurable_const.indicator hs) hd,
    lintegral_indicator_const hs, lintegral_indicator_const hs, one_mul, one_mul] at h
  exact h

/-- The probability density `θ * u^(θ - 1)` on `(0, 1)` for `θ > 0`. -/
private def interpolationKernel (θ : ℝ) : Measure ℝ :=
  ENNReal.ofReal θ • (volume.restrict (Ioo (0 : ℝ) 1)).withDensity
    (fun u => ENNReal.ofReal (u ^ (θ - 1)))

private theorem interpolationKernel_mass {θ : ℝ} (hθ : 0 < θ) :
    interpolationKernel θ univ = 1 := by
  have hr : -1 < θ - 1 := by linarith
  have hi : IntegrableOn (fun u : ℝ => u ^ (θ - 1)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hr).1.mono_set Ioo_subset_Ioc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u => u ^ (θ - 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with u hu
    exact Real.rpow_nonneg hu.1.le _
  have heval : (∫ u in Ioo (0 : ℝ) 1, u ^ (θ - 1)) = θ⁻¹ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hr), sub_add_cancel, Real.one_rpow, Real.zero_rpow hθ.ne', sub_zero,
      one_div]
  rw [interpolationKernel, Measure.smul_apply, smul_eq_mul, withDensity_apply _ .univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi hnn, heval,
    ← ENNReal.ofReal_mul hθ.le, mul_inv_cancel₀ hθ.ne', ENNReal.ofReal_one]

private theorem ae_pos_interpolationKernel (θ : ℝ) :
    ∀ᵐ u ∂interpolationKernel θ, (0 : ℝ) < u := by
  have h : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), u ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  exact (Measure.smul_absolutelyContinuous.trans
    (withDensity_absolutelyContinuous _ _)).ae_le (h.mono fun _ hu => hu.1)

private theorem halfLineNorm_mono_ae {q : ℝ≥0∞}
    {F G : ℝ → ℝ≥0∞} (hFG : F ≤ᵐ[dtOverT] G) :
    halfLineNorm q F ≤ halfLineNorm q G := by
  unfold halfLineNorm RearrangementSpec.halfLineNormValue
  split_ifs with h
  · exact essSup_mono_ae hFG
  · exact ENNReal.rpow_le_rpow
      (lintegral_mono_ae (hFG.mono fun _ hab => ENNReal.rpow_le_rpow hab ENNReal.toReal_nonneg))
      (one_div_nonneg.mpr ENNReal.toReal_nonneg)

private theorem halfLineNorm_const_mul {q : ℝ≥0∞} (hq : q ≠ 0) (c : ℝ≥0∞) {F : ℝ → ℝ≥0∞}
    (hF : Measurable F) :
    halfLineNorm q (fun t => c * F t) = c * halfLineNorm q F := by
  unfold halfLineNorm RearrangementSpec.halfLineNormValue
  split_ifs with h
  · exact ENNReal.essSup_const_mul
  · have hqR : q.toReal ≠ 0 := (ENNReal.toReal_pos hq h).ne'
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    rw [lintegral_const_mul _ (hF.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr ENNReal.toReal_nonneg),
      one_div, ENNReal.rpow_rpow_inv hqR]

/-- Hölder against the constant one gives the power-mean inequality with extended values. -/
private theorem lintegral_rpow_le_of_probability {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ u, G u ∂ν) ^ r ≤ ∫⁻ u, G u ^ r ∂ν := by
  rcases hr.eq_or_lt with h | h
  · simp [← h]
  have hconj := Real.HolderConjugate.conjExponent h
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj hG.aemeasurable
    (g := fun _ => 1) aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ] at hH
  have hr0 : r ≠ 0 := (zero_lt_one.trans h).ne'
  simpa only [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hr0, ENNReal.rpow_one]
    using ENNReal.rpow_le_rpow hH (zero_le_one.trans hr)

private theorem halfLineNorm_dilation_average_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ᵐ u ∂ν, 0 < u) {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    halfLineNorm q (fun t => ∫⁻ u, F (u * t) ∂ν) ≤ halfLineNorm q F := by
  have hjoint : Measurable (fun z : ℝ × ℝ => F (z.2 * z.1)) :=
    hF.comp (measurable_snd.mul measurable_fst)
  have : SigmaFinite dtOverT := by
    unfold dtOverT RearrangementSpec.dtOverTValue
    infer_instance
  unfold halfLineNorm RearrangementSpec.halfLineNormValue
  split_ifs with h
  · have hset : MeasurableSet {z : ℝ × ℝ | F (z.2 * z.1) ≤ essSup F dtOverT} :=
      measurableSet_le hjoint measurable_const
    have hbound : ∀ᵐ t ∂dtOverT, ∀ᵐ u ∂ν, F (u * t) ≤ essSup F dtOverT := by
      apply (Measure.ae_ae_comm (μ := dtOverT) (ν := ν) hset).mpr
      filter_upwards [hν] with u hu
      have ha : ∀ᵐ t ∂Measure.map (· * u) dtOverT, F t ≤ essSup F dtOverT := by
        rw [map_dtOverT_mul_pos hu]
        exact ENNReal.ae_le_essSup F
      simpa only [mul_comm u] using
        (ae_map_iff (by fun_prop : AEMeasurable (· * u) dtOverT)
          (measurableSet_le hF measurable_const)).mp ha
    apply essSup_le_of_ae_le _ ?_ isCobounded_le_of_bot
    filter_upwards [hbound] with t ht
    exact (lintegral_mono_ae ht).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  · have hqR : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono h hq
    apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr ENNReal.toReal_nonneg)
    calc
      (∫⁻ t, (∫⁻ u, F (u * t) ∂ν) ^ q.toReal ∂dtOverT) ≤
          ∫⁻ t, ∫⁻ u, F (u * t) ^ q.toReal ∂ν ∂dtOverT :=
        lintegral_mono fun t => lintegral_rpow_le_of_probability
          (hF.comp (measurable_id.mul_const t)) hqR
      _ = ∫⁻ u, ∫⁻ t, F (u * t) ^ q.toReal ∂dtOverT ∂ν :=
        lintegral_lintegral_swap ((hjoint.pow_const _).aemeasurable)
      _ = ∫⁻ t, F t ^ q.toReal ∂dtOverT := by
        have heq : (∫⁻ u, ∫⁻ t, F (u * t) ^ q.toReal ∂dtOverT ∂ν) =
            ∫⁻ _u, (∫⁻ t, F t ^ q.toReal ∂dtOverT) ∂ν := by
          apply lintegral_congr_ae
          filter_upwards [hν] with u hu
          simpa only [mul_comm u] using lintegral_dilate_dtOverT (hF.pow_const q.toReal) hu
        rw [heq, lintegral_const, measure_univ, mul_one]

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {f : X → E}

private theorem rearrangement_profile_le_K {θ p t : ℝ} (hp : 1 / p = 1 - θ)
    (hf : MemLebesgueSum μ 1 ∞ f) (ht : 0 < t) :
    ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t ≤
      ENNReal.ofReal t ^ (-θ) * lebesgueK μ 1 ∞ f t := by
  have hle : ENNReal.ofReal t * rearrangement μ f t ≤ lebesgueK μ 1 ∞ f t := by
    rw [lebesgueK_one_top_eq_lintegral_rearrangement hf ht, mul_comm]
    have hvol : volume (Ioo (0 : ℝ) t) = ENNReal.ofReal t := by
      rw [Real.volume_Ioo, sub_zero]
    rw [← hvol, ← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact antitone_rearrangement μ f hs.2.le
  calc
    _ = ENNReal.ofReal t ^ (-θ) * (ENNReal.ofReal t * rearrangement μ f t) := by
      have hpow : ENNReal.ofReal t ^ (-θ) * ENNReal.ofReal t = ENNReal.ofReal t ^ (1 / p) := by
        calc
          _ = ENNReal.ofReal t ^ (-θ) * ENNReal.ofReal t ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
          _ = _ := by
            rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
              show -θ + 1 = 1 / p by linarith]
      rw [← mul_assoc, hpow]
    _ ≤ _ := mul_le_mul_right hle _

private theorem K_profile_eq_dilation_average {θ p t : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hp : 1 / p = 1 - θ) (hf : MemLebesgueSum μ 1 ∞ f) (ht : 0 < t) :
    ENNReal.ofReal t ^ (-θ) * lebesgueK μ 1 ∞ f t =
      ENNReal.ofReal θ⁻¹ * ∫⁻ u, ENNReal.ofReal (u * t) ^ (1 / p) *
        rearrangement μ f (u * t) ∂interpolationKernel θ := by
  let R := rearrangement μ f
  have hR : Measurable R := measurable_rearrangement μ f
  have hd : Measurable (· * t) := by fun_prop
  have hm : Measure.map (· * t) (volume.restrict (Ioo (0 : ℝ) 1)) =
      ENNReal.ofReal t⁻¹ • volume.restrict (Ioo (0 : ℝ) t) :=
    map_restrict_volume_mul_pos ht measurableSet_Ioo (by
      ext u
      simp only [mem_preimage, mem_Ioo, mul_pos_iff_of_pos_right ht]
      exact and_congr_right fun _ => by
        simpa only [one_mul] using (mul_lt_mul_iff_left₀ ht : u * t < 1 * t ↔ u < 1))
  have hchange : (∫⁻ u in Ioo (0 : ℝ) 1, R (u * t) ∂volume) =
      ENNReal.ofReal t⁻¹ * lebesgueK μ 1 ∞ f t := by
    rw [← lintegral_map hR hd, hm, lintegral_smul_measure, smul_eq_mul,
      lebesgueK_one_top_eq_lintegral_rearrangement hf ht]
  have hweight : Measurable (fun u : ℝ => ENNReal.ofReal (u ^ (θ - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  have hprofile : Measurable (fun u : ℝ => ENNReal.ofReal (u * t) ^ (1 / p) * R (u * t)) :=
    (hd.ennreal_ofReal.pow_const _).mul (hR.comp hd)
  rw [interpolationKernel, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hθ.le), inv_mul_cancel₀ hθ.ne',
    ENNReal.ofReal_one, one_mul, lintegral_withDensity_eq_lintegral_mul _ hweight hprofile]
  have hintegrand :
      (∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ (θ - 1)) *
        (ENNReal.ofReal (u * t) ^ (1 / p) * R (u * t)) ∂volume) =
      ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal t ^ (1 / p) * R (u * t) ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
    rw [← ENNReal.ofReal_rpow_of_pos hu.1, ENNReal.ofReal_mul hu.1.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith : 0 ≤ 1 / p), ← mul_assoc,
      ← mul_assoc, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr hu.1).ne' ENNReal.ofReal_ne_top,
      show θ - 1 + 1 / p = 0 by linarith, ENNReal.rpow_zero, one_mul]
  simp only [Pi.mul_apply]
  have hRd : Measurable (fun u => R (u * t)) := hR.comp hd
  rw [hintegrand, lintegral_const_mul _ hRd, hchange, ← mul_assoc]
  have hinv : ENNReal.ofReal t⁻¹ = ENNReal.ofReal t ^ (-1 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_pos ht, Real.rpow_neg_one]
  rw [hinv, ← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top,
    show 1 / p + -1 = -θ by linarith]

/-- The exact K-functional and its norm comparison, with constants `1` and `1 / θ`. -/
theorem l1LInfinityInterpolation (hf : MemLebesgueSum μ 1 ∞ f) :
    (∀ ⦃t : ℝ⦄, 0 < t →
      lebesgueK μ 1 ∞ f t = ∫⁻ s in Ioo (0 : ℝ) t, rearrangement μ f s ∂volume) ∧
    (∀ ⦃θ p : ℝ⦄ ⦃q : ℝ≥0∞⦄, 0 < θ → θ < 1 → 1 / p = 1 - θ → 1 ≤ q →
      lorentzSize μ p q f ≤ l1LInfinityInterpolationSize μ θ q f ∧
      l1LInfinityInterpolationSize μ θ q f ≤ ENNReal.ofReal θ⁻¹ * lorentzSize μ p q f) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    exact lebesgueK_one_top_eq_lintegral_rearrangement hf ht
  · intro θ p q hθ hθ₁ hp hq
    let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t ^ (1 / p) * rearrangement μ f t
    let G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t ^ (-θ) * lebesgueK μ 1 ∞ f t
    let A : ℝ → ℝ≥0∞ := fun t => ∫⁻ u, F (u * t) ∂interpolationKernel θ
    change halfLineNorm q F ≤ halfLineNorm q G ∧
      halfLineNorm q G ≤ ENNReal.ofReal θ⁻¹ * halfLineNorm q F
    have hF : Measurable F :=
      (measurable_id.ennreal_ofReal.pow_const _).mul (measurable_rearrangement μ f)
    have : IsProbabilityMeasure (interpolationKernel θ) := ⟨interpolationKernel_mass hθ⟩
    have hA : Measurable A :=
      (hF.comp (measurable_snd.mul measurable_fst)).lintegral_prod_right'
    constructor
    · exact halfLineNorm_mono_ae
        (ae_pos_dtOverT.mono fun _ ht => rearrangement_profile_le_K hp hf ht)
    · calc
        halfLineNorm q G ≤ halfLineNorm q (fun t => ENNReal.ofReal θ⁻¹ * A t) :=
          halfLineNorm_mono_ae
            (ae_pos_dtOverT.mono fun _ ht => (K_profile_eq_dilation_average hθ hθ₁ hp hf ht).le)
        _ = ENNReal.ofReal θ⁻¹ * halfLineNorm q A := halfLineNorm_const_mul (zero_lt_one.trans_le hq).ne' _ hA
        _ ≤ _ := mul_le_mul_right
          (halfLineNorm_dilation_average_le (ae_pos_interpolationKernel θ) hF hq) _

end

end AN06.Interpolation
