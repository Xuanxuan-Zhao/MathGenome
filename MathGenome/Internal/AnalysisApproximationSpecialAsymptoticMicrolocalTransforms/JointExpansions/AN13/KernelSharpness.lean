import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KernelSharpness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory Set Filter
open scoped ENNReal
namespace JointExpansions.AN13
open ENNReal.HolderConjugate

variable {μ : Measure ℝ} {K : ℝ → ℝ} {p q : ℝ≥0∞} {C : ℝ}

private theorem unsignedTest (hK : MemLp K ∞ μ)
    (hC : ∀ g : ℝ → ℝ, MemLp g p μ → |∫ t, K t * g t ∂μ| ≤ C * lpNorm g p μ)
    (f : ℝ → ℝ) (hf : MemLp f p μ) :
    (∫ t, ‖K t‖ * f t ∂μ) ≤ C * lpNorm f p μ := by
  classical
  let s := {x | K x ≤ 0}
  have hs : NullMeasurableSet s μ := hK.aestronglyMeasurable.nullMeasurableSet_le aestronglyMeasurable_const
  let g := s.piecewise (-f) f
  have hg : AEStronglyMeasurable g μ :=
    AEStronglyMeasurable.piecewise hs hf.aestronglyMeasurable.neg.restrict hf.aestronglyMeasurable.restrict
  have hn : ∀ᵐ x ∂μ, ‖g x‖ = ‖f x‖ := Eventually.of_forall fun x => by
    by_cases hx : x ∈ s <;> simp [g, hx]
  have he : (fun t => ‖K t‖ * f t) = fun t => K t * g t := by
    funext t
    by_cases ht : K t ≤ 0
    · simp [g, s, ht, Real.norm_eq_abs, abs_of_nonpos ht]
    · simp [g, s, ht, Real.norm_eq_abs, abs_of_pos (lt_of_not_ge ht)]
  have hl : lpNorm g p μ = lpNorm f p μ :=
    congrArg ENNReal.toReal (eLpNorm_congr_norm_ae hg hf.aestronglyMeasurable hn (p := p))
  rw [he, ← hl]
  exact (le_abs_self _).trans (hC g (hf.mono hg (hn.mono fun _ h => h.le)))

private theorem upperBound [p.HolderConjugate q] (hK : MemLp K q μ)
    (g : ℝ → ℝ) (hg : MemLp g p μ) :
    |∫ t, K t * g t ∂μ| ≤ lpNorm K q μ * lpNorm g p μ := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  change (∫ a, ‖(K * g) a‖ ∂μ) ≤ _
  rw [← lpNorm_one_eq_integral_norm (hK.aestronglyMeasurable.mul hg.aestronglyMeasurable)]
  simp only [← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hK.eLpNorm_ne_top hg.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm (p := q) (q := p) (r := 1) hK.aestronglyMeasurable hg.aestronglyMeasurable)

variable [IsFiniteMeasure μ]

private theorem endpointOne (hμ : μ ≠ 0) (hK : MemLp K ∞ μ) (hc : 0 ≤ C)
    (hC : ∀ g : ℝ → ℝ, MemLp g 1 μ → |∫ t, K t * g t ∂μ| ≤ C * lpNorm g 1 μ) :
    lpNorm K ∞ μ ≤ C := by
  have ha : (fun t => ‖K t‖) ≤ᵐ[μ] fun _ => C := by
    apply ae_le_of_forall_setIntegral_le (hK.integrable le_top).norm (integrable_const C)
    intro s hs _
    have hi : MemLp (s.indicator (fun _ => (1 : ℝ))) 1 μ :=
      (memLp_const _).indicator hs.nullMeasurableSet
    have ht := unsignedTest hK hC _ hi
    rw [lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at ht
    have he : (fun t => ‖K t‖ * s.indicator (fun _ => (1 : ℝ)) t) =
        s.indicator (fun t => ‖K t‖) := by
      funext t
      by_cases h : t ∈ s <;> simp [h]
    have hn : (fun t => ‖s.indicator (fun _ => (1 : ℝ)) t‖) =
        s.indicator (fun _ => (1 : ℝ)) := by
      funext t
      by_cases h : t ∈ s <;> simp [h]
    rw [he, hn, integral_indicator hs, integral_indicator hs, setIntegral_const] at ht
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using ht
  calc
    _ ≤ lpNorm (fun _ : ℝ => C) ∞ μ := by
      apply ENNReal.toReal_mono (memLp_const C).eLpNorm_ne_top
      apply eLpNorm_mono_ae hK.aestronglyMeasurable
      simpa [Real.norm_eq_abs, abs_of_nonneg hc, EventuallyLE] using ha
    _ = C := by simp [lpNorm_const ENNReal.top_ne_zero hμ, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem interior [p.HolderConjugate q] (hp : p ≠ ∞) (hq : q ≠ ∞)
    (hK : MemLp K ∞ μ) (hc : 0 ≤ C)
    (hC : ∀ g : ℝ → ℝ, MemLp g p μ → |∫ t, K t * g t ∂μ| ≤ C * lpNorm g p μ) :
    lpNorm K q μ ≤ C := by
  have hp0 := ENNReal.HolderConjugate.ne_zero p q
  have hq0 := ENNReal.HolderConjugate.ne_zero q p
  have hr := ENNReal.HolderConjugate.toReal_of_ne_top hq hp
  let f := fun t => ‖K t‖ ^ (q.toReal - 1)
  have hf : MemLp f p μ := by
    have h := (hK.mono_exponent (show q ≤ ∞ from le_top)).norm_rpow_div (q / p)
    have hd : q / (q / p) = p := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inl hq0) (.inl hq),
        inv_inv, ENNReal.mul_inv_cancel_left hq0 hq]
    rw [hd, ENNReal.toReal_div, hr.div_conj_eq_sub_one] at h
    exact h
  have ht := unsignedTest hK hC f hf
  have he : (fun t => ‖K t‖ * f t) = fun t => ‖K t‖ ^ q.toReal := by
    funext t
    unfold f
    conv_rhs => rw [← sub_add_cancel q.toReal 1,
      Real.rpow_add_of_nonneg (norm_nonneg _) hr.sub_one_pos.le zero_le_one, Real.rpow_one]
    exact mul_comm _ _
  have hn : (fun t => ‖f t‖ ^ p.toReal) = fun t => ‖K t‖ ^ q.toReal := by
    funext t
    unfold f
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), hr.sub_one_mul_conj]
  rw [he, lpNorm_eq_integral_norm_rpow_toReal hp0 hp hf.aestronglyMeasurable, hn] at ht
  rw [lpNorm_eq_integral_norm_rpow_toReal hq0 hq hK.aestronglyMeasurable]
  let I := ∫ t, ‖K t‖ ^ q.toReal ∂μ
  have hi : 0 ≤ I := integral_nonneg fun t => Real.rpow_nonneg (norm_nonneg _) _
  change I ^ q.toReal⁻¹ ≤ C
  rcases hi.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (inv_ne_zero (ENNReal.toReal_pos hq0 hq).ne')]
    exact hc
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos h p.toReal⁻¹)
  rw [← Real.rpow_add h, hr.inv_add_inv_eq_one, Real.rpow_one]
  exact ht

theorem kernelSharpness : KernelSharpness := by
  intro a b hab K p q hpq μ hK
  have hμ : μ ≠ 0 := by
    unfold μ
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Icc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  refine ⟨upperBound (hK.mono_exponent le_top), ?_⟩
  intro C hC
  change ∀ g : ℝ → ℝ, MemLp g p μ → |∫ t, K t * g t ∂μ| ≤ C * lpNorm g p μ at hC
  have h1 : MemLp (fun _ : ℝ => (1 : ℝ)) p μ := memLp_const _
  have hp0 := ENNReal.HolderConjugate.ne_zero p q
  have hc : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hC _ h1)
    rw [lpNorm_const hp0 hμ, norm_one, one_mul] at h
    have hm : 0 < μ.real univ := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ)
      (measure_ne_top _ _)
    exact nonneg_of_mul_nonneg_left h (Real.rpow_pos_of_pos hm _)
  by_cases hq : q = ∞
  · have hp := (eq_top_iff_eq_one q p).mp hq
    subst p q
    exact endpointOne hμ hK hc hC
  by_cases hp : p = ∞
  · have hq1 := (eq_top_iff_eq_one p q).mp hp
    subst p q
    have ht := unsignedTest hK hC _ h1
    rw [lpNorm_one_eq_integral_norm hK.aestronglyMeasurable]
    simpa [lpNorm_const ENNReal.top_ne_zero hμ] using ht
  exact interior hp hq hK hc hC

end JointExpansions.AN13
