import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RoughDensity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Tail

open Filter
open LocalUniformity (archimedeanTwist initialSegment modelLog modelLogLog modelCutoff
  modelLower modelUpper modelHeight roughDensity roughNumbers completeExtension)
open LocalUniformity.ModelSpec (coefficient)
open LocalUniformity.TailSpec (roughCount)

namespace OrdinaryV89.RoughDensity

open RoughDensitySpec

theorem smooth_tail : smoothTailStatement :=
  LocalUniformity.Tail.smooth_tail

theorem rough_count_asymptotic : roughCountAsymptoticStatement :=
  LocalUniformity.Tail.rough_count_asymptotic

theorem density_scale : densityScaleStatement :=
  LocalUniformity.Tail.density_scale

private theorem twist_norm (t : ℝ) (n : ℕ) : ‖archimedeanTwist t n‖ = 1 := by
  simp only [archimedeanTwist, Complex.norm_exp, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, sub_zero, Real.exp_zero]

private theorem coefficient_numerator_bound (X : ℝ) (f : ArithmeticSequence)
    (a : LocalUniformity.ModelPair) (hf : OneBounded f) : by
  classical
  exact
    ‖∑ n ∈ (prefixIndices (modelUpper X)).filter (· ∈ roughNumbers (modelCutoff X)),
      completeExtension f n * star (characterSequence a.xi.character n) *
        archimedeanTwist (-a.tau) n‖ ≤ (roughCount (modelCutoff X) (modelUpper X) : ℝ) := by
  classical
  have hcomplete := (ModelDefs.complete_extension f).2.2 hf
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) ?_).trans_eq ?_)
  · intro n hn
    have hn' : 0 < n := ((Finset.mem_filter.mp hn).2 :
      n ∈ roughNumbers (modelCutoff X)).1
    have hchar : ‖characterSequence a.xi.character n‖ ≤ 1 :=
      a.xi.character.norm_le_one _
    rw [norm_mul, twist_norm, mul_one, norm_mul, norm_star]
    simpa using mul_le_mul (hcomplete n hn') hchar (norm_nonneg _) zero_le_one
  · have hindices : prefixIndices (modelUpper X) = Finset.Ioc 0 ⌊modelUpper X⌋₊ := by
      ext n
      simp [prefixIndices, initialSegment, Nat.succ_le_iff]
    simp [hindices, roughCount]

theorem coefficient_size : coefficientSizeStatement := by
  intro ε hε
  obtain ⟨K, hK, hcount⟩ := rough_count_asymptotic 1 one_pos
  obtain ⟨c, C, hc, _, hdensity⟩ := density_scale
  have hlog : Tendsto modelLog atTop atTop := Real.tendsto_log_atTop
  have hloglog : Tendsto modelLogLog atTop atTop := Real.tendsto_log_atTop.comp hlog
  have hslow := hlog.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 2)).def (show 0 < ε * c / K by positivity))
  filter_upwards [hcount, hdensity, hslow, hlog.eventually_ge_atTop 1,
    hloglog.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
    with X hcount hdensity hslow hL hl hX
  have hLpos : 0 < modelLog X := zero_lt_one.trans_le hL
  have hlpos : 0 < modelLogLog X := zero_lt_one.trans_le hl
  have hlsq : 0 < modelLogLog X ^ 2 := pow_pos hlpos _
  have hδlower : c ≤ roughDensity (modelCutoff X) * modelLogLog X ^ 2 := by
    apply (div_le_iff₀ hlsq).mp
    simpa only [modelCutoff, Real.log_exp] using hdensity.1
  have hδ : 0 < roughDensity (modelCutoff X) :=
    pos_of_mul_pos_left (hc.trans_le hδlower) hlsq.le
  have hsmall : K * modelLog X ^ (-(1 : ℝ)) ≤ ε * roughDensity (modelCutoff X) := by
    change ‖modelLogLog X ^ 2‖ ≤ ε * c / K * ‖modelLog X‖ at hslow
    rw [Real.norm_of_nonneg hlsq.le, Real.norm_of_nonneg hLpos.le,
      div_mul_eq_mul_div, le_div_iff₀ hK] at hslow
    rw [Real.rpow_neg hLpos.le, Real.rpow_one, ← div_eq_mul_inv, div_le_iff₀ hLpos]
    apply le_of_mul_le_mul_right _ hlsq
    calc
      K * modelLogLog X ^ 2 ≤ ε * c * modelLog X := by
        simpa only [mul_comm K] using hslow
      _ ≤ (ε * roughDensity (modelCutoff X) * modelLog X) * modelLogLog X ^ 2 := by
        calc
          ε * c * modelLog X ≤ ε * (roughDensity (modelCutoff X) * modelLogLog X ^ 2) *
              modelLog X :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδlower hε.le) hLpos.le
          _ = _ := by ring
  intro f a hf hmult ha
  rcases hmult with hmult | hzero
  · by_cases hcenter : |a.tau| ≤ modelHeight X / 2
    · have hU : 0 < modelUpper X :=
        mul_pos (zero_lt_one.trans_le hX) (Real.exp_pos _)
      have hLU : modelLower X ≤ modelUpper X := by
        apply mul_le_mul_of_nonneg_left _ (zero_lt_one.trans_le hX).le
        exact Real.exp_le_exp.mpr (neg_le_self (pow_nonneg hlpos.le _))
      have hcountUpper := (abs_le.mp (hcount (modelUpper X) hLU le_rfl)).2
      rw [ModelDefs.coefficient_central f X a hmult hcenter, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hU hδ).le, div_le_iff₀ (mul_pos hU hδ)]
      refine (coefficient_numerator_bound X f a hf).trans ?_
      calc
        _ ≤ roughDensity (modelCutoff X) * modelUpper X +
            K * modelUpper X * modelLog X ^ (-(1 : ℝ)) := by linarith
        _ = modelUpper X *
            (roughDensity (modelCutoff X) + K * modelLog X ^ (-(1 : ℝ))) := by ring
        _ ≤ modelUpper X * (roughDensity (modelCutoff X) + ε * roughDensity (modelCutoff X)) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hsmall _) hU.le
        _ = _ := by ring
    · rw [ModelDefs.coefficient_outer f X a (lt_of_not_ge hcenter), norm_zero]
      positivity
  · rw [(ModelDefs.zero_model f X a hzero ha).2.1, norm_zero]
    positivity

end OrdinaryV89.RoughDensity
