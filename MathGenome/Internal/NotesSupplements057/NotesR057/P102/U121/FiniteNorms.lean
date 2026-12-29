import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.FiniteNorms
import MathGenome.Internal.FourierSobolev.P102.Sobolev.TrudingerMoser

open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev P102.Sobolev.TrudingerMoser
open scoped ENNReal

namespace NotesR057.P102.U121

/-- R057-P1-02-121. A common bound on the complex gradient unit ball. -/
theorem complexFiniteNorms : Specs.NotesR057.P102.U121.complexFiniteNorms := by
  intro d hd
  let : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
  intro Ω hΩ hbounded r hr hfin
  obtain ⟨C, _, hC⟩ := trudinger_moser_upperBound d hd
  have hp : 0 < r.toReal := ENNReal.toReal_pos hr.ne' hfin.ne
  obtain ⟨K, hk, hdom⟩ := power_le_exponential (sharpCoefficient_pos hd)
    (criticalPower_pos hd) hp
  let μ := volume.restrict (Ω : Set (Space d))
  let M := ENNReal.ofReal K * (ENNReal.ofReal C * volume (Ω : Set (Space d)))
  have hM : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbounded.measure_lt_top)
  have hB : M ^ (1 / r.toReal) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hM.ne
  refine ⟨_, hB, fun u hu => ?_⟩
  let f : Space d → ℂ := sobolevUnderlying u.val
  have hf : AEStronglyMeasurable f μ := (Lp.memLp (sobolevUnderlying u.val)).aestronglyMeasurable
  let g := fun x => ENNReal.ofReal (Real.exp (sharpCoefficient d * ‖f x‖ ^ criticalPower d))
  have hmoment : (∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ) ≤ M := by
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal K * g x ∂μ := by
        refine lintegral_mono fun x => ?_
        dsimp only [g]
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
          ← ENNReal.ofReal_mul hk.le]
        exact ENNReal.ofReal_le_ofReal (hdom _ (norm_nonneg _))
      _ = ENNReal.ofReal K * ∫⁻ x, g x ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ M := mul_le_mul_right (hC ℂ Ω hΩ hbounded u hu) _
  have hnorm : eLpNorm f r μ ≤ M ^ (1 / r.toReal) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr.ne' hfin.ne hf]
    exact ENNReal.rpow_le_rpow hmoment (by positivity)
  exact ⟨hnorm.trans_lt hB, hnorm⟩

end NotesR057.P102.U121
