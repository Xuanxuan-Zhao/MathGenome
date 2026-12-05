import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.Rearrangement
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.WeakMoment
import MathGenome.Internal.FourierSobolev.P102.U2.WeakNorms

open MeasureTheory Set
open scoped ENNReal

namespace AN06.SingularIntegrals

open Interpolation (weakSize)

/-- On a set of finite positive measure, the average of the δ-th power of the
norm is controlled by the weak-L¹ size divided by that measure, to power δ. -/
theorem localWeakL1Moment : WeakMomentSpec.LocalWeakL1Moment := by
  intro X F _ _ μ v hv δ hδ hδ₁ E _ hE₀ hEfin
  let m := μ E
  let V := weakSize μ 1 v
  let C := ENNReal.ofReal (1 / (1 - δ))
  change (∫⁻ x in E, ENNReal.ofReal (‖v x‖ ^ δ) ∂μ) / m ≤ C * (V / m) ^ δ
  calc
    _ ≤ (m ^ (1 - δ) * (C * V ^ δ)) / m :=
      ENNReal.div_le_div_right (P102.U2.localMoment_le μ v hv δ hδ hδ₁ E hEfin) m
    _ = C * (V / m) ^ δ := by
      rw [ENNReal.rpow_sub 1 δ hE₀.ne' hEfin.ne, ENNReal.rpow_one,
        ENNReal.div_rpow_of_nonneg _ _ hδ.le]
      calc
        _ = (C * (V ^ δ / m ^ δ)) * (m / m) := by
          simp only [m, div_eq_mul_inv]
          ac_rfl
        _ = _ := by rw [ENNReal.div_self hE₀.ne' hEfin.ne, mul_one]

/-- The same local estimate for the ordinary integral when the weak size is finite. -/
theorem localWeakL1Moment_real : WeakMomentSpec.LocalWeakL1MomentReal := by
  intro X F _ _ μ v hv hV δ hδ hδ₁ E hE hE₀ hEfin
  have hbound := localWeakL1Moment μ v hv δ hδ hδ₁ E hE hE₀ hEfin
  have hrhs : ENNReal.ofReal (1 / (1 - δ)) * (weakSize μ 1 v / μ E) ^ δ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hδ.le (ENNReal.div_ne_top hV.ne hE₀.ne'))
  have hfinite : (∫⁻ x in E, ENNReal.ofReal (‖v x‖ ^ δ) ∂μ) < ∞ := by
    have h := ENNReal.mul_lt_top (hbound.trans_lt (lt_top_iff_ne_top.mpr hrhs)) hEfin
    rwa [ENNReal.div_mul_cancel hE₀.ne' hEfin.ne] at h
  have hnonneg : 0 ≤ᵐ[μ.restrict E] (fun x => ‖v x‖ ^ δ) :=
    ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg (v x)) δ
  have hmeas : AEStronglyMeasurable (fun x => ‖v x‖ ^ δ) (μ.restrict E) :=
    (hv.restrict.pow_const δ).aestronglyMeasurable
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal hnonneg).mpr hfinite⟩, ?_⟩
  have hreal := ENNReal.toReal_mono hrhs hbound
  rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← ENNReal.toReal_rpow, ENNReal.toReal_div] at hreal
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hmeas]
  exact hreal

end AN06.SingularIntegrals
