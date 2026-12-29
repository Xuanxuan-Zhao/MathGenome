import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.VariationDefs

open Set MeasureTheory Filter
open D11.Ch12.BvDerivative

namespace FourVolumes.AN01

theorem bv_differentiation (F : ℝ → ℝ) {a b : ℝ} (hab : a < b) (hF : BV F a b) :
    (∀ᵐ x ∂volume.restrict (Ioo a b), HasDerivAt F (deriv F x) x) ∧
    IntegrableOn (deriv F) (Icc a b) ∧
    (∫ x in a..b, |deriv F x|) ≤ (variation F a b).toReal := by
  obtain ⟨N, _, _, hN, hd, _, _, hi, hb⟩ :=
    D11.Ch12.BvDerivative.bv_differentiation F hab hF
  have he : zeroExtendedDerivative F a b =ᵐ[volume.restrict (Ioo a b)] deriv F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact indicator_of_mem hx _
  refine ⟨?_, ?_, ?_⟩
  · rw [ae_restrict_iff' measurableSet_Ioo]
    have hn : ∀ᵐ x ∂volume, x ∉ N := by simpa only [ae_iff, not_not, setOf_mem_eq] using hN
    filter_upwards [hn] with x hx hxab
    exact (hd x hxab hx).differentiableAt.hasDerivAt
  · rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
    exact hi.restrict.congr he
  · rw [intervalIntegral.integral_of_le hab.le, ← restrict_Ioo_eq_restrict_Ioc] at hb ⊢
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hb
    filter_upwards [he] with x hx
    simp only [hx, Real.norm_eq_abs]

theorem monotone_deriv_nonneg (F : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hF : MonotoneOn F (Icc a b)) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ deriv F x := by
  obtain ⟨_, _, _, _, _, _, _, hn, _, _⟩ :=
    D11.Ch12.MonotoneDifferentiation.monotone_differentiation F hab hF
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  simpa only [D11.Ch12.MonotoneDifferentiation.zeroExtendedDerivative,
    indicator_of_mem hx] using hn x

end FourVolumes.AN01
