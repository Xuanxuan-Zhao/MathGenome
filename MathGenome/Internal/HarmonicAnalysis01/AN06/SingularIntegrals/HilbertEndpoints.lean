import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.HilbertOperator
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HilbertEndpoints
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The same open interval indicator witnesses failure at both strong endpoints. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace AN06.SingularIntegrals

open ExpandedFA.SingularIntegrals.HilbertTransform
open _root_.Specs.ExpandedFA.SingularIntegrals.HilbertTransform
  (IndicatorFormula EndpointFailure indicatorImage indicatorL2 truncated)
open _root_.Specs.AN06.SingularIntegrals.HilbertEndpoints

noncomputable section

abbrev hilbertIntervalInput : ComplexL2 := intervalInput

abbrev hilbertIntervalImage : ℝ → ℂ := intervalImage

theorem hilbert_interval_input : intervalInputSpec := by
  refine ⟨indicatorConstLp_coeFn, ?_, ?_⟩ <;>
    exact memLp_indicator_const _ measurableSet_Ioo.nullMeasurableSet _ (Or.inr (by
      simp [Real.volume_Ioo]))

private lemma openIndicator_ae_eq_closed :
    (Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) =ᵐ[volume]
      (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) :=
  indicator_ae_eq_of_ae_eq_set Ioo_ae_eq_Icc

private lemma intervalInput_eq_closed : hilbertIntervalInput = indicatorL2 ℂ := by
  apply Lp.ext
  exact hilbert_interval_input.1.trans
    (openIndicator_ae_eq_closed.trans indicatorConstLp_coeFn.symm)

theorem hilbert_interval_formula : intervalFormulaType := by
  change (hilbert hilbertIntervalInput : ℝ → ℂ) =ᵐ[volume] hilbertIntervalImage
  rw [intervalInput_eq_closed]
  exact complex_indicator_formula.1

theorem hilbert_interval_off_support : intervalOffSupportType := by
  intro x hx
  change IntegrableOn (fun y : ℝ => hilbertKernel (x - y)) (Ioo (0 : ℝ) 1) volume ∧
    (∫ y in Ioo (0 : ℝ) 1, hilbertKernel (x - y)) = hilbertIntervalImage x
  have hcont : ContinuousOn (fun y : ℝ => hilbertKernel (x - y)) (Icc (0 : ℝ) 1) := by
    unfold hilbertKernel
    apply ContinuousOn.inv₀ (by fun_prop)
    intro y hy
    have hxy : x ≠ y := fun h => hx (h.symm ▸ hy)
    exact_mod_cast mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hxy)
  refine ⟨hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  have hchange := (Homeomorph.subLeft x).measurableEmbedding.setIntegral_map
    (μ := (volume : Measure ℝ)) hilbertKernel (Ioo (x - 1) x)
  have hpre : (Homeomorph.subLeft x) ⁻¹' Ioo (x - 1) x = Ioo (0 : ℝ) 1 := by
    ext y
    change (x - 1 < x - y ∧ x - y < x) ↔ (0 < y ∧ y < 1)
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hm : MeasurePreserving (Homeomorph.subLeft x) volume volume :=
    volume.measurePreserving_sub_left x
  rw [hm.map_eq, hpre] at hchange
  calc
    _ = ∫ t in Ioo (x - 1) x, hilbertKernel t := hchange.symm
    _ = ∫ t in (x - 1)..x, hilbertKernel t := by
      rw [intervalIntegral.integral_of_le (by linarith : x - 1 ≤ x),
        restrict_Ioo_eq_restrict_Ioc]
    _ = hilbertIntervalImage x := by
      have hzero : (0 : ℝ) ∉ uIcc (x - 1) x := by
        rw [uIcc_of_le (by linarith : x - 1 ≤ x)]
        intro h
        exact hx ⟨h.2, by linarith [h.1]⟩
      simp only [hilbertKernel, ← Complex.ofReal_inv, intervalIntegral.integral_ofReal,
        hilbertIntervalImage, intervalImage]
      simp_rw [mul_inv_rev, mul_comm _ Real.pi⁻¹]
      rw [intervalIntegral.integral_const_mul, integral_inv hzero, Real.log_abs]

theorem hilbert_interval_principal_value : intervalPrincipalValueType := by
  intro x hx0 hx1
  change Tendsto (fun ε : ℝ =>
    truncated ε ((Ioo (0 : ℝ) 1).indicator (fun _ => (1 : ℂ))) x)
      (𝓝[>] 0) (𝓝 (hilbertIntervalImage x))
  exact (complex_indicator_formula.2 x hx0 hx1).congr
    (fun ε => (truncated_congr_ae openIndicator_ae_eq_closed ε x).symm)

theorem hilbert_endpoint_failure : endpointFailureType := by
  change ¬ MemLp (hilbert hilbertIntervalInput : ℝ → ℂ) 1 volume ∧
    ¬ MemLp (hilbert hilbertIntervalInput : ℝ → ℂ) ∞ volume
  rw [intervalInput_eq_closed]
  exact complex_endpoint_failure

end
end AN06.SingularIntegrals
