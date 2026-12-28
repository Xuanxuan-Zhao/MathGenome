import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Multiplication
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.PvmLocal

noncomputable section
open MeasureTheory Filter ExpandedFA.Models.CoordinateMultiplicationModel
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
namespace FourVolumeAnalysis.AN09

theorem multiplicationIndicatorAction : MultiplicationSpec.indicatorAction :=
  fun μ _ hB f => indicator_representative μ hB f

theorem multiplicationDiagonalDensity : MultiplicationSpec.diagonalDensity := by
  intro μ f
  ext B hB
  rw [(coordinatePVM μ).diagonalMeasure_apply f B hB, withDensity_apply _ hB,
    l2_norm_sq, ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      (Eventually.of_forall fun _ => sq_nonneg _), ← lintegral_indicator hB]
  apply lintegral_congr_ae
  filter_upwards [multiplicationIndicatorAction μ B hB f] with r hr
  rw [hr]
  by_cases h : r ∈ B <;> simp [h]

theorem multiplicationIntegralAction : MultiplicationSpec.integralAction := by
  intro μ h hh
  have laws := truncationLaws (coordinatePVM (M := ℂ) μ) h hh
  constructor
  · intro f
    have hm : AEStronglyMeasurable (fun r => h r * f r) μ :=
      hh.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
    have hf : AEStronglyMeasurable (fun r => ‖f r‖ ^ 2) μ := (Lp.aestronglyMeasurable f).norm.pow 2
    have hp : AEStronglyMeasurable (fun r => ‖h r * f r‖ ^ 2) μ := hm.norm.pow 2
    rw [laws.1 f, multiplicationDiagonalDensity μ f,
      lintegral_withDensity_eq_lintegral_mul₀
        hf.aemeasurable.ennreal_ofReal
        ((hh.norm.pow_const 2).aemeasurable.ennreal_ofReal),
      memLp_two_iff_integrable_sq_norm hm, Integrable,
      hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
      and_iff_right hp]
    apply Iff.of_eq
    congr 1
    apply lintegral_congr
    intro r
    rw [Pi.mul_apply, norm_mul, mul_pow, mul_comm (‖h r‖ ^ 2),
      ENNReal.ofReal_mul (sq_nonneg _)]
  · intro f
    obtain ⟨⟨C⟩, hC⟩ := realizationLaws (coordinatePVM (M := ℂ) μ)
    have ht := laws.2.2.2.2.1 f
    obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
    have rep (n : ℕ) :
        ⇑((coordinatePVM μ).spectralIntegral (truncation h (ns n)) f.val) =ᵐ[μ]
          fun r => truncation h (ns n) r * f.val r := by
      have hb := boundedMeasurable_truncation hh (ns n)
      rw [← (hC C).2.1 _ hb]
      exact bounded_integral_representative μ C _ hb f.val
    filter_upwards [hlim, ae_all_iff.mpr rep] with r hr hs
    have hp := ((truncation_tendsto h r).comp hns.tendsto_atTop).mul_const (f.val r)
    exact tendsto_nhds_unique hr (hp.congr fun n => (hs n).symm)

end FourVolumeAnalysis.AN09
