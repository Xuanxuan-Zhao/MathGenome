import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D03_05
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open MeasureTheory Filter Topology
open scoped CompactlySupported BoundedContinuousFunction
namespace JointAnalysis.AN03.D03_05

theorem lossOfMass : Specs.JointAnalysis.AN03.D03_05.lossOfMass := by
  intro α hα hα' ν μ
  have mass : ν Set.univ = ENNReal.ofReal (1 - α) := by
    simp [ν, Measure.smul_apply]
  have prob : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    constructor
    simp [μ, Measure.add_apply, mass, Measure.smul_apply,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hα'.le) hα.le]
  have : IsFiniteMeasure ν := ⟨by rw [mass]; exact ENNReal.ofReal_lt_top⟩
  have vague : ∀ f : C_c(ℝ, ℝ), Tendsto (fun n => ∫ x, f x ∂μ n) atTop
      (𝓝 (∫ x, f x ∂ν)) := by
    intro f
    obtain ⟨b, hb⟩ := f.hasCompactSupport.isCompact.bddAbove
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)] with n hn
    have hf : f ((n : ℝ) + 1) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hx =>
        (hn.trans (lt_add_one (n : ℝ))).not_ge (hb hx)
    dsimp only [μ]
    rw [integral_add_measure
      ((map_continuous f).integrable_of_hasCompactSupport f.hasCompactSupport : Integrable f ν)
      ((integrable_dirac (a := (n : ℝ) + 1) (f := ⇑f) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [integral_smul_measure, integral_dirac, hf, smul_zero, add_zero]
  refine ⟨prob, mass, vague, ?_⟩
  rintro ⟨s, hs, ρ, weak⟩
  have eq : ν = (ρ : Measure ℝ) := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    exact tendsto_nhds_unique ((vague f).comp hs.tendsto_atTop)
      (weak f.toBoundedContinuousFunction)
  have lt : ν Set.univ < 1 := by
    rw [mass, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    exact sub_lt_self _ hα
  rw [eq, measure_univ] at lt
  exact lt_irrefl _ lt

end JointAnalysis.AN03.D03_05
