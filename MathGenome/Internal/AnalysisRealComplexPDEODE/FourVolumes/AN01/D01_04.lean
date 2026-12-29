import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CantorPath
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.SignedData

open Set MeasureTheory

namespace FourVolumes.AN01

open D11.Ch12.SingularContinuousCounterexample D11.Ch12.ScalarStieltjesCorrespondence

theorem cantorStaircaseExample :
    ContinuousOn cantorPath (Icc 0 1) ∧ Monotone cantorPath ∧
    MapsTo cantorPath (Icc 0 1) (Icc 0 1) ∧ cantorPath 0 = 0 ∧ cantorPath 1 = 1 ∧
    (∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt cantorPath 0 x) ∧
    BV cantorPath 0 1 ∧ variation cantorPath 0 1 = 1 ∧ ¬ AC cantorPath 0 1 ∧
    (let H := compactNormalization cantorPath 0 1
     ∃ μ : Measure ℝ, ∃ _hp : IsProbabilityMeasure μ,
       μ ≠ 0 ∧ NullSingletonClass μ ∧ volume cantorSet = 0 ∧ μ cantorSetᶜ = 0 ∧
       (∀ x : ℝ, μ (Iic x) = ENNReal.ofReal (H x)) ∧
       (∀ a b : ℝ, μ (Ioc a b) = ENNReal.ofReal (H b - H a)) ∧
       μ.toSignedMeasure = dF cantorPath 0 1 ∧
       μ (Icc 0 1) = 1 ∧ μ.restrict (Icc 0 1) = μ) := by
  obtain ⟨hc, hm, hr, h0, h1⟩ := cantorPath_properties
  refine ⟨hc, hm, hr, h0, h1, cantorPath_derivative_zero, Gamma_bv, variation_one,
    not_absolutely_continuous, ?_⟩
  obtain ⟨μ, hp, hn, ha, hoff, hnull, _, hi, hcumul⟩ := stieltjes_probability
  have hres : μ.restrict (Icc 0 1) = μ :=
    Measure.restrict_eq_self_of_ae_mem (show μ (Icc 0 1)ᶜ = 0 from
      measure_mono_null (compl_subset_compl.mpr cantorSet_subset_unitInterval) hoff)
  refine ⟨μ, hp, hn, ha, hnull, hoff, hcumul, hi, ?_, ?_, hres⟩
  · apply vectorMeasure_ext_of_Iic
    intro x
    have hx : 0 ≤ extension x := by
      rw [extension_eq_Gamma]
      exact (D11.Ch03.CantorFunction.Gamma_bounds x).1
    rw [Measure.toSignedMeasure_apply_measurable measurableSet_Iic, measureReal_def,
      hcumul, ENNReal.toReal_ofReal hx]
    exact (congrFun (cumulative_measure extension extension_nbv_continuous.1) x).symm
  · simpa using congrArg (fun ν : Measure ℝ => ν univ) hres

end FourVolumes.AN01
