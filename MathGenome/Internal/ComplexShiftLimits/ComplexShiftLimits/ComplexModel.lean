import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel

open MeasureTheory
open scoped Topology

namespace ComplexShiftLimits

noncomputable section

abbrev ComplexModelData := ComplexModelSpec.ComplexModelData
namespace ComplexModelData
export ComplexModelSpec.ComplexModelData (zero nonzero)
end ComplexModelData

abbrev complexCentrePair := ComplexModelSpec.complexCentrePair
abbrev complexPhaseParameters := ComplexModelSpec.complexPhaseParameters
abbrev IsAdmissibleComplexModel := ComplexModelSpec.IsAdmissibleComplexModel
abbrev complexWord := ComplexModelSpec.complexWord
abbrev complexMarkedWord := ComplexModelSpec.complexMarkedWord
abbrev radialPhaseMarkedLaw := ComplexModelSpec.radialPhaseMarkedLaw
abbrev zeroComplexLaw := ComplexModelSpec.zeroComplexLaw
abbrev complexModelLaw := ComplexModelSpec.complexModelLaw

theorem measurableComplexMarkedWord : ComplexModelSpec.measurableComplexMarkedWordStatement := by
  intro B a ℓ
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_)
  apply Measurable.of_eval
  intro h
  have hr : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample =>
      RadialSpec.radialRadiusPath B a x.1 h) :=
    (measurable_pi_apply h).comp ((measurableRadialRadiusPath B a).comp measurable_fst)
  have hy : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => (x.2.2 h : ℂ)) :=
    measurable_subtype_coe.comp ((measurable_pi_apply h).comp
      (measurable_snd.comp measurable_snd))
  exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul hr)).mul hy

theorem radialPhaseMarkedLawMarks : ComplexModelSpec.radialPhaseMarkedLawMarksStatement := by
  intro B a ℓ μ
  apply Subtype.ext
  change ((μ : Measure PhaseModelSpec.MarkedPhaseSample).map
    (complexMarkedWord B a ℓ)).map
      (fun x : ProfiniteInt × ℝ × ShiftSpec.Path ℂ => (x.1, x.2.1)) =
    (μ : Measure PhaseModelSpec.MarkedPhaseSample).map (fun x => (x.1, x.2.1))
  have hmarks : Measurable
      (fun x : ProfiniteInt × ℝ × ShiftSpec.Path ℂ => (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact (Measure.map_map hmarks (measurableComplexMarkedWord B a ℓ)).trans rfl

theorem complexPhaseParametersAdmissible :
    ComplexModelSpec.complexPhaseParametersAdmissibleStatement := by
  intro B a ℓ phase
  cases phase with
  | haar => exact fun _ => trivial
  | fixed r χ w t η =>
      rintro ⟨hw, ⟨N, hN, hpair⟩, _⟩
      exact ⟨hw, N, hN, ((Prod.tendsto_iff _ (ℓ, η)).mp hpair).2⟩
  | moving r χ w d β ρ => exact And.left

theorem complexWordNorm : ComplexModelSpec.complexWordNormStatement := by
  intro B a ℓ z y h
  have hmask : 0 ≤ RadialSpec.radialMask B (ResidueSpec.translate h z) :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hr : 0 ≤ RadialSpec.radialRadiusPath B a z h :=
    mul_nonneg hmask (unmaskedRadiusPos B a (ResidueSpec.translate h z)).le
  rw [ComplexModelSpec.complexWord, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos ℓ).le hr)]

theorem complexWordNeZeroIff : ComplexModelSpec.complexWordNeZeroIffStatement := by
  intro B a ℓ z y h
  rw [← norm_pos_iff, complexWordNorm, mul_pos_iff_of_pos_left (Real.exp_pos ℓ)]
  exact radialRadiusPosIff B a (ResidueSpec.translate h z)

end
end ComplexShiftLimits
