import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments

open MeasureTheory
open scoped ComplexConjugate

namespace ShiftLimits

noncomputable section

abbrev circleMonomial := @MomentsSpec.circleMonomial
abbrev fourierMoment := MomentsSpec.fourierMoment
abbrev processMoment := MomentsSpec.processMoment

theorem fourierMoment_neg (ν : ProbabilityMeasure Circle) (a : ℤ) :
    fourierMoment ν (-a) = conj (fourierMoment ν a) := by
  unfold fourierMoment MomentsSpec.fourierMoment
  rw [← integral_conj]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => by
    change (z : ℂ) ^ (-a) = conj ((z : ℂ) ^ a)
    calc
      (z : ℂ) ^ (-a) = (↑(z ^ (-a)) : ℂ) := (Circle.coe_zpow z (-a)).symm
      _ = conj ((z : ℂ) ^ a) := by
        rw [zpow_neg, Circle.coe_inv_eq_conj, Circle.coe_zpow]

@[simp]
theorem fourierMoment_zero (ν : ProbabilityMeasure Circle) :
    fourierMoment ν 0 = 1 := by
  simp [fourierMoment, MomentsSpec.fourierMoment]

@[simp]
theorem processMoment_empty (μ : ProcessLaw Circle) (a : ℤ → ℤ) :
    processMoment μ ∅ a = 1 := by
  simp [processMoment, MomentsSpec.processMoment, MomentsSpec.circleMonomial]

end

end ShiftLimits
