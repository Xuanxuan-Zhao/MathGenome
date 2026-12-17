import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitCocycle
import Mathlib.Algebra.Algebra.Tower

open MeasureTheory

namespace ArithmeticShiftLaws.UnitCocycle

noncomputable section

abbrev PrimePowerLabels := UnitCocycleSpec.PrimePowerLabels
abbrev rescalingMultiplier := @UnitCocycleSpec.rescalingMultiplier
abbrev pushLaw := @UnitCocycleSpec.pushLaw
abbrev SatisfiesRescaling := @UnitCocycleSpec.SatisfiesRescaling

theorem measurableAction : UnitCocycleSpec.measurableActionStatement := by
  intro B E _ _ _ _ _ _ _ _ _ a
  exact (Algebra.lsmul ℂ ℂ E (a : B)).continuous_of_finiteDimensional.measurable

theorem pushLawProbability : UnitCocycleSpec.pushLawProbabilityStatement := by
  intro B E _ _ _ _ _ _ _ _ _ ρ _ a
  exact (Measure.isProbabilityMeasure_map_iff (measurableAction a).aemeasurable).2 inferInstance

end

end ArithmeticShiftLaws.UnitCocycle
