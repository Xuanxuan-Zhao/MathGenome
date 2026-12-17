import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.B4Energy
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.MarkEnergy

namespace ArithmeticShiftLaws.B4Energy

open ComplexShiftLimits.Companion B4EnergySpecs

noncomputable section

universe u

abbrev meanMarkCost : meanMarkCostType.{u} := @MarkEnergySpec.meanMarkCost

/-- Mean cost of changing a prime mark at the origin, uniformly in the fixed
admissible multiplier at each sufficiently large height. -/
theorem markEnergy : markEnergyStatement.{u} :=
  MarkEnergy.markEnergy

end

end ArithmeticShiftLaws.B4Energy
