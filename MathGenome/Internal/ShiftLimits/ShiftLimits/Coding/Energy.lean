import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Energy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingEnergy

namespace ShiftLimits.Coding

universe v

/-- The energy charged to an eligible prime at the origin in Theorem 14.1. -/
theorem energy : EnergySpec.energyStatement.{v} :=
  OrdinaryV89.CodingEnergy.energy

end ShiftLimits.Coding
