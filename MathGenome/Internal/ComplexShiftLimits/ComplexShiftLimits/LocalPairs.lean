import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits

noncomputable section

open private conductorFactorsExist from MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LocalPairs

abbrev conductorPrimeCharacter := @LocalPairsSpec.conductorPrimeCharacter
abbrev localUnitCharacter := @LocalPairsSpec.localUnitCharacter
abbrev localPhaseMultiplier := @LocalPairsSpec.localPhaseMultiplier
abbrev localPhasePair := @LocalPairsSpec.localPhasePair
abbrev localPhasePiece := @LocalPairsSpec.localPhasePiece
abbrev PhaseActive := @LocalPairsSpec.PhaseActive

theorem conductorPrimeCharacterProduct : LocalPairsSpec.conductorPrimeCharacterProductStatement := by
  intro χ u
  exact (conductorFactorsExist χ).choose_spec u

end
end ComplexShiftLimits
