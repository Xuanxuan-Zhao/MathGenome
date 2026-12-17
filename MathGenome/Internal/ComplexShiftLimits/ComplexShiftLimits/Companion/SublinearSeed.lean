import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.SublinearSeed
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Weights

namespace ComplexShiftLimits.Companion.SublinearSeed

universe u

theorem fullWordSeeds : SublinearSeedSpec.fullWordSeeds.{u} :=
  ShiftLimits.Coding.Weights.full_word_seeds

theorem hasSeeds_of_sublinearEntropy : SublinearSeedSpec.hasSeedsOfSublinearEntropy.{u} :=
  ShiftLimits.Coding.Weights.has_seeds_of_sublinear_entropy

end ComplexShiftLimits.Companion.SublinearSeed
