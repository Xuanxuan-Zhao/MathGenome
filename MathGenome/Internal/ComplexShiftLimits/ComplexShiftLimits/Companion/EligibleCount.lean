import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.EligibleCount
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Counting

namespace ComplexShiftLimits.Companion.EligibleCount

open OrdinaryV89 AffineCentreSpec

theorem countMoments : EligibleCountSpec.countMoments :=
  AffineMass.countMoments

theorem intervalMass : EligibleCountSpec.intervalMass :=
  AffineMass.intervalMass

theorem centreData : EligibleCountSpec.centreData :=
  ShiftLimits.Coding.Counting.centreData

theorem tailBounds : EligibleCountSpec.tailBounds :=
  ShiftLimits.Coding.Counting.tailBounds

theorem centreCounting : EligibleCountSpec.centreCounting := by
  intro η hη hηsmall
  obtain ⟨L, hL, hcount⟩ := ShiftLimits.Coding.Counting.centreCounting η hη hηsmall
  refine ⟨L, hL, fun lam hlam => ?_⟩
  obtain ⟨hlimit, ⟨_, _, hcentre⟩, hestimates⟩ := hcount lam hlam
  refine ⟨hlimit, ?_, hestimates⟩
  filter_upwards [hcentre] with Y hY
  refine ⟨hY.1, hY.2.1, fun T₀ hm => ?_⟩
  obtain ⟨_, _, _, _, _, hintegral⟩ :=
    AffineMass.weightIntegral (primeWindow lam Y) (productLength Y) (cutoffCount lam) T₀ hm
  exact hintegral.symm ▸ hY.2.1

end ComplexShiftLimits.Companion.EligibleCount
