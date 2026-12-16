import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.ClTwistedBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OddEuler
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CompleteTwists

namespace ShiftLimits.Classical.ClTwistedBounds

theorem oddSummandInduced : ClTwistedBoundsSpec.oddSummandInduced := by
  intro q hq b χ v X n
  let : NeZero (q.lcm 2) := ⟨Nat.lcm_ne_zero (NeZero.ne q) (by decide)⟩
  exact OrdinaryV89.OddEuler.summand_eq_induced b χ v X n

theorem logarithmEstimate : ClTwistedBoundsSpec.logarithmEstimate :=
  OrdinaryV89.OddEuler.logarithmEstimate

theorem lowerBound : ClTwistedBoundsSpec.lowerBound :=
  OrdinaryV89.OddEuler.lowerBound

theorem meanBound : ClTwistedBoundsSpec.meanBound :=
  OrdinaryV89.CompleteTwists.meanBound

end ShiftLimits.Classical.ClTwistedBounds
