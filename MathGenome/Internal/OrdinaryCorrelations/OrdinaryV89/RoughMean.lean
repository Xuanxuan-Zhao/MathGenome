import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RoughMean
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongMean
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough
import Batteries.Tactic.OpenPrivate

namespace OrdinaryV89.RoughMean

open private minimum_attained from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough

theorem minimumDistanceAttained : RoughMeanSpec.minimumDistanceAttainedStatement := by
  intro X R b q _ ψ v T hT
  exact minimum_attained X R b ψ v T hT

theorem roughHalasz : RoughMeanSpec.roughHalaszStatement :=
  LocalUniformity.Rough.rough_halasz_conditional OrdinaryV89.LongMean.halaszBound

theorem roughLog : RoughMeanSpec.roughLogStatement :=
  LocalUniformity.Rough.rough_log

end OrdinaryV89.RoughMean
