import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntries
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzleDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDiffDef

noncomputable section

namespace YeChenExp

/-- The positive logarithmic gap from the minimum at earlier times. -/
abbrev entryRecordGap := Specs.YeChenExp.LEntries.entryRecordGap

/-- The source set hypotheses for the distribution of first entries. -/
abbrev FirstEntrySource := Specs.YeChenExp.LEntries.FirstEntrySource

/-- Fixed points of univalent limits of rescaled iterates at positive effective times. -/
abbrev entryFixedPoints := Specs.YeChenExp.LEntries.entryFixedPoints

/-- A radius in `(1, 2)` avoiding the moduli of fixed points and singular candidates. -/
abbrev IsEntryRadius := Specs.YeChenExp.LEntries.IsEntryRadius

/-- The least positive time at which the orbit enters the closed threshold disk. -/
abbrev orbitFirstEntryTime := Specs.YeChenExp.LEntries.orbitFirstEntryTime

/-- The point of first entry, divided by the scale at this index. -/
abbrev rescaledFirstEntry := Specs.YeChenExp.LEntries.rescaledFirstEntry

/-- The law of the rescaled entry point under normalized area on the source set. -/
abbrev entryDistribution := Specs.YeChenExp.LEntries.entryDistribution

/-- The weak limit relation for the entry laws along the inner ultrafilter. -/
abbrev IsEntryDistributionLimit := Specs.YeChenExp.LEntries.IsEntryDistributionLimit

/-- The topological support of the limiting distribution. -/
abbrev entrySupport := Specs.YeChenExp.LEntries.entrySupport

end YeChenExp
