import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.Process

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev Positive := ShiftSpec.Positive
abbrev Phase := ShiftSpec.Phase
abbrev ofPrimeValues := ShiftSpec.ofPrimeValues
abbrev twist := ShiftSpec.twist
abbrev delta := ShiftSpec.delta
abbrev IsMultiplicative := @ShiftSpec.IsMultiplicative
abbrev IsCompletelyMultiplicative := @ShiftSpec.IsCompletelyMultiplicative

abbrev Path := ShiftSpec.Path
abbrev ProcessLaw := @ShiftSpec.ProcessLaw
abbrev shift := @ShiftSpec.shift
abbrev uniformPrefix := ShiftSpec.uniformPrefix
abbrev empiricalLaw := @ShiftSpec.empiricalLaw
abbrev JointPath := @ShiftSpec.JointPath
abbrev JointLaw := @ShiftSpec.JointLaw
abbrev componentPath := @ShiftSpec.componentPath
abbrev processMarginal := @ShiftSpec.processMarginal

abbrev extend := @ShiftSpec.extend
abbrev jointRow := @ShiftSpec.jointRow
abbrev IsShiftLimitAlong := @ShiftSpec.IsShiftLimitAlong
abbrev IsOrdinaryShiftLimitAlong := @ShiftSpec.IsOrdinaryShiftLimitAlong
abbrev IsFullShiftLimit := @ShiftSpec.IsFullShiftLimit
abbrev cutoffClusterSet := @ShiftSpec.cutoffClusterSet
abbrev shiftLimitSet := @ShiftSpec.shiftLimitSet
abbrev MarkedLaw := ShiftSpec.MarkedLaw
abbrev markedEmpiricalLaw := @ShiftSpec.markedEmpiricalLaw
abbrev IsMarkedShiftLimitAlong := @ShiftSpec.IsMarkedShiftLimitAlong

theorem phaseExtension : ShiftSpec.phaseExtensionStatement := by
  intro v
  funext h
  by_cases hp : 0 < h
  · simp [ShiftSpec.extend, hp, ShiftLimits.Phase.circleExtend]
  · have hz : h.toNat = 0 := by omega
    simp [ShiftSpec.extend, hp, ShiftLimits.Phase.circleExtend, hz]

theorem jointExtension : ShiftSpec.jointExtensionStatement := by
  intro ι E _ f
  funext h a
  by_cases hp : 0 < h <;>
    simp [ShiftSpec.jointRow, ShiftSpec.extend, ShiftLimits.ProcessSpec.jointPath, hp]

theorem jointMarginal : ShiftSpec.jointMarginalStatement := by
  intro ι E _ _ f N a
  apply Subtype.ext
  exact Measure.map_map (ShiftLimits.measurable_componentPath a) (measurable_of_countable _)

theorem markedMarginal : ShiftSpec.markedMarginalStatement := by
  intro E _ a N
  apply Subtype.ext
  exact Measure.map_map (measurable_snd.comp measurable_snd) (measurable_of_countable _)

end
end ComplexShiftLimits
