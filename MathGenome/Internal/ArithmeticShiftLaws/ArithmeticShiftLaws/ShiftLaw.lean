import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ShiftLaw

open MeasureTheory

namespace ArithmeticShiftLaws

noncomputable section

abbrev Path := @ShiftLawSpec.Path
abbrev ProcessLaw := @ShiftLawSpec.ProcessLaw
abbrev Stationary := @ShiftLawSpec.Stationary
abbrev MarkedLaw := @ShiftLawSpec.MarkedLaw
abbrev IsPrefixLimitAlong := @ShiftLawSpec.IsPrefixLimitAlong
abbrev IsPrefixLimit := @ShiftLawSpec.IsPrefixLimit
abbrev ordinaryEmpiricalLaw := @ShiftLawSpec.ordinaryEmpiricalLaw
abbrev IsOrdinaryShiftLimitAlong := @ShiftLawSpec.IsOrdinaryShiftLimitAlong
abbrev IsOrdinaryShiftLimit := @ShiftLawSpec.IsOrdinaryShiftLimit
abbrev jointEmpiricalLaw := @ShiftLawSpec.jointEmpiricalLaw
abbrev IsJointShiftLimit := @ShiftLawSpec.IsJointShiftLimit
abbrev markedEmpiricalLaw := @ShiftLawSpec.markedEmpiricalLaw
abbrev IsMarkedShiftLimit := @ShiftLawSpec.IsMarkedShiftLimit
abbrev expandedMarkedEmpiricalLaw := @ShiftLawSpec.expandedMarkedEmpiricalLaw
abbrev IsExpandedMarkedShiftLimit := @ShiftLawSpec.IsExpandedMarkedShiftLimit
abbrev divisibilityLift := @ShiftLawSpec.divisibilityLift
abbrev AffineForm := @ShiftLawSpec.AffineForm
abbrev affineArgument := @ShiftLawSpec.affineArgument
abbrev rationalPosition := @ShiftLawSpec.rationalPosition
abbrev AffineSite := @ShiftLawSpec.AffineSite
abbrev affineReading := @ShiftLawSpec.affineReading
abbrev affineEmpiricalLaw := @ShiftLawSpec.affineEmpiricalLaw
abbrev groupAffinePath := @ShiftLawSpec.groupAffinePath
abbrev groupedAffineEmpiricalLaw := @ShiftLawSpec.groupedAffineEmpiricalLaw
abbrev IsAffineShiftLimit := @ShiftLawSpec.IsAffineShiftLimit
abbrev IsGroupedAffineShiftLimit := @ShiftLawSpec.IsGroupedAffineShiftLimit

theorem measurableGroupAffinePath : ShiftLawSpec.measurableGroupAffinePathStatement := by
  intro E _
  refine Measurable.of_eval fun q => Measurable.of_eval fun s => Measurable.of_eval fun d => ?_
  exact (measurable_pi_apply d).comp
    ((measurable_pi_apply s.val.2).comp (measurable_pi_apply s.val.1))

theorem continuousGroupAffinePath : ShiftLawSpec.continuousGroupAffinePathStatement := by
  intro E _
  refine continuous_pi fun q => continuous_pi fun s => continuous_pi fun d => ?_
  exact (continuous_apply d).comp
    ((continuous_apply s.val.2).comp (continuous_apply s.val.1))

end

end ArithmeticShiftLaws
