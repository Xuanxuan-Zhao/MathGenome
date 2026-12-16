import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Propagation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingLastWeight

namespace ShiftLimits.Coding.Propagation

universe u

theorem coupling : PropagationSpec.couplingStatement.{u} :=
  OrdinaryV89.CodingPropagation.coupling

theorem sharing : PropagationSpec.sharingStatement.{u} :=
  OrdinaryV89.CodingPropagation.sharing

theorem levelPhases : PropagationSpec.levelPhasesStatement.{u} :=
  OrdinaryV89.CodingPropagation.levelPhases

theorem first : PropagationSpec.firstStatement.{u} :=
  OrdinaryV89.CodingPropagation.first

theorem intersection : PropagationSpec.intersectionStatement.{u} :=
  OrdinaryV89.CodingPropagation.intersection

theorem consecutive : PropagationSpec.consecutiveStatement.{u} :=
  OrdinaryV89.CodingPropagation.consecutive

theorem final : PropagationSpec.finalStatement.{u} :=
  OrdinaryV89.CodingPropagation.final

theorem weightedFinal : PropagationSpec.weightedFinalStatement.{u} :=
  OrdinaryV89.CodingLastWeight.weightedFinal

end ShiftLimits.Coding.Propagation
