import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.LevelPropagation
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Propagation
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.Companion.LevelPropagation

open OrdinaryV89
open ShiftLimits.Coding
open private last_levelGap from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation

noncomputable section

universe u

abbrev delta : LevelPropagationSpec.deltaType := @CodingPropagationSpec.delta

abbrev rowGap : LevelPropagationSpec.rowGapType := @CodingPropagationSpec.rowGap

abbrev levelGap : LevelPropagationSpec.levelGapType := @CodingPropagationSpec.levelGap

theorem coupling : LevelPropagationSpec.couplingStatement.{u} :=
  Propagation.coupling

theorem sharing : LevelPropagationSpec.sharingStatement.{u} :=
  Propagation.sharing

theorem levelPhases : LevelPropagationSpec.levelPhasesStatement.{u} :=
  Propagation.levelPhases

theorem first : LevelPropagationSpec.firstStatement.{u} :=
  Propagation.first

theorem intersection : LevelPropagationSpec.intersectionStatement.{u} :=
  Propagation.intersection

theorem consecutive : LevelPropagationSpec.consecutiveStatement.{u} :=
  Propagation.consecutive

theorem final : LevelPropagationSpec.finalStatement.{u} := by
  intro κ hκ hκ' B hB E hE Ω _ P length O L hCode ν hν
  -- At the last level there are no later prime choices.
  simpa only [last_levelGap] using Propagation.final κ hκ hκ' B hB E hE O L hCode ν hν

theorem weightedFinal : LevelPropagationSpec.weightedFinalStatement.{u} :=
  Propagation.weightedFinal

end

end ComplexShiftLimits.Companion.LevelPropagation
