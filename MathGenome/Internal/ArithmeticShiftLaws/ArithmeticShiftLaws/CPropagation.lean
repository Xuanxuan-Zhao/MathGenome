import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CPropagation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CTables
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LevelPropagation

open Filter MeasureTheory OrdinaryV89
open ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.CPropagation

open CPropagationSpecs

noncomputable section

universe u

abbrev delta : deltaType := @LevelPropagation.delta
abbrev rowGap : rowGapType := @LevelPropagation.rowGap
abbrev levelGap : levelGapType := @LevelPropagation.levelGap

theorem coupling : couplingStatement.{u} := LevelPropagation.coupling

theorem sharing : sharingStatement.{u} := LevelPropagation.sharing

theorem levelPhases : levelPhasesStatement.{u} := LevelPropagation.levelPhases

theorem first : firstStatement.{u} := LevelPropagation.first

theorem intersection : intersectionStatement.{u} := LevelPropagation.intersection

theorem consecutive : consecutiveStatement.{u} := LevelPropagation.consecutive

theorem final : finalStatement.{u} := LevelPropagation.final

theorem weightedFinal : weightedFinalStatement.{u} := LevelPropagation.weightedFinal

theorem paddedCouplingIff : paddedCouplingIffStatement.{u} := by
  intro κ hκ hκ₁ B hB
  filter_upwards [CTables.paddedInformationEq.{u} κ hκ hκ₁ B hB] with N heq
  intro Ω mΩ P O a T ν
  change CodingPropagationSpec.ConditionalPair (CodingPropagationSpec.longMeasure (P := P) a T)
      (CodingBackgroundSpec.information O a hκ) ν ↔
    CodingPropagationSpec.ConditionalPair (CodingPropagationSpec.longMeasure (P := P) a T)
      (CTablesSpecs.paddedInformationValue O a hκ) ν
  rw [heq a O]

theorem paddedMessageShared : paddedMessageSharedStatement.{u} := by
  intro κ hκ hκ₁ B hB
  filter_upwards [levelPhases.{u} κ hκ hκ₁ B hB] with N hphases
  intro Ω mΩ P N' hN' L O a ν hν
  filter_upwards [hphases N' hN' L O a ν hν, (sharing L O hκ a ν hν).2.2.2]
    with x hphase hshared
  funext s l
  obtain ⟨draw, _, hstep⟩ := Finset.mem_image.mp s.property
  have hphase' :
      CodingBackgroundSpec.samplePhase P.toPrefixData s.val x.1 =
        CodingBackgroundSpec.samplePhase P.toPrefixData s.val x.2 := by
    change CodingPropagationSpec.stepPNat draw = s.val at hstep
    rw [← hstep]
    exact hphase (CodingBackgroundSpec.firstLevel hκ) draw
  have hletter := congrFun (congrFun hshared.2.2 s) l
  unfold CTablesSpecs.paddedMessageValue
  rw [← hphase']
  unfold CodingBackgroundSpec.message at hletter
  rw [← hphase'] at hletter
  cases hslot : CodingBackgroundSpec.slotPosition a
      (CodingBackgroundSpec.samplePhase P.toPrefixData s.val x.1) l with
  | none => rfl
  | some i => exact congrArg Sum.inr (by simpa only [hslot] using hletter)

end

end ArithmeticShiftLaws.CPropagation
