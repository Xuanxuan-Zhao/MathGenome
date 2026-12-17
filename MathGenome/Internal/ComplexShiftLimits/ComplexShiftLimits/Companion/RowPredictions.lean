import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RowPredictions
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Individual
import Batteries.Tactic.OpenPrivate

namespace ComplexShiftLimits.Companion.RowPredictions

open MeasureTheory OrdinaryV89
open RowPredictionsSpec

open private third_properties from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingThird

universe u

theorem thirdCoupling : thirdCouplingStatement.{u} :=
  ShiftLimits.Coding.Individual.thirdCoupling

theorem thirdPairLaws : thirdPairLawsStatement.{u} := by
  intro Ω mΩ P κ hκ N O a T v ν ξ hξ
  let _ : IsProbabilityMeasure (CodingPropagationSpec.longMeasure (P := P) a T) :=
    P.probability _
  obtain ⟨h₁₂, h₃₂, _, _, _⟩ := third_properties hξ
  exact ⟨h₁₂, h₃₂⟩

theorem thirdSharesRow : thirdSharesRowStatement.{u} :=
  ShiftLimits.Coding.Individual.thirdSharesRow

theorem firstSecond : firstSecondStatement.{u} :=
  ShiftLimits.Coding.Individual.firstSecond

theorem firstThird : firstThirdStatement.{u} :=
  ShiftLimits.Coding.Individual.firstThird

theorem individual : individualStatement.{u} :=
  ShiftLimits.Coding.Individual.individual

theorem selected : selectedStatement.{u} :=
  ShiftLimits.Coding.Individual.selected

theorem common : commonStatement.{u} :=
  ShiftLimits.Coding.Individual.common

end ComplexShiftLimits.Companion.RowPredictions
