import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DSmallRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TransferBand
import Batteries.Tactic.OpenPrivate

namespace ArithmeticShiftLaws.DSmallRows

open ComplexShiftLimits.Companion
open DSmallRowsSpec

open private row_eq_blockMean markedBlock
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TransferBand

theorem smallPrimeRows : smallPrimeRowsStatement := by
  intro k v A d₀ B hk e Aux _ P J ν D M hsuccess
  have h := SmallPrimeRows.smallPrimeRows hk e D M hsuccess
  simp_rw [row_eq_blockMean _ _ _ _ _, markedBlock] at h
  exact h

theorem expectedMarkedBound : expectedMarkedBoundStatement :=
  MarkedRowDescent.expectedMarkedBound

theorem transferBand : transferBandStatement :=
  TransferBand.transferBand

end ArithmeticShiftLaws.DSmallRows
