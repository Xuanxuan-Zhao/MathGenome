import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.B6Exchange
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PairExchange

namespace ArithmeticShiftLaws.B6Exchange

open OrdinaryV89 B6ExchangeSpecs

universe u

noncomputable abbrev meanIntegratedRisk : meanIntegratedRiskType.{u} :=
  @CodingPairDataSpec.meanDilatedRisk

noncomputable abbrev meanPointRisk : meanPointRiskType.{u} :=
  @CodingIterateSpec.meanPointRisk

theorem pairExchange : pairExchangeStatement.{u} :=
  ComplexShiftLimits.Companion.PairExchange.pairExchange.{u}

end ArithmeticShiftLaws.B6Exchange
