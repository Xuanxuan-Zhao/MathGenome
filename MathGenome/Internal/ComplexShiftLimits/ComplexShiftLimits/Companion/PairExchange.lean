import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PairExchange
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Exchange

namespace ComplexShiftLimits.Companion.PairExchange

open OrdinaryV89 CodingPairDataSpec CodingScaleSpec

universe u

theorem pairExchange : PairExchangeSpec.pairExchange.{u} := by
  obtain ⟨c, K, K', hc, hc₁, hK, hK', hexchange⟩ :=
    ShiftLimits.Coding.Exchange.pairExchange.{u}
  refine ⟨c, K, K', hc, hc₁, hK, hK', ?_⟩
  intro Ω mΩ P O η s
  obtain ⟨Q, hQ, hrisks⟩ := hexchange O s
  refine ⟨Q, hQ, ?_, hrisks⟩
  rw [hQ.prefix_law]
  congr 1
  apply Subtype.ext
  exact mul_one _

end ComplexShiftLimits.Companion.PairExchange
