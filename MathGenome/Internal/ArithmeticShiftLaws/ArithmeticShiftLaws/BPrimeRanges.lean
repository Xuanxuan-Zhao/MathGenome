import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrimeRanges
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates

open LocalUniformity (primesUpTo mem_primesUpTo)
open ArithmeticShiftLaws.BPrimeRangesSpec

namespace ArithmeticShiftLaws.BPrimeRanges

private theorem filter_primesUpTo_eq_sdiff (x y : ℝ) :
    (primesUpTo y).filter (fun p : ℕ => x < (p : ℝ)) = primesUpTo y \ primesUpTo x := by
  ext p
  rw [Finset.mem_filter, mem_primesUpTo, ComplexShiftLimits.Companion.PrimeRanges.mem_primeInterval]
  exact ⟨fun ⟨⟨hp, hy⟩, hx⟩ => ⟨hp, hx, hy⟩, fun ⟨hp, hx, hy⟩ => ⟨⟨hp, hy⟩, hx⟩⟩

theorem dyadicPrimeCount : dyadicPrimeCountStatement := by
  simpa only [dyadicPrimeCountStatement, filter_primesUpTo_eq_sdiff,
    ComplexShiftLimits.Companion.PrimeRangesSpec.dyadicPrimeCountStatement] using
    ComplexShiftLimits.Companion.PrimeRanges.dyadicPrimeCount

theorem reciprocalPrimeInterval : reciprocalPrimeIntervalStatement := by
  simpa only [reciprocalPrimeIntervalStatement, filter_primesUpTo_eq_sdiff,
    PrimeEstimatesSpec.reciprocalIntervalStatement] using PrimeEstimates.reciprocalInterval

end ArithmeticShiftLaws.BPrimeRanges
