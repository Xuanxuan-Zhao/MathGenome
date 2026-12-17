import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BitData

open Filter
open scoped Topology

namespace ArithmeticShiftLaws.BitRangesSpec

/-- The probability of any prescribed pattern on finitely many distinct band/shift
pairs tends to the mass of that pattern under independent fair bits. The prefix
average uses the same centre for every pair. -/
def fairBitPatternsStatement : Prop := by
  classical
  exact ∀ (default : ℕ+ → ℝ) (S : Finset (ℕ+ × ℤ)) (pattern : ℕ+ × ℤ → Bool),
    Tendsto (fun N : ℕ => CoreSpec.prefixAverage N (fun n =>
      if ∀ a ∈ S, CoreSpec.signedExtension (default a.1)
          (BitDataSpec.divisibilityBit N a.1) ((n : ℤ) + a.2) =
          (if pattern a then (1 : ℝ) else 0)
      then (1 : ℝ) else 0))
      atTop (𝓝 ((1 / 2 : ℝ) ^ S.card))

end ArithmeticShiftLaws.BitRangesSpec
