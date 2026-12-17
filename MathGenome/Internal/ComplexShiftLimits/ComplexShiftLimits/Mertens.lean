import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Mertens
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts

namespace ComplexShiftLimits

/-- The first estimate in the manuscript's reciprocal prime sums lemma. -/
theorem weightedMertens : MertensSpec.weightedMertensStatement := by
  obtain ⟨C, hC, h⟩ := OrdinaryV89.PrimeCounts.weightedMertens
  exact ⟨C, hC, fun x hx => h x (le_trans (by norm_num : (2 : ℝ) ≤ 3) hx)⟩

/-- The second estimate in the manuscript's reciprocal prime sums lemma. -/
theorem reciprocalMertens : MertensSpec.reciprocalMertensStatement := by
  obtain ⟨c₀, C, hC, h⟩ := OrdinaryV89.PrimeCounts.reciprocalMertens
  refine ⟨c₀, C, hC, fun x hx => ?_⟩
  have hx₂ : (2 : ℝ) ≤ x := le_trans (by norm_num : (2 : ℝ) ≤ 3) hx
  simpa only [one_div] using h x hx₂

end ComplexShiftLimits
