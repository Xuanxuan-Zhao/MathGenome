import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.C06_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.FixedRank
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch17.FiniteOrderDivisorGrowth

open D12Complex.OrderDivisorDefinitions D12Complex.ExponentCountingRank
open D12Complex.FiniteOrderDivisorGrowth

namespace FourVolumeAnalysis.AN04

/-- Exponent of convergence and canonical products, including finite-order zero divisors. -/
theorem exponentAndCanonicalProducts :
    Specs.FourVolumeAnalysis.AN04.exponentAndCanonicalProductsType := by
  refine ⟨?_, finite_divisor_bounds, @fixedRankProduct, ?_⟩
  · intro ι a hloc hne
    exact ⟨divisorExponent_eq_countingExponent a hloc hne,
      divisorExponent_eq_top_of_no_exponent a, canonicalRank_eq_top_iff a,
      canonicalRank_eq_nat_iff a, canonicalRank_bounds a hloc⟩
  · intro f hfin
    exact ⟨divisorExponent_le_order f hfin, canonicalRank_le_floor f hfin⟩

end FourVolumeAnalysis.AN04
