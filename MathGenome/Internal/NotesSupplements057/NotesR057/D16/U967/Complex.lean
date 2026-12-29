import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U967.Complex

open ExpandedFA.IntegralOperators.VolterraTraceCounterexample
open ExpandedFA.IntegralOperators.VolterraTraceCounterexample.Spec

namespace NotesR057.D16.U967

/-- R057-D16-967. No enumeration of the exponential basis gives an unordered sum. -/
theorem complex_exponential_diagonal : ComplexExponentialDiagonal := by
  have h := diagonal_exponential_not_summable integral_formula exponentialBasis exponentialBasis_ae
  refine ⟨integral_formula ℂ, ?_, ?_, h, ?_⟩
  · intro n
    exact (exponentialBasis_ae n).trans
      (Filter.Eventually.of_forall (exponentialFunction_formula n))
  · intro n hn
    exact ⟨volterra_exponential integral_formula exponentialBasis exponentialBasis_ae hn,
      diagonal_exponential integral_formula exponentialBasis exponentialBasis_ae hn⟩
  · intro e hs
    exact h (e.summable_iff.mp hs)

end NotesR057.D16.U967
