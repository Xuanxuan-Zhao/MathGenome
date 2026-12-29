import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.IntegralOperators.VolterraTraceCounterexample

open MeasureTheory
open ExpandedFA.IntegralOperators.VolterraTraceCounterexample
open ExpandedFA.IntegralOperators.VolterraTraceCounterexample.Spec

namespace NotesR057.D16.U967

/-- R057-D16-967, complex exponential basis on the open unit interval. -/
def ComplexExponentialDiagonal : Prop :=
  let V := VolterraValue ℂ
  let b : HilbertBasis ℤ ℂ (Space ℂ) := exponentialBasis
  (∀ f : Space ℂ, (V f : ℝ → ℂ) =ᵐ[intervalMeasure]
    fun x => ∫ t in Set.Ioo 0 x, f t) ∧
  (∀ n : ℤ, (b n : ℝ → ℂ) =ᵐ[intervalMeasure]
    fun x => Complex.exp (2 * Real.pi * Complex.I * n * x)) ∧
  (∀ n : ℤ, n ≠ 0 →
    V (b n) = (2 * Real.pi * Complex.I * n)⁻¹ • (b n - b 0) ∧
    inner ℂ (b n) (V (b n)) = (2 * Real.pi * Complex.I * n)⁻¹) ∧
  (¬ Summable fun n : ℤ => inner ℂ (b n) (V (b n))) ∧
  (∀ e : ℕ ≃ ℤ, ¬ Summable fun k => inner ℂ (b (e k)) (V (b (e k))))

end NotesR057.D16.U967
