import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U967.Projection
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! R057-D16-967. Unordered diagonal sum for arbitrary real Hilbert bases. -/
open ExpandedFA.IntegralOperators.VolterraTraceCounterexample.Spec

namespace NotesR057.D16.U967.Spec

def DiagonalNonneg : Prop := ∀ f : Space ℝ, 0 ≤ inner ℝ f (VolterraValue ℝ f)

def RealDiagonalSum : Prop := ∀ (ι : Type*) (b : HilbertBasis ι ℝ (Space ℝ)),
  HasSum (fun i => inner ℝ (b i) (VolterraValue ℝ (b i))) (1 / 2)

end NotesR057.D16.U967.Spec
