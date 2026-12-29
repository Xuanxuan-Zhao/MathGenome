import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.IntegralOperators.VolterraTraceCounterexample

/-! R057-D16-967. The real Volterra projection and its quadratic form. -/
open MeasureTheory ExpandedFA.IntegralOperators.VolterraTraceCounterexample.Spec

namespace NotesR057.D16.U967.Spec

local notation "e₁" => Lp.const 2 intervalMeasure (1 : ℝ)

def UnitConstant : Prop := ‖e₁‖ = 1

def Projection : Prop := ∀ f : Space ℝ,
  (VolterraValue ℝ + ContinuousLinearMap.adjoint (VolterraValue ℝ)) f =
    inner ℝ e₁ f • e₁

def Diagonal : Prop := ∀ f : Space ℝ,
  2 * inner ℝ f (VolterraValue ℝ f) = |inner ℝ e₁ f| ^ 2

end NotesR057.D16.U967.Spec
