import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.IntegralOperators.MercerExpansion

open MeasureTheory
open ExpandedFA.IntegralOperators.MercerExpansion.Spec
open ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec
universe u

namespace NotesR057.D16.U1007.Spec

/-- R057-D16-1007. Diagonal trace for a real kernel with arbitrary measure support. -/
def RealDiagonalTrace : Prop :=
  ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ] (k : C(Q × Q, ℝ)),
    IsTraceClassValue (operator μ k) →
      TraceValue (operator μ k) = ∫ x, k (x,x) ∂μ

/-- R057-D16-1007. The same identity for complex kernels, as in unit 1005. -/
def ComplexDiagonalTrace : Prop :=
  ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ] (k : C(Q × Q, ℂ)),
    IsTraceClassValue (operator μ k) →
      TraceValue (operator μ k) = ∫ x, k (x,x) ∂μ

end NotesR057.D16.U1007.Spec
