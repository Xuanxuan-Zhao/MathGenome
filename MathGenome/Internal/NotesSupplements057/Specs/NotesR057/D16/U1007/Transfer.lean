import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.IntegralOperators.MercerExpansion
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory
open ExpandedFA.IntegralOperators.MercerExpansion.Spec
open ExpandedFA.TraceIdeals.TraceClassDefinitions.Spec
universe u

namespace NotesR057.D16.U1007.Spec

/-- R057-D16-1007. One real restriction isometry transfers every continuous kernel
to the support. Only the trace conclusion requires trace class. -/
def RealSupportTransfer : Prop :=
  ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ],
    let S := μ.support
    let ν : Measure S := μ.comap Subtype.val
    letI : CompactSpace S := isCompact_iff_compactSpace.mp μ.isClosed_support.isCompact
    ν.IsOpenPosMeasure ∧
    ∃ U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν,
      (∀ f, (U f : S → ℝ) =ᵐ[ν] fun s => f s.val) ∧
      ∀ k : C(Q × Q, ℝ),
        let kS : C(S × S, ℝ) :=
          k.comp ⟨fun p => (p.1.val, p.2.val),
            continuous_subtype_val.prodMap continuous_subtype_val⟩
        let A := U.toContinuousLinearEquiv.toContinuousLinearMap
        A.comp (operator μ k) = (operator ν kS).comp A ∧
        (∫ x, k (x,x) ∂μ) = (∫ s, kS (s,s) ∂ν) ∧
        (IsTraceClassValue (operator μ k) →
          IsTraceClassValue (operator ν kS) ∧
            TraceValue (operator μ k) = TraceValue (operator ν kS))

end NotesR057.D16.U1007.Spec
