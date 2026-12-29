import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory
universe u

namespace NotesR057.D16.U1007.Spec

/-- R057-D16-1007. Real L² restriction to the support, including zero measures. -/
def RealSupportRestriction : Prop :=
  ∀ (Q : Type u) [MetricSpace Q] [CompactSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    (μ : Measure Q) [IsFiniteMeasure μ],
    let ν := μ.comap (Subtype.val : μ.support → Q)
    ν.IsOpenPosMeasure ∧
      ∃ U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 ν, ∀ f : Lp ℝ 2 μ,
        (U f : μ.support → ℝ) =ᵐ[ν] fun x => f x.val

end NotesR057.D16.U1007.Spec
