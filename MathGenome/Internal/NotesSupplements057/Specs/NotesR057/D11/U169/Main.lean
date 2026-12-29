import MathGenome.Internal.RealAnalysis.Specs.D11.Ch15.RNPositiveSigmaFinite
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ENNReal

namespace Specs.NotesR057.D11.U169

/-- R057-D11-169. Both measures are real length. The density is finite
everywhere even though its nonnegative integral on the line is infinite. -/
def unitDensityInfiniteIntegral : Prop :=
  let μ : Measure ℝ := volume
  let h : ℝ → ℝ≥0∞ := fun _ => 1
  SigmaFinite μ ∧ μ ≪ μ ∧ Measurable h ∧ (∀ x, h x < ∞) ∧
    (∀ E, MeasurableSet E →
      μ E = Specs.D11.Ch05.NonnegativeIntegral.nonnegativeIntegral_value (μ.restrict E) h) ∧
    Specs.D11.Ch05.NonnegativeIntegral.nonnegativeIntegral_value μ h = ∞

end Specs.NotesR057.D11.U169
