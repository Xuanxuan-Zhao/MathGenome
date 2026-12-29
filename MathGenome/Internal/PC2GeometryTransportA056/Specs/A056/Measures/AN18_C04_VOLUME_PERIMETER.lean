import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PerimeterData
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Basic.Real.ConjExponents

open MeasureTheory
open scoped ContDiff ENNReal NNReal
namespace A056

def volumePerimeterSpec : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ C : ℝ≥0,
    (∀ f : E n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      eLpNorm f (NNReal.conjExponent n) (euclideanVolume n) ≤
        C * ∫⁻ x, ‖gradient f x‖ₑ ∂euclideanVolume n) ∧
    ∀ s : Set (E n), Bornology.IsBounded s → NullMeasurableSet s (euclideanVolume n) →
      perimeter s Set.univ < ⊤ →
      euclideanVolume n s ^ (((n : ℝ) - 1) / n) ≤ C * perimeter s Set.univ

end A056
