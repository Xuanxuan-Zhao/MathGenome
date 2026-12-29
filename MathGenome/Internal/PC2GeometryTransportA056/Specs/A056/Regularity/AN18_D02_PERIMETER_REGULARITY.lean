import Mathlib.Analysis.Calculus.Gradient.Basic
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.FirstVariationData

open MeasureTheory Set
open scoped ContDiff
namespace A056

/-- Minimality is expressed by vanishing first variation of the unit
surface measure with its chart tangents on the smooth patch. -/
def perimeterRegularitySpec : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ {U s : Set (E (m+1))}, MinimizesPerimeter U s →
    ∀ {μ : Measure U} {ν : U → E (m+1)}, IsOutwardPolar s μ ν →
    ∀ x : U, x.val ∈ reducedBoundary μ ν →
    IsSmoothSupportPoint m μ x ∧
    ∃ (W : Set (E (m+1))) (g : E (m+1) → ℝ),
      IsOpen W ∧ x.val ∈ W ∧ W ⊆ U ∧ ContDiffOn ℝ ∞ g W ∧
      IsConnected {y ∈ W | g y < 0} ∧ IsConnected {y ∈ W | 0 < g y} ∧
      (∀ᵐ y ∂volume.restrict W, (y ∈ s ↔ g y < 0) ∧ (y ∉ s ↔ 0 < g y)) ∧
      (∀ y ∈ W, gradient g y ≠ 0 ∧ (y ∈ Subtype.val '' μ.support ↔ g y = 0) ∧
        (g y = 0 → y ∈ reducedBoundary μ ν)) ∧
      ∃ (V : Varifold W m) (T : E (m+1) → G (m+1) m),
        V.Represents {y ∈ W | g y = 0} (fun _ => 1) T ∧ V.Stationary

end A056
