import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MinimizerData
import Mathlib.Analysis.Calculus.Gradient.Basic

open MeasureTheory Set
open scoped ContDiff
namespace A056

/-- The local defining function points outwards. Its unit gradient on the
surface is the intrinsic reduced normal, so these smooth fields agree on overlaps.
The two measure identities specify the oriented perimeter on the chart. -/
def smoothSupportSidesSpec : Prop :=
  ∀ {n m : ℕ} {Ω s : Set (E n)} {μ : Measure Ω} {ν : Ω → E n},
    IsOpen Ω → NullMeasurableSet s volume → IsOutwardPolar s μ ν →
    ∀ x : Ω, IsSmoothSupportPoint m μ x →
    ∃ (W : Set (E n)) (g : E n → ℝ) (N : E n → E n),
      IsOpen W ∧ x.val ∈ W ∧ W ⊆ Ω ∧ ContDiffOn ℝ ∞ g W ∧
      IsConnected {y ∈ W | g y < 0} ∧ IsConnected {y ∈ W | 0 < g y} ∧
      (∀ᵐ y ∂volume.restrict W, (y ∈ s ↔ g y < 0) ∧ (y ∉ s ↔ 0 < g y)) ∧
      ContDiffOn ℝ ∞ N W ∧
      (∀ y ∈ W, gradient g y ≠ 0 ∧ N y = ‖gradient g y‖⁻¹ • gradient g y ∧
        (y ∈ Subtype.val '' μ.support ↔ g y = 0) ∧
        (g y = 0 → y ∈ reducedBoundary μ ν ∧ reducedNormal μ ν y = N y)) ∧
      (∀ᵐ y ∂μ, y.val ∈ W → ν y = N y.val) ∧
      (μ.map Subtype.val).restrict W = (H m).restrict {y ∈ W | g y = 0}

end A056
