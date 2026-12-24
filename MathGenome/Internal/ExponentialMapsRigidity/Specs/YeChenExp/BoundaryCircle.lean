import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open Set Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.BoundaryCircle

/-- Almost every radius in `(0, ρ / 2)` gives a circle contained in `U`
under the stated covering and cluster value hypotheses. Finite cluster
values are tested by sequences in the domain. -/
def boundary_circle_type : Prop :=
  ∀ (p : ℂ) (ρ : ℝ) (U : Set ℂ) (π H : ℂ → ℂ) (v : ℂ) (S : Set ℂ),
    D12Complex.IsDomain U → U ⊆ Base.disk p ρ →
    Geometry.PlaneHolomorphicCover Base.unitDisk U π →
    D12Complex.HolomorphicOn U H →
    (∃ z ∈ U, ∃ w ∈ U, H z ≠ H w) →
    (∃ ε > 0, ∀ z ∈ U, ε ≤ ‖H z - v‖) →
    S.Countable → v ∉ S →
    (∀ q ∈ frontier U ∩ Base.disk p ρ, ∀ a : ℂ, ∀ z : ℕ → ℂ,
      (∀ j, z j ∈ U) → Tendsto z atTop (𝓝 q) →
      Tendsto (H ∘ z) atTop (𝓝 a) → a ∈ S) →
    ∀ᵐ s ∂volume.restrict (Ioo 0 (ρ / 2)), Metric.sphere p s ⊆ U

end Specs.YeChenExp.BoundaryCircle
