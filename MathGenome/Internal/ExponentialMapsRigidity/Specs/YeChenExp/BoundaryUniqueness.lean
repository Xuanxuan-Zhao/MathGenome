import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.BoundaryUniqueness

/-- Almost everywhere on the circle is represented by Lebesgue measure in the
angle coordinate on `(0, 2π]`. Normalizing this measure gives the same null sets. -/
def radial_boundary_avoids_countable_type : Prop :=
  ∀ (b : ℂ → ℂ) (r : ℕ → ℝ) (bStar : ℝ → ℂ) (S : Set ℂ),
    D12Complex.HolomorphicOn Base.unitDisk b →
    (∃ M : ℝ, ∀ z ∈ Base.unitDisk, ‖b z‖ ≤ M) →
    (∃ z ∈ Base.unitDisk, ∃ w ∈ Base.unitDisk, b z ≠ b w) →
    (∀ j, 0 ≤ r j ∧ r j < 1) →
    Monotone r →
    Tendsto r atTop (𝓝 1) →
    (∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)),
      Tendsto (fun j => b (circleMap 0 (r j) θ)) atTop (𝓝 (bStar θ))) →
    S.Countable →
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * Real.pi)), bStar θ ∉ S

end Specs.YeChenExp.BoundaryUniqueness
