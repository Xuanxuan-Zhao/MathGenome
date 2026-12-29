import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Filter
open scoped Topology Pointwise ContDiff
namespace A056.Geometry.GSmoothSymmetricSpec

def smooth_symmetric_approximation : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ K : ConvexBody (E n), -(K : Set (E n)) = K →
    ∃ L : ℕ → ConvexBody (E n), Tendsto L atTop (𝓝 K) ∧
      ∀ j, -(L j : Set (E n)) = L j ∧
        ContDiffOn ℝ ∞ (bodySupport (L j)) ({0}ᶜ : Set (E n))

end A056.Geometry.GSmoothSymmetricSpec
