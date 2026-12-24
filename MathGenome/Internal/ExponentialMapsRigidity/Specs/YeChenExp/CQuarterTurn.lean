import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef

open Filter
open scoped Topology

namespace Specs.YeChenExp.CQuarterTurn

open Specs.YeChenExp.CDepthDef
open Specs.YeChenExp.Field (InvariantCoefficient)

/-- The marked radius tends to one under the positive-return estimate above
one fixed positive depth and an invariant coefficient with the prescribed
local field limit. -/
def depthRadius_tendsto_one_type : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (D : ℕ → Set ℂ)
    (φ inv : ℕ → ℂ → ℂ) (H : ℕ → ℝ) (z : ℕ → ℂ)
    (f : ℂ → ℂ) (σ : ℤ) (p : ℕ → ℕ) (a : ℕ → ℝ)
    (μ ν : ℂ → ℂ) (b₀ : ℝ),
    DepthDiskFamily l D φ inv H →
    (∀ n, z n ∈ D n) →
    DepthReturnParameters l f σ p a →
    0 < b₀ →
    DepthRotationAt l D φ H f σ p a b₀ →
    InvariantCoefficient f μ →
    DepthFieldLimit l (fun n => depthNormalizedChart (φ n) (inv n) (z n)) μ ν →
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1)

end Specs.YeChenExp.CQuarterTurn
