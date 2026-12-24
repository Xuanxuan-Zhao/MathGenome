import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLogStep
import Mathlib.Algebra.Order.Floor.Semiring

noncomputable section

open Filter Set
open scoped ENNReal Topology YeChenExp

namespace Specs.YeChenExp.CInfiniteStep

open CDepthDef CLogStep

/-- At infinite limiting depth, repetitions of a single return lift to translation
by any prescribed positive vertical distance in the oriented logarithmic chart. -/
def logarithmic_infinite_iterates_type : Prop :=
  ∀ {l : Filter ℕ} {D : ℕ → Set ℂ} {φ inv : ℕ → ℂ → ℂ}
    {H : ℕ → ℝ} {z : ℕ → ℂ} {f : ℂ → ℂ} {σ : ℤ} {p : ℕ → ℕ}
    {a : ℕ → ℝ},
    DepthDiskFamily l D φ inv H → (∀ᶠ n in l, z n ∈ D n) →
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1) →
    Tendsto (markedDepth D φ H z) l (𝓝 ∞) →
    DepthReturnParameters l f σ p a →
    (∃ b₀ > 0, DepthRotationAt l D φ H f σ p a b₀) →
    ∀ u : ℝ, 0 < u →
      ∃ L : ℕ → ℂ → ℂ,
        LogLift l f (fun n => ⌊u * depthScale φ H z n / a n⌋₊ * p n)
          (fun n => depthLogChart (φ n) (inv n) (z n)) L ∧
        ∀ ⦃K : Set ℂ⦄, IsCompact K → K ⊆ depthHalfPlane →
          TendstoUniformlyOn L (fun V => V + Complex.I * ((σ : ℝ) * u : ℝ)) l K

end Specs.YeChenExp.CInfiniteStep
