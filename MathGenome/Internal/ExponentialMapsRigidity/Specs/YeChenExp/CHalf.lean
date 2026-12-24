import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDepthDef
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology YeChenExp

namespace Specs.YeChenExp.CHalf

open CDepthDef
open Specs.YeChenExp.Base (planeArea UnivalentOn)
open Specs.YeChenExp.Field (InvariantCoefficient LocallyL1ConvergesOn pullback)

/-- Proposition 5.2 for arbitrary families of conformal disks with the stated
depth estimates. In the infinite-depth branch only the first return is needed. -/
def half_plane_limit_type : Prop :=
  ∀ (l : Filter ℕ) [l.NeBot] (D : ℕ → Set ℂ)
    (φ inv : ℕ → ℂ → ℂ) (H : ℕ → ℝ) (z : ℕ → ℂ)
    (f : ℂ → ℂ) (σ : ℤ) (p q : ℕ → ℕ) (a b : ℕ → ℝ)
    (μ ν : ℂ → ℂ) (κ : ℝ≥0∞),
    DepthDiskFamily l D φ inv H →
    (∀ n, z n ∈ D n) →
    0 < κ → Tendsto (markedDepth D φ H z) l (𝓝 κ) →
    ((κ ≠ ∞ ∧ DepthRotations l D φ H f σ p q a b ∧
        ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ Tendsto a l (𝓝 A) ∧ Tendsto b l (𝓝 B) ∧
          Irrational (A / B)) ∨
      (κ = ∞ ∧ DepthReturnParameters l f σ p a ∧
        ∃ b₀ > 0, DepthRotationAt l D φ H f σ p a b₀)) →
    InvariantCoefficient f μ →
    DepthFieldLimit l (fun n => depthNormalizedChart (φ n) (inv n) (z n)) μ ν →
    Tendsto (fun n => depthRadius (φ n) (z n)) l (𝓝 1) ∧
    LocallyL1ConvergesOn l (fun _ => depthHalfPlane) depthHalfPlane
      (fun n => pullback (depthLogChart (φ n) (inv n) (z n)) μ) (pullback depthCayley ν) ∧
    (∃ G : AddSubgroup ℝ, Dense (G : Set ℝ) ∧
      ∀ t ∈ G, pullback (fun V => V + (t : ℂ) * Complex.I) (pullback depthCayley ν)
        =ᵐ[planeArea.restrict depthHalfPlane] pullback depthCayley ν) ∧
    (ContinuousOn ν 𝔻 ∧ ∀ w ∈ 𝔻, ‖ν w‖ = 1) ∧
    ∀ (Q : ℂ → ℂ) (ω : ℂ), UnivalentOn 𝔻 Q → ‖ω‖ = 1 →
      EqOn ν (fun w => ω * (starRingEnd ℂ (deriv Q w) / deriv Q w)) 𝔻 →
      ∃ A B : ℂ, EqOn (Q ∘ depthCayley) (fun V => A * V + B) depthHalfPlane

end Specs.YeChenExp.CHalf
