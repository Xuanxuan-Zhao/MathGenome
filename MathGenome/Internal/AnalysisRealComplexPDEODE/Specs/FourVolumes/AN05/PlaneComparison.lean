import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH
import Mathlib.Analysis.Complex.Harmonic.MeanValue

open Metric Filter Topology InnerProductSpace
namespace FourVolumes.AN05

def SmallCircleSubmean (D : Set ℂ) (u : ℂ → EReal) : Prop :=
  ∀ a ∈ D, ∀ᶠ r in 𝓝[>] (0 : ℝ), u a ≤ extendedCircleMean u a r

namespace Specs

def harmonicComparison : Prop :=
  ∀ {D : Set ℂ} {u : ℂ → EReal}, IsOpen D → IsUpperSemicontinuousPotential D u →
    SmallCircleSubmean D u → ∀ {a : ℂ} {R : ℝ}, 0 < R → closedBall a R ⊆ D →
    ∀ h : ℂ → ℝ, ContinuousOn h (closedBall a R) → HarmonicOnNhd h (ball a R) →
    (∀ z ∈ sphere a R, u z ≤ (h z : EReal)) →
    ∀ z ∈ closedBall a R, u z ≤ (h z : EReal)

def poissonBoundary : Prop :=
  ∀ {R : ℝ}, 0 < R → ∀ b : ℂ → ℝ, ContinuousOn b (sphere 0 R) →
    ∀ w ∈ sphere (0 : ℂ) R, Tendsto (fun z : ℂ =>
      (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi,
        ((R^2 - ‖z‖^2) / ‖circleMap 0 R t - z‖^2) * b (circleMap 0 R t))
      (𝓝[ball 0 R] w) (𝓝 (b w))

def subharmonic_of_small : Prop :=
  ∀ {D : Set ℂ} {u : ℂ → EReal}, IsOpen D → IsUpperSemicontinuousPotential D u →
    SmallCircleSubmean D u → IsSubharmonicOn D u

def circleMean_mono : Prop :=
  ∀ {D : Set ℂ} {u : ℂ → EReal}, IsSubharmonicOn D u →
    ∀ {a : ℂ} {r R : ℝ}, 0 < r → r ≤ R → closedBall a R ⊆ D →
    extendedCircleMean u a r ≤ extendedCircleMean u a R

end Specs
end FourVolumes.AN05
