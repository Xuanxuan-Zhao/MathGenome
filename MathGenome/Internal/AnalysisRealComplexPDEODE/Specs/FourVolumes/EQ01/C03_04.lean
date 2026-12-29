import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Spatial
import MathGenome.Internal.LinearPDE.P201.Potential.BallPoisson
import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
open Metric P201
namespace FourVolumes.EQ01.C03_04

/-- Ambient representatives have no constraints outside the closed ball. -/
def Solves {n : ℕ} {𝕜 : Type} [RCLike 𝕜] (a : Space n) (r : ℝ)
    (g : C(sphere a r, 𝕜)) (u : Space n → 𝕜) : Prop :=
  ContinuousOn u (closedBall a r) ∧
  MeanValues.IsHarmonic ⟨ball a r, isOpen_ball⟩ u ∧
  ∀ y : sphere a r, u y = g y

/-- The P201 Poisson integral uses surface measure and the unit sphere area omega n. -/
def Statement : Prop :=
  ∀ {n : ℕ}, 1 ≤ n → ∀ (𝕜 : Type) [RCLike 𝕜] (a : Space n) (r : ℝ), 0 < r →
    ∃ T : C(sphere a r, 𝕜) →L[𝕜] C(closedBall a r, 𝕜), ‖T‖ = 1 ∧
      ∀ g, ∃ u, Solves a r g u ∧ (∀ x : closedBall a r, T g x = u x) ∧
        (∀ v, Solves a r g v → Set.EqOn v u (closedBall a r)) ∧
        (n = 1 → ∃ (L : Space n →L[ℝ] 𝕜) (b : 𝕜), ∀ x, u x = L x + b) ∧
        (2 ≤ n → ∀ x ∈ ball a r, u x = BallPoisson.poissonIntegral a r g x)

end FourVolumes.EQ01.C03_04
