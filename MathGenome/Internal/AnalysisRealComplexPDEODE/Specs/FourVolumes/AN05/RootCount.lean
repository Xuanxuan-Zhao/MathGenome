import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic

open Filter Metric Topology
namespace FourVolumes.AN05.Expected

/-- Only continuity at the base circle and holomorphy of the nearby slices
on a common open neighborhood are needed. -/
def stableRootCount : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (b : B) (F : B → ℂ → ℂ)
    (c : ℂ) (r : ℝ) (Ω : Set ℂ), 0 < r → IsOpen Ω → closedBall c r ⊆ Ω →
    (∀ᶠ x in 𝓝 b, DifferentiableOn ℂ (F x) Ω) →
    (∀ w ∈ sphere c r, ContinuousAt (Function.uncurry F) (b,w)) →
    (∀ w ∈ sphere c r, F b w ≠ 0) →
    ∀ᶠ x in 𝓝 b,
      (∀ w ∈ sphere c r, ‖F x w - F b w‖ < ‖F b w‖ ∧ F x w ≠ 0) ∧
      (∀ w ∈ ball c r, analyticOrderAt (F b) w ≠ ⊤ ∧ analyticOrderAt (F x) w ≠ ⊤) ∧
      ∃ s t : Finset ℂ,
        (∀ w, w ∈ s ↔ w ∈ ball c r ∧ F b w = 0) ∧
        (∀ w, w ∈ t ↔ w ∈ ball c r ∧ F x w = 0) ∧
        (∑ w ∈ s, analyticOrderNatAt (F b) w) = ∑ w ∈ t, analyticOrderNatAt (F x) w

def rootsEnterDisc : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (b : B) {d : ℕ} (a : Fin d → B → ℂ)
    (r : ℝ), 0 < r → (∀ j, ContinuousAt (a j) b) → (∀ j, a j b = 0) →
    ∀ᶠ x in 𝓝 b, ∀ w : ℂ, w ^ d + ∑ j : Fin d, a j x * w ^ (j : ℕ) = 0 → ‖w‖ < r

end FourVolumes.AN05.Expected
