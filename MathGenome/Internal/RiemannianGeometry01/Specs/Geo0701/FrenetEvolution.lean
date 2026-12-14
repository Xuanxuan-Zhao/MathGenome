import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceCurveData
import Mathlib.Analysis.Matrix.Normed

open Set
open scoped ContDiff Matrix.Norms.Operator

namespace Specs.Geo0701.FrenetEvolution

open SpaceCurveData

/-- Global smooth Frenet frame evolution with prescribed positive curvature,
torsion, and initial positive orthonormal frame. Uniqueness is on the interval
and holds among all solutions of the differential equation with the same datum. -/
def Evolution : Prop :=
  ∀ {I : Set ℝ} {κ τ : ℝ → ℝ} {t₀ : ℝ} {F₀ : Mat3},
    IsDifferentiationInterval I →
    ContDiffOn ℝ ∞ κ I → ContDiffOn ℝ ∞ τ I →
    (∀ t ∈ I, 0 < κ t) →
    t₀ ∈ I → IsPositiveOrthonormalFrame F₀ →
    ∃ F : ℝ → Mat3, ContDiffOn ℝ ∞ F I ∧ F t₀ = F₀ ∧
      (∀ t ∈ I, HasDerivWithinAt F (F t * frenetMatrix (κ t) (τ t)) I t) ∧
      (∀ t ∈ I, IsPositiveOrthonormalFrame (F t)) ∧
      ∀ G : ℝ → Mat3, G t₀ = F₀ →
        (∀ t ∈ I, HasDerivWithinAt G (G t * frenetMatrix (κ t) (τ t)) I t) →
        EqOn G F I

end Specs.Geo0701.FrenetEvolution
