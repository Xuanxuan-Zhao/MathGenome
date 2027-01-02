import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic

open Metric
namespace IndexGeometry.TOP08.Radial

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Boundary (n : ℕ) := sphere (0 : Space n) 1
abbrev Disk (n : ℕ) := closedBall (0 : Space n) 1

/-- F represents the disk map in ambient coordinates. Only its restriction to
the disk enters the differentiability assertion. -/
def radialExtensionStatement : Prop :=
  ∀ (n : ℕ) (g : Boundary n ≃ₜ Boundary n),
    ∃ (F : Space n → Space n) (H : Disk n ≃ₜ Disk n),
      (∀ x : Disk n, (H x).val = F x.val) ∧
      F 0 = 0 ∧
      (∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ u : Boundary n, F (r • u.val) = r • (g u).val) ∧
      (∀ u : Boundary n, F u.val = (g u).val) ∧
      (DifferentiableWithinAt ℝ F (Disk n) 0 ↔
        ∃ A : Space n ≃ₗᵢ[ℝ] Space n, ∀ u : Boundary n, A u.val = (g u).val)

end IndexGeometry.TOP08.Radial
