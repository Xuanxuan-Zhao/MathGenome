import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Real Laplacian
open scoped ContDiff
namespace JointExpansions.AN15
noncomputable section
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def gaussianEstimate {d : ℕ} (N : ℕ) (C : ℝ) (b : Space d → ℂ) : Prop :=
  ∀ L : ℝ, 0 < L → ∃ r : ℂ, ‖r‖ ≤ C / L ^ N ∧
    (∫ u, Real.exp (-(L / 2) * ‖u‖ ^ 2) • b u) =
      ((2 * π / L) ^ ((d : ℝ) / 2)) •
        ((∑ j ∈ Finset.range N, (Laplacian.laplacian^[j] b) 0 /
          (2 ^ j * (j.factorial : ℂ) * (L : ℂ) ^ j)) + r)

def GaussianTaylorSpec : Prop :=
  ∀ d N : ℕ, 1 ≤ N →
    (∀ b : Space d → ℂ, ContDiff ℝ ∞ b → HasCompactSupport b →
      ∃ C : ℝ, gaussianEstimate N C b) ∧
    (∀ M : ℝ, 0 ≤ M → ∃ C : ℝ, ∀ b : Space d → ℂ,
      ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ k ≤ 2 * N, ∀ x, ‖iteratedFDeriv ℝ k b x‖ ≤ M) → gaussianEstimate N C b)
end
end JointExpansions.AN15
