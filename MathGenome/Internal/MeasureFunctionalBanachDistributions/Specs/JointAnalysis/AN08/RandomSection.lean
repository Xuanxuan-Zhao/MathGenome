import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory
namespace JointAnalysis.AN08.Specs
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

/-- Only nonnegativity, subadditivity and the Euclidean bound are needed from the norm. -/
def randomSection : Prop :=
  ∀ {n k : ℕ} (f : E n → ℝ) {b δ : ℝ},
    (∀ x, 0 ≤ f x) → (∀ x y, f (x + y) ≤ f x + f y) →
    (∀ x, f x ≤ b * ‖x‖) → 0 < b → 0 < δ →
    ∀ S : Finset (E k), (∀ v ∈ S, ‖v‖ = 1) →
    let M := ∫ x, f x ∂stdGaussian (E n)
    2 * (S.card : ℝ) * Real.exp (-(δ ^ 2 * M ^ 2) / (2 * b ^ 2)) < 1 →
    (S.Nonempty → 0 < M) ∧
    ∃ A : Matrix (Fin n) (Fin k) ℝ, ∀ v ∈ S,
      (1 - δ) * M ≤ f (A.toEuclideanLin v) ∧ f (A.toEuclideanLin v) ≤ (1 + δ) * M

end JointAnalysis.AN08.Specs
