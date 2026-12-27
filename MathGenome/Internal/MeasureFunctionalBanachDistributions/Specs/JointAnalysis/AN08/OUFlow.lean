import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GaussianByParts

open MeasureTheory ProbabilityTheory
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

def ouFlow {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (t : ℝ) (h : E n → F) (x : E n) : F :=
  ∫ g, h (Real.exp (-t) • x + Real.sqrt (1 - Real.exp (-t)^2) • g) ∂stdGaussian (E n)

namespace Specs
def ouInvariant : Prop :=
  ∀ {n : ℕ} (t : ℝ), 0 ≤ t → ∀ (h : E n → ℝ), Continuous h →
    (∃ C, ∀ x, ‖h x‖ ≤ C) →
    (∫ x, ouFlow t h x ∂stdGaussian (E n)) = ∫ x, h x ∂stdGaussian (E n)

def ouBounds : Prop :=
  ∀ {n : ℕ} (t : ℝ) (h : E n → ℝ), Continuous h →
    ∀ l u : ℝ, (∀ x, l ≤ h x ∧ h x ≤ u) →
    ∀ x, l ≤ ouFlow t h x ∧ ouFlow t h x ≤ u

def ouSpatial : Prop :=
  ∀ {n : ℕ} (t : ℝ) (h : E n → ℝ), ContDiff ℝ 2 h →
    ∀ C : ℝ, (∀ x, ‖h x‖ ≤ C) → (∀ x, ‖fderiv ℝ h x‖ ≤ C) →
    (∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C) →
    ContDiff ℝ 2 (ouFlow t h) ∧
    fderiv ℝ (ouFlow t h) = Real.exp (-t) • ouFlow t (fderiv ℝ h) ∧
    fderiv ℝ (fderiv ℝ (ouFlow t h)) =
      Real.exp (-t)^2 • ouFlow t (fderiv ℝ (fderiv ℝ h))

def ouTime : Prop :=
  ∀ {n : ℕ} (t : ℝ), 0 < t → ∀ (h : E n → ℝ), ContDiff ℝ 2 h →
    ∀ C : ℝ, (∀ x, ‖h x‖ ≤ C) → (∀ x, ‖fderiv ℝ h x‖ ≤ C) →
    (∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ C) →
    ∀ x, HasDerivAt (fun r => ouFlow r h x)
      ((∑ i, coordD i (coordD i (ouFlow t h)) x) - ∑ i, x i * coordD i (ouFlow t h) x) t
end Specs
end JointAnalysis.AN08
