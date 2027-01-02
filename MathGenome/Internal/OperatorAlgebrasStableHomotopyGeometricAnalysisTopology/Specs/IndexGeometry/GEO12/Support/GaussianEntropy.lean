import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Real
open scoped ContDiff

namespace IndexGeometry.GEO12.Gaussian
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def logFactor (n : ℕ) (τ : ℝ) := (n : ℝ) / 2 * log (4 * π * τ)

def density (τ : ℝ) (x : Space n) :=
  exp (-(1 / (4 * τ)) * ‖x‖ ^ 2 - logFactor n τ)

def gamma (n : ℕ) (τ : ℝ) : Measure (Space n) :=
  volume.withDensity (fun x => ENNReal.ofReal (density τ x))

def W (τ : ℝ) (w : Space n → ℝ) :=
  (∫ x, 4 * τ * ‖fderiv ℝ w x‖ ^ 2 - w x ^ 2 * log (w x ^ 2)) -
    logFactor n τ - n
end IndexGeometry.GEO12.Gaussian

namespace Specs.IndexGeometry.GEO12.Gaussian
open _root_.IndexGeometry.GEO12.Gaussian

def logSobolev : Prop :=
  ∀ (n : ℕ) (τ : ℝ), 0 < τ → ∀ h : Space n → ℝ, ContDiff ℝ ∞ h →
    (∃ a b : ℝ, 0 < a ∧ ∀ x, a ≤ h x ∧ h x ≤ b ∧
      ‖fderiv ℝ h x‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ b) →
    (∫ x, h x ∂gamma n τ) = 1 →
    (∫ x, h x * log (h x) ∂gamma n τ) ≤
      τ * ∫ x, ‖fderiv ℝ h x‖ ^ 2 / h x ∂gamma n τ

def euclideanW : Prop :=
  ∀ (n : ℕ) (τ : ℝ), 0 < τ → ∀ w : Space n → ℝ, ContDiff ℝ ∞ w →
    HasCompactSupport w → (∫ x, w x ^ 2) = 1 → 0 ≤ W τ w

end Specs.IndexGeometry.GEO12.Gaussian
