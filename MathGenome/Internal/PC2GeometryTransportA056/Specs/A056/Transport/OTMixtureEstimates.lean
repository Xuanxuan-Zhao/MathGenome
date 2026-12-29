import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianKernel
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
namespace A056.OT.Mixture
variable {n : ℕ}

def center (κ t : ℝ) (y : E n) := Real.exp (-κ * t) • y

def kernel (κ t : ℝ) (x y : E n) : ℝ :=
  (2 * Real.pi * ouVariance κ t) ^ (-(n : ℝ) / 2) *
    Real.exp (-‖x - center κ t y‖ ^ 2 / (2 * ouVariance κ t))

def rho (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x : E n) :=
  ∫ y, kernel κ t x y ∂(μ : Measure (E n))

def mean (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x : E n) :=
  (rho μ κ t x)⁻¹ • ∫ y, kernel κ t x y • center κ t y ∂(μ : Measure (E n))

def covariance (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x u : E n) :=
  (rho μ κ t x)⁻¹ • ∫ y, (kernel κ t x y * ⟪center κ t y - mean μ κ t x, u⟫) •
    (center κ t y - mean μ κ t x) ∂(μ : Measure (E n))

def velocity (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x : E n) :=
  -gradient (fun z => Real.log (rho μ κ t z) + ouPotential κ z) x

def BoundedLaw (μ : ProbabilityMeasure (E n)) : Prop :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ y ∂(μ : Measure (E n)), ‖y‖ ≤ R

def Regular : Prop :=
  ∀ {n : ℕ} (μ : ProbabilityMeasure (E n)), BoundedLaw μ → ∀ {κ : ℝ}, 0 ≤ κ →
    ContDiffOn ℝ ∞ (fun p : ℝ × E n => rho μ κ p.1 p.2) (Ioi 0 ×ˢ univ) ∧
    ∀ t : ℝ, 0 < t →
      (ouFlow κ t μ : Measure (E n)) = volume.withDensity (fun x => ENNReal.ofReal (rho μ κ t x)) ∧
      ∀ x : E n, 0 < rho μ κ t x ∧
        gradient (fun z => Real.log (rho μ κ t z)) x =
          (ouVariance κ t)⁻¹ • (mean μ κ t x - x) ∧
        DifferentiableAt ℝ (mean μ κ t) x ∧
        (∀ u, fderiv ℝ (mean μ κ t) x u = (ouVariance κ t)⁻¹ • covariance μ κ t x u) ∧
        deriv (fun s => rho μ κ s x) t +
          (∑ i : Fin n, ⟪fderiv ℝ (fun z => rho μ κ t z • velocity μ κ t z) x
            (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫) = 0

def Estimates : Prop :=
  ∀ {n : ℕ} (μ : ProbabilityMeasure (E n)), BoundedLaw μ → ∀ {κ : ℝ}, 0 ≤ κ →
    ∀ a b : ℝ, 0 < a → a ≤ b →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t ∈ Icc a b, ∀ x : E n,
      c * Real.exp (-C * (1 + ‖x‖ ^ 2)) ≤ rho μ κ t x ∧
      rho μ κ t x + ‖fderiv ℝ (rho μ κ t) x‖ +
        ‖fderiv ℝ (fderiv ℝ (rho μ κ t)) x‖ + |deriv (fun s => rho μ κ s x) t| ≤
          C * (1 + ‖x‖ ^ 2) * Real.exp (-c * ‖x‖ ^ 2) ∧
      ‖mean μ κ t x‖ ≤ C ∧ ‖velocity μ κ t x‖ ≤ C * (1 + ‖x‖) ∧
      ∀ z, ‖velocity μ κ t x - velocity μ κ t z‖ ≤ C * ‖x - z‖

end A056.OT.Mixture
