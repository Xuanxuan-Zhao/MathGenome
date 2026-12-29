import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianEntropy
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEuclideanArea
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Trace

open MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section
namespace A056.OT.Perturbation

variable {d : ℕ} (ζ : E d → E d)

def shift (h : ℝ) (x : E d) := x + h • ζ x

def jac (h : ℝ) (x : E d) :=
  LinearMap.det (LinearMap.id + h • (fderiv ℝ ζ x).toLinearMap)

def divField (x : E d) := LinearMap.trace ℝ (E d) (fderiv ℝ ζ x).toLinearMap

def geometrySpec : Prop :=
  ∀ {n : ℕ} (v : E n → E n), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : ℝ),
      (∃ e : E n ≃ₜ E n, ⇑e = shift v h ∧ ContDiff ℝ ∞ (⇑e : E n → E n) ∧
        ContDiff ℝ ∞ (⇑e.symm : E n → E n)) ∧
      ∀ x, 0 < jac v h x ∧
        |Real.log (jac v h x) - h * divField v x| ≤ C * h ^ 2

def transportSpec : Prop :=
  ∀ {n : ℕ} (v : E n → E n), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ μ : ProbabilityMeasure (E n),
      HasFiniteMoment 2 μ → entropy μ ≠ ⊤ →
      let ν := μ.map (shift v h)
      (ν : Measure (E n)) ≪ euclideanVolume n ∧
      (∀ᵐ x ∂euclideanVolume n, entropyDensity ν (euclideanVolume n) (shift v h x) =
        entropyDensity μ (euclideanVolume n) x / jac v h x) ∧
      entropy ν = entropy μ + ((-(∫ x, Real.log (jac v h x) ∂(μ : Measure (E n))) : ℝ) : EReal)

def variationSpec : Prop :=
  ∀ {n : ℕ} (v : E n → E n), ContDiff ℝ ∞ v → HasCompactSupport v →
    ∀ μ : ProbabilityMeasure (E n), HasFiniteMoment 2 μ → entropy μ ≠ ⊤ →
      HasDerivAt (fun h => (entropy (μ.map (shift v h))).toReal)
        (-(∫ x, divField v x ∂(μ : Measure (E n)))) 0

end A056.OT.Perturbation
