import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTTimeKernel
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace A056

/-- The backward operator with unit diffusion. -/
def fpGenerator {n : ℕ} (V φ : E n → ℝ) (x : E n) : ℝ :=
  Laplacian.laplacian φ x - ⟪gradient V x, gradient φ x⟫

/-- Laws are read only on the closed half-line. Narrow continuity there
makes the value at zero the right trace. Tests are extended by zero to
Euclidean space-time, with compact support strictly inside positive time. -/
def IsFokkerPlanckSolution {n : ℕ} (V : E n → ℝ) (μ₀ : ProbabilityMeasure (E n))
    (μ : ℝ → ProbabilityMeasure (E n)) : Prop :=
  ContDiff ℝ 1 V ∧ ContinuousOn μ (Ici 0) ∧ μ 0 = μ₀ ∧
  ∀ ψ : WithLp 2 (ℝ × E n) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    tsupport ψ ⊆ {z | z.ofLp.1 > 0} →
    (∫ t in Ioi (0 : ℝ), ∫ x, deriv (fun s => ψ (WithLp.toLp 2 (s, x))) t +
      fpGenerator V (fun y => ψ (WithLp.toLp 2 (t, y))) x ∂(μ t : Measure (E n))) = 0

namespace OTFokkerPlanckSpec

def generatorType := ∀ {n : ℕ}, (E n → ℝ) → (E n → ℝ) → E n → ℝ
def generatorValue : generatorType := @fpGenerator

def solutionType := ∀ {n : ℕ}, (E n → ℝ) → ProbabilityMeasure (E n) →
  (ℝ → ProbabilityMeasure (E n)) → Prop
def solutionValue : solutionType := @IsFokkerPlanckSolution

end OTFokkerPlanckSpec
end A056
