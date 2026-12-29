import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_08
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTStepVariation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFokkerPlanck

open MeasureTheory
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace A056.OT.JKO.Spec

def discreteEuler : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n} {μ : ℕ → Law n},
    IsSequence V τ m μ → ∀ (k : ℕ) {π : ProbabilityMeasure (E n × E n)},
    IsPowerOptimal (μ (k+1)) (μ k) π →
    ∀ v : E n → E n, ContDiff ℝ ∞ v → HasCompactSupport v →
    τ⁻¹ * (∫ z, ⟪z.1 - z.2, v z.1⟫ ∂(π : Measure (E n × E n))) =
      ∫ x, Perturbation.divField v x - ⟪gradient V x, v x⟫ ∂((μ (k+1)).law : Measure (E n))

def discreteFP : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n} {μ : ℕ → Law n},
    IsSequence V τ m μ → ∀ (k : ℕ) (φ : E n → ℝ), ContDiff ℝ ∞ φ →
    HasCompactSupport φ →
    |(∫ x, φ x ∂((μ (k+1)).law : Measure (E n))) -
      (∫ x, φ x ∂((μ k).law : Measure (E n))) -
      τ * (∫ x, fpGenerator V φ x ∂((μ (k+1)).law : Measure (E n)))| ≤
      (1/2 : ℝ) * (⨆ x, ‖fderiv ℝ (fderiv ℝ φ) x‖) * Wp (μ (k+1)) (μ k) ^ 2

end A056.OT.JKO.Spec
