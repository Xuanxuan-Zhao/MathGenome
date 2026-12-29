import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_03
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C05_05
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRelativeEntropy
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
namespace A056.OT.Spec

def entropySupport : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (μ ν : Pp (E d) 2 (by norm_num))
    (ρ : E d → ℝ) (C : ℝ) (π : ProbabilityMeasure (E d × E d)),
    entropy μ.law ≠ ⊤ → entropy ν.law ≠ ⊤ →
    (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (ρ x)) = μ.law →
    (∀ x, 0 < ρ x) → ContDiff ℝ 1 ρ →
    (∀ x, ‖gradient (Real.log ∘ ρ) x‖ ≤ C * (1 + ‖x‖)) →
    IsPowerOptimal μ ν π →
    let h := Real.log ∘ ρ
    let D := fun z : E d × E d => ⟪gradient h z.1, z.2 - z.1⟫
    (∃ B : ℝ, ∀ x, |h x| ≤ B * (1 + ‖x‖ ^ 2)) ∧
    (∀ t : unitInterval, let ξ := interpolationLaw π t
      Integrable h (ξ : Measure (E d)) ∧ 0 ≤ relativeEntropy ξ μ.law ∧
      relativeEntropy ξ μ.law = entropy ξ - ↑(∫ x, h x ∂(ξ : Measure (E d)))) ∧
    (∃ A : ℝ, let b := fun z : E d × E d => A * (1 + ‖z.1‖ + ‖z.2‖) * ‖z.2 - z.1‖
      Integrable b (π : Measure (E d × E d)) ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ z, |(h (interpolatePoint t z) - h z.1) / t| ≤ b z) ∧
    Integrable D (π : Measure (E d × E d)) ∧
    (↑(∫ z, D z ∂(π : Measure (E d × E d))) : EReal) ≤ entropy ν.law - entropy μ.law

end A056.OT.Spec
