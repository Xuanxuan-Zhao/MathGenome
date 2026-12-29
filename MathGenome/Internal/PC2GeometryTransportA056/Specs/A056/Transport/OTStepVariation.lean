import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPerturbation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData

open MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace A056.OT.JKO
open Perturbation

def stepVariationSpec : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {prev μ : Law n}
    {π : ProbabilityMeasure (E n × E n)},
    (∀ x, 0 ≤ V x) → ContDiff ℝ 1 V → 0 < τ →
    Step V τ prev μ → freeEnergy V μ.law ≠ ⊥ → freeEnergy V μ.law ≠ ⊤ →
    IsPowerOptimal μ prev π →
    ∀ v : E n → E n, ContDiff ℝ ∞ v → HasCompactSupport v →
    let a := ∫ x, fderiv ℝ V x (v x) ∂(μ.law : Measure (E n))
    let b := -(∫ x, divField v x ∂(μ.law : Measure (E n)))
    let c := τ⁻¹ * ∫ z, inner ℝ (z.1 - z.2) (v z.1) ∂(π : Measure (E n × E n))
    let Q := fun h : ℝ => (∫ z, ‖shift v h z.1 - z.2‖ ^ 2 ∂(π : Measure (E n × E n))) / (2 * τ)
    HasDerivAt (fun h => (potentialIntegral V (μ.law.map (shift v h))).toReal) a 0 ∧
    HasDerivAt (fun h => (entropy (μ.law.map (shift v h))).toReal) b 0 ∧
    HasDerivAt Q c 0 ∧ a + b + c = 0 ∧
    ∃ ν : ℝ → Law n, (∀ h, (ν h).law = μ.law.map (shift v h)) ∧
      (∀ h, penalty τ prev (ν h) ≤ Q h) ∧ penalty τ prev (ν 0) = Q 0 ∧
      HasDerivAt (fun h => penalty τ prev (ν h)) c 0

end A056.OT.JKO
