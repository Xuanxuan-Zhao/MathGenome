import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFourierPDE

open MeasureTheory Set
namespace A056.OT.OUUniquenessSpec

def identification : Prop :=
  ∀ {n : ℕ} {κ : ℝ} {μ : ℝ → ProbabilityMeasure (E n)}, 0 ≤ κ →
    IsFokkerPlanckSolution (ouPotential κ) (μ 0) μ →
    (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, ∀ t ∈ Icc 0 T,
      Integrable (fun x => ‖x‖ ^ 2) (μ t : Measure (E n)) ∧
      (∫ x, ‖x‖ ^ 2 ∂(μ t : Measure (E n))) ≤ C) →
    ∀ t : ℝ, 0 ≤ t →
      (∀ ξ : E n, charFun (μ t : Measure (E n)) ξ =
        charFun (μ 0 : Measure (E n)) (Real.exp (-κ * t) • ξ) *
          Complex.exp (-(ouVariance κ t : ℂ) * (‖ξ‖ : ℂ)^2 / 2)) ∧
      μ t = ouFlow κ t (μ 0)

end A056.OT.OUUniquenessSpec
