import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTConfinement
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianEntropy

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def gibbsEntropy : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞)
      (μ : ProbabilityMeasure (E d)), HasFiniteMoment 2 μ →
      relativeEntropy μ (gibbsLaw V h₀ hfin) =
        entropy μ + potentialIntegral V μ + (Real.log (gibbsMass V).toReal : EReal)

def gibbsEntropy_finite : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞)
      (μ : ProbabilityMeasure (E d)), HasFiniteMoment 2 μ →
      relativeEntropy μ (gibbsLaw V h₀ hfin) < ⊤ →
      (⊥ < entropy μ ∧ entropy μ < ⊤) ∧
      (⊥ < potentialIntegral V μ ∧ potentialIntegral V μ < ⊤) ∧
      Integrable V (μ : Measure (E d))

def gibbsEntropy_self : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞),
      let γ := gibbsLaw V h₀ hfin
      (⊥ < entropy γ ∧ entropy γ < ⊤) ∧
      (⊥ < potentialIntegral V γ ∧ potentialIntegral V γ < ⊤) ∧
      Integrable V (γ : Measure (E d))

end A056.OT.Spec
