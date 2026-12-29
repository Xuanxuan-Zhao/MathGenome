import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData

namespace A056.OT.JKO.Spec

def objective_lowerBound : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {prev : Law n}, Admissible V τ prev →
    ∀ ν : Law n, let α := 1 / (8 * τ)
    ((Wp prev ν ^ 2 / (4 * τ) - 2 * α * (secondMoment prev.law).toReal -
      Real.log (gaussianMass n α).toReal : ℝ) : EReal) ≤ objective V τ prev ν

def exists_step : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {prev : Law n}, Admissible V τ prev →
    ∃ ν : Law n, Step V τ prev ν ∧ freeEnergy V ν.law ≠ ⊥ ∧ freeEnergy V ν.law ≠ ⊤

end A056.OT.JKO.Spec
