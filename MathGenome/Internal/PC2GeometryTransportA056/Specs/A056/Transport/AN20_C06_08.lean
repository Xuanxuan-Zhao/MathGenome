import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData

namespace A056.OT.JKO.Spec

def unique_step : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n}, Admissible V τ m →
    ∃! ν, Step V τ m ν

def unique_sequence : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n}, Admissible V τ m →
    ∃! μ, IsSequence V τ m μ

def energy_estimate : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n} {μ : ℕ → Law n},
    IsSequence V τ m μ → ∀ k, Admissible V τ (μ k) ∧
      action τ μ k + (freeEnergy V (μ k).law).toReal ≤ (freeEnergy V m.law).toReal

def moment_estimate : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n} {μ : ℕ → Law n},
    IsSequence V τ m μ → ∀ k,
      (secondMoment (μ k).law).toReal ≤
        2 * (secondMoment m.law).toReal + 4 * (k * τ) * action τ μ k

def uniform_estimates : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ} {m : Law n} {μ : ℕ → Law n},
    IsSequence V τ m μ → ∀ (T : ℝ) (k : ℕ), k * τ ≤ T →
    let α := 1 / (8 * T)
    let B := if T = 0 then 0 else 2 * ((freeEnergy V m.law).toReal +
      2 * α * (secondMoment m.law).toReal + Real.log (gaussianMass n α).toReal)
    (0 ≤ action τ μ k ∧ action τ μ k ≤ B) ∧
      (secondMoment (μ k).law).toReal ≤ 2 * (secondMoment m.law).toReal + 4 * T * B

end A056.OT.JKO.Spec
