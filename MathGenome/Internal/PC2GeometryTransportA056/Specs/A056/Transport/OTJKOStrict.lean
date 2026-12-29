import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTJKOData

open MeasureTheory
open scoped ENNReal
namespace A056.OT.JKO.Spec

def objective_strict : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {τ : ℝ}, (∀ x, 0 ≤ V x) → ContDiff ℝ 1 V → 0 < τ →
    ∀ prev μ ν : Law n, μ ≠ ν →
    freeEnergy V μ.law ≠ ⊥ → freeEnergy V μ.law ≠ ⊤ →
    freeEnergy V ν.law ≠ ⊥ → freeEnergy V ν.law ≠ ⊤ →
    ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
    ∃ σ : Law n, (σ.law : Measure (E n)) =
      ENNReal.ofReal a • (μ.law : Measure (E n)) + ENNReal.ofReal b • (ν.law : Measure (E n)) ∧
      freeEnergy V σ.law ≠ ⊥ ∧ freeEnergy V σ.law ≠ ⊤ ∧
      objective V τ prev σ <
        (a : EReal) * objective V τ prev μ + (b : EReal) * objective V τ prev ν

end A056.OT.JKO.Spec
