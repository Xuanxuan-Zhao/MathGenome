import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_05

open Filter Set
open scoped Topology ENNReal

namespace A056.Transport

universe u
variable {Z : Type u} [MetricSpace Z]

/-- The real cost is used only on the effective domain. -/
noncomputable def stepCost (F : Z → EReal) (x : Z) (r : ℝ) (y : Z) : ℝ :=
  (F y).toReal + dist x y ^ 2 / (2 * r)

def StepMin (F : Z → EReal) (x : Z) (r : ℝ) (y : Z) : Prop :=
  F y ≠ ⊤ ∧ ∀ z, F z ≠ ⊤ → stepCost F x r y ≤ stepCost F x r z

noncomputable def stepEnvelope (F : Z → EReal) (x : Z) (r : ℝ) : ℝ :=
  sInf (stepCost F x r '' {y | F y ≠ ⊤})

def Expected.stepEnvelopeTheorem : Prop :=
  ∀ {Z : Type u} [MetricSpace Z] {F : Z → EReal} {x : Z},
    IsEnergy F → (∀ y, 0 ≤ F y) →
    (∀ c : ℝ, IsCompact {y | F y ≤ (c : EReal)}) → F x ≠ ⊤ →
    (∀ r : ℝ, 0 < r → ∃ y, StepMin F x r y) ∧
    (∀ r : ℝ, 0 < r → ∀ y, StepMin F x r y →
      stepEnvelope F x r = stepCost F x r y ∧
      dist x y ^ 2 ≤ 2 * r * (F x).toReal ∧
      descendingSlope F y ≤ ENNReal.ofReal (dist x y / r) ∧
      (DifferentiableAt ℝ (stepEnvelope F x) r →
        deriv (stepEnvelope F x) r = -(dist x y ^ 2) / (2 * r ^ 2))) ∧
    Tendsto (stepEnvelope F x) (𝓝[>] 0) (𝓝 (F x).toReal) ∧
    LocallyLipschitzOn (Ioi 0) (stepEnvelope F x)

end A056.Transport
