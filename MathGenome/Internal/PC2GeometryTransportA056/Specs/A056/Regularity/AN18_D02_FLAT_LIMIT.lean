import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData

open Metric
namespace A056.FlatLimitSpec

def flatLimit : Prop :=
  ∀ {N m : ℕ} (b : ℝ), 0 < b → b < 1/2 →
    ∃ e : ℝ, 0 < e ∧ ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F e →
      (∀ x ∈ V.relativeSupport ∩ ball 0 (1/2), ‖x - P.val x‖ < b) ∧
      (∀ x ∈ ball (0 : E N) (1/4), ∀ s : ℝ, 0 < s → s < 1/2 →
        V.ballMass x s ≤ (ω m + ENNReal.ofReal b) * ENNReal.ofReal s ^ m)

end A056.FlatLimitSpec
