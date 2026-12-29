import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData

open Metric
open scoped ENNReal
namespace A056.Varifold.OneStepSpec

def oneStep : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ η e₀ : ℝ, 0 < η ∧ η < 1/4 ∧ 0 < e₀ ∧
    ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F e₀ →
      V.curvatureBound F ≤ V.tilt P 0 1 →
      ∃ P' : G N m, V.tilt P' 0 η ≤ V.tilt P 0 1 / 2

end A056.Varifold.OneStepSpec
