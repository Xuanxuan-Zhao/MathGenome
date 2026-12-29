import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.LeastTiltDecay

open Metric
namespace A056.Varifold.PlaneControlSpec

def minimizingPlaneControl : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ ε : ℝ, ε ≤ δ → ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (H : ↥(ball (0 : E N) 1) → E N), V.UnitScale P H ε →
    ∀ x ∈ V.relativeSupport ∩ ball 0 (1/4), ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      (∀ Q : G N m, V.tilt Q x r = V.leastTilt x r →
        Real.sqrt (projectionGapSq Q P) ≤ C * Real.sqrt ε) ∧
      V.tilt P x r ≤ ENNReal.ofReal (C * ε)

end A056.Varifold.PlaneControlSpec
