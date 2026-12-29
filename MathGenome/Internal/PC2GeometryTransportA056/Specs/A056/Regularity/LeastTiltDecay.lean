import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Metric
open scoped ENNReal
namespace A056.Varifold

def leastTilt {N m : ℕ} {U : Set (E N)} (V : Varifold U m) (x : E N) (r : ℝ) : ℝ≥0∞ :=
  ⨅ P : G N m, V.tilt P x r

namespace LeastTiltSpec

def leastTiltDecay : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ δ η α C : ℝ, 0 < δ ∧ 0 < η ∧ η < 1/4 ∧ 0 < α ∧ α < 1 ∧
      2 * α = Real.log (4/3) / Real.log (1/η) ∧ 0 < C ∧
    ∀ (ε : ℝ), ε ≤ δ → ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (H : ↥(ball (0 : E N) 1) → E N), V.UnitScale P H ε →
    ∀ x ∈ V.relativeSupport ∩ ball 0 (1/4), ∀ r : ℝ, 0 < r → r ≤ 1/2 →
      let L := 4 * (η⁻¹ ^ m)
      let F := fun s => V.leastTilt x s + ENNReal.ofReal (L * s) * V.curvatureBound H
      (∃ Q : G N m, V.tilt Q x r = V.leastTilt x r) ∧
      F (η * r) ≤ 3/4 * F r ∧
      V.leastTilt x r ≤ ENNReal.ofReal (C * ε * r ^ (2 * α))

end LeastTiltSpec
end A056.Varifold
