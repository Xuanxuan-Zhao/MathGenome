import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.TiltData

noncomputable section
open MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace
namespace A056.Varifold

def goodTiltSet {N m : ℕ} (V : Varifold (ball (0 : E N) 1) m)
    (P : G N m) (t : ℝ) : Set (E N) :=
  {x | x ∈ V.relativeSupport ∩ ball 0 (1/128) ∧
    ∀ s : ℝ, 0 < s → s < 1/16 → V.tilt P x s ≤ ENNReal.ofReal t}

namespace GoodTiltGraphSpec

def goodTiltGraph : Prop :=
  ∀ {N m : ℕ} (l : ℝ), 0 < l → l < 1 →
    ∃ t : ℝ, 0 < t ∧ ∀ β : ℝ, 0 < β → β < (1/128)/8 →
    ∃ e : ℝ, 0 < e ∧ ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F e →
      V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)) ∧
      (∀ M θ T, V.Represents M θ T →
        ∀ᵐ x ∂V.weight, x.val ∈ ball 0 (1/128) → θ x = 1) ∧
      (∀ x ∈ ball (0 : E N) (1/4), ∀ s : ℝ, 0 < s → s < 1/2 →
        V.ballMass x s ≤ (ω m + min (ENNReal.ofReal t) (ω m / 2)) * ENNReal.ofReal s ^ m) ∧
      (∀ x ∈ V.relativeSupport ∩ ball 0 (1/128), ‖x - P.val x‖ ≤ β) ∧
      MeasurableSet (V.goodTiltSet P t) ∧
      ∃ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
        LipschitzWith (Real.toNNReal l) f ∧ (∀ z, ‖f z‖ ≤ β) ∧
        (V.goodTiltSet P t = ∅ → f = 0) ∧
        V.goodTiltSet P t ⊆ (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128)

end GoodTiltGraphSpec
end A056.Varifold
