import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_LIPSCHITZ_APPROX
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData

noncomputable section
open MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace
namespace A056.Varifold

namespace GraphResidualSpec

def graphResidual : Prop :=
  ∀ {N m : ℕ} (l : ℝ), 0 < l → l < 1 →
    ∃ t C : ℝ, 0 < t ∧ 0 < C ∧ ∀ β : ℝ, 0 < β → β < (1/128)/8 →
    ∃ e : ℝ, 0 < e ∧ ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F e →
      V.curvatureBound F ≤ V.tilt P 0 1 →
      V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)) ∧
      (∀ M θ T, V.Represents M θ T →
        ∀ᵐ x ∂V.weight, x.val ∈ ball 0 (1/128) → θ x = 1) ∧
      (∀ x ∈ V.relativeSupport ∩ ball 0 (1/128), ‖x - P.val x‖ ≤ β) ∧
      MeasurableSet (V.goodTiltSet P t) ∧
      ∃ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
        LipschitzWith (Real.toNNReal l) f ∧ (∀ z, ‖f z‖ ≤ β) ∧
        (V.goodTiltSet P t = ∅ → f = 0) ∧
        V.goodTiltSet P t ⊆ (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128) ∧
        H m ((V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t) +
          H m (((fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128)) \
            V.goodTiltSet P t) ≤ ENNReal.ofReal C * (V.tilt P 0 1 + V.curvatureBound F) ∧
        ∀ (hm : 0 < m) (I : E m ≃ₗᵢ[ℝ] planeSubspace P)
          (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)),
          let D : Disk m := ⟨hm, 0, (1/128)/4, by norm_num⟩
          let g := fun x => J (f (I x))
          ∃ u : D.Pair (N-m), u ∈ D.W12 (N-m) ∧
            u.fst =ᵐ[D.measure] g ∧ u.snd =ᵐ[D.measure] Disk.jacobian g ∧
            (∫ x, ‖u.snd x‖ ^ 2 ∂D.measure) ≤ C * (V.tilt P 0 1).toReal ∧
            ∀ φ : E m → E (N-m), D.IsTest φ → ∀ K : ℝ, 0 ≤ K →
              (∀ x ∈ D.domain, ‖Disk.jacobian φ x‖ ≤ K) →
              |∫ x, ⟪u.snd x, Disk.jacobian φ x⟫_ℝ ∂D.measure| ≤
                C * (V.tilt P 0 1).toReal * K

end GraphResidualSpec
end A056.Varifold
