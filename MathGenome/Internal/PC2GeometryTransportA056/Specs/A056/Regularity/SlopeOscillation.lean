import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.SupportGraphDisk
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.DiskSobolevData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GraphTrace
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Metric
open scoped InnerProductSpace
namespace A056.Varifold.SlopeOscillationSpec

def slopeChart : Prop :=
  ∀ {N m : ℕ} (P : G N m),
    let U := planeSubspace P
    ∃ A : G N m → (U →L[ℝ] ↥Uᗮ),
    ∀ Q : G N m, Real.sqrt (projectionGapSq Q P) ≤ 1/4 →
      let D := U.orthogonalProjectionOnto.comp (Q.val.comp U.subtypeL)
      (∃ B : U →L[ℝ] U, D.comp B = 1 ∧ B.comp D = 1 ∧ ‖B‖ ≤ 2 ∧
        A Q = (Uᗮ.orthogonalProjectionOnto.comp (Q.val.comp U.subtypeL)).comp B) ∧
      planeSubspace Q = LinearMap.range (GraphTrace.lift U (A Q).toLinearMap) ∧
      ‖A Q‖ ≤ 2 * Real.sqrt (projectionGapSq Q P) ∧
      ∀ S : G N m, Real.sqrt (projectionGapSq S P) ≤ 1/4 →
        ‖A S - A Q‖ ≤ 4 * Real.sqrt (projectionGapSq S Q)

def slopeOscillation : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m < N →
    ∃ δ α C : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
    ∀ ε : ℝ, ε ≤ δ →
    ∀ (P : G N m) (V : Varifold (ball (0 : E N) 1) m)
      (F : ↥(ball (0 : E N) 1) → E N), V.UnitScale P F ε →
      V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)) ∧
      (∀ M θ T, V.Represents M θ T →
        ∀ᵐ x ∂V.weight, x.val ∈ ball 0 (1/128) → θ x = 1) ∧
      ∃ f : planeSubspace P → ↥(planeSubspace P)ᗮ,
        LipschitzWith 1 f ∧ f 0 = 0 ∧
        V.relativeSupport ∩ ball 0 (1/128) ⊆
          GraphTrace.graph (planeSubspace P) f '' planeDisk P (1/128) ∧
        GraphTrace.graph (planeSubspace P) f '' planeDisk P ((1/128)/8) ⊆
          V.relativeSupport ∩ ball 0 (1/128) ∧
        ∀ (I : E m ≃ₗᵢ[ℝ] planeSubspace P) (J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m)),
          let D := Disk.jacobian (fun y => J (f (I y)))
          ∀ z ∈ ball (0 : E m) (1/2048), ∀ s : ℝ, 0 < s → s ≤ 1/1024 →
            (∫ y in ball z (s/2), ‖D y - (⨍ w in ball z (s/2), D w)‖ ^ 2) ≤
              C * ε * s ^ ((m : ℝ) + 2 * α)

end A056.Varifold.SlopeOscillationSpec
