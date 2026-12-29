import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.RectifiableVarifoldData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

open MeasureTheory Filter Metric
open scoped Topology ENNReal CompactlySupported

namespace A056.RectifiableVarifoldTangentSpec

def tangent : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} {V : Varifold U m} {M : Set (E N)}
    {θ : U → ℝ} {T : E N → G N m}, 1 ≤ m → V.Represents M θ T →
    ∀ᵐ x ∂V.weight, V.HasTheta x.val (ENNReal.ofReal (θ x)) ∧
      (∀ φ : C_c(E N × G N m, ℝ),
        Tendsto (fun r : ℝ => if hr : 0 < r then
          ∫ z, φ (z.1.val, z.2) ∂V.rescale x.val r hr else 0)
          (𝓝[>] 0) (𝓝 (θ x * ∫ y, φ (y, T x.val)
            ∂(H m).restrict (planeSubspace (T x.val) : Set (E N))))) ∧
      Tendsto (fun r : ℝ => (r ^ m)⁻¹ *
        ∫ z in {z : GrassmannBundle U m | z.1.val ∈ ball x.val r},
          ∑ i : Fin N, ‖(z.2.val - (T x.val).val)
            (EuclideanSpace.basisFun (Fin N) ℝ i)‖ ^ 2 ∂V.val)
        (𝓝[>] 0) (𝓝 0)

def eq_of_weight : Prop :=
  ∀ {N m : ℕ} {U : Set (E N)} {V W : Varifold U m},
    V.IsRectifiable → W.IsRectifiable → V.weight = W.weight → V = W

end A056.RectifiableVarifoldTangentSpec
