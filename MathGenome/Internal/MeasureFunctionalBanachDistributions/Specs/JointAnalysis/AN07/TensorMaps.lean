import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct
namespace JointAnalysis.AN07.TensorMapsSpec
open TensorTopologySpec

/-- Both estimates hold even before requiring continuity of the seminorms. -/
def map_le : Prop :=
  ∀ (b : Bool) {𝕜 E F G H : Type*} [RCLike 𝕜]
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G] [Module 𝕜 H]
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    (S : E →L[𝕜] G) (T : F →L[𝕜] H)
    (p : Seminorm 𝕜 G) (q : Seminorm 𝕜 H) (u : E ⊗[𝕜] F),
    value b 𝕜 G H p q (TensorProduct.map S.toLinearMap T.toLinearMap u) ≤
      value b 𝕜 E F (p.comp S.toLinearMap) (q.comp T.toLinearMap) u

def continuous_map : Prop :=
  ∀ (b : Bool) {𝕜 E F G H : Type*} [RCLike 𝕜]
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup G] [AddCommGroup H]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G] [Module 𝕜 H]
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace H]
    (S : E →L[𝕜] G) (T : F →L[𝕜] H),
    Continuous (X := Space b 𝕜 E F) (Y := Space b 𝕜 G H) (fun u =>
      (TensorProduct.map S.toLinearMap T.toLinearMap u : Space b 𝕜 G H))

end JointAnalysis.AN07.TensorMapsSpec
