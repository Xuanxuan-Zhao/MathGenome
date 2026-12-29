import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.JacobianData
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace A056.TiltSpec
open LinearMap

/-- The projection restricted to S takes values in the ambient Euclidean space.
The squared Hilbert–Schmidt norm of D is tr(D*D). -/
def tiltAlgebra : Prop :=
  ∀ {n m : ℕ} (S P : G n m),
    let A := P.val.comp (planeSubspace S).subtypeL
    let c := fun i : Fin m => A.toLinearMap.singularValues i.val
    let D := S.val.toLinearMap - P.val.toLinearMap
    let d := trace ℝ (E n) (D.adjoint ∘ₗ D) / 2
    let t := (m : ℝ) - trace ℝ (E n) (S.val.toLinearMap ∘ₗ P.val.toLinearMap)
    (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ d = t ∧ t = ∑ i, (1 - c i ^ 2) ∧
      columnJacobian A = ∏ i, c i ∧
      0 ≤ 1 - columnJacobian A ∧ 1 - columnJacobian A ≤ d

def tiltFull : Prop :=
  ∀ {n : ℕ} (S P : G n n),
    S = P ∧ S.val = 1 ∧ columnJacobian (P.val.comp (planeSubspace S).subtypeL) = 1

end A056.TiltSpec
