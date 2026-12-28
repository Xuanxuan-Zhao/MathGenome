import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DiskProduct
import Mathlib.LinearAlgebra.Determinant

namespace JointTopology.Characteristic.DetDiagonal

def changeType : Prop :=
  ∀ {n : ℕ} (T U : DiskSpec.E n ≃ₗ[ℝ] (Fin n → ℝ))
    (g : DiskSpec.E n ≃ₗ[ℝ] DiskSpec.E n)
    (b : (Fin n → ℝ) ≃ₗ[ℝ] DiskSpec.E n) (a : Fin n → ℝ),
    (∀ v j, U (g v) j = a j * T v j) →
    (∏ j, a j) * (LinearEquiv.det (b.trans T)).val =
      (LinearEquiv.det (b.trans U)).val * (LinearEquiv.det g).val

end JointTopology.Characteristic.DetDiagonal
