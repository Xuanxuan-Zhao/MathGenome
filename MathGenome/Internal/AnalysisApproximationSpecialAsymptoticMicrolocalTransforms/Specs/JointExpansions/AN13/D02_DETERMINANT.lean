import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block

namespace Specs.JointExpansions.AN13

def determinantBound : Prop :=
  ∀ {𝕜 : Type*} [RCLike 𝕜] {K m : ℕ} (G : Matrix (Fin K) (Fin K) 𝕜),
    G.IsUpperTriangular ∨ G.IsLowerTriangular →
    ∀ (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin K))), Module.finrank 𝕜 V = m →
    1 ≤ m → m < K →
    let g := fun i => WithLp.toLp 2 (G i)
    (∏ i, ‖G i i‖ ^ 2) ≤
      ((∑ i, ‖V.starProjection (g i)‖ ^ 2) / (m : ℝ)) ^ m *
      ((∑ i, ‖g i - V.starProjection (g i)‖ ^ 2) / ((K - m : ℕ) : ℝ)) ^ (K - m)

end Specs.JointExpansions.AN13
