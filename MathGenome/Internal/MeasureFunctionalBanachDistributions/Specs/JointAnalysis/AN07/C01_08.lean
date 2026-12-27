import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace JointAnalysis.AN07.C01_08.Spec

universe u v

def HilbertQuotient : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (M : Submodule 𝕜 H) [IsClosed (M : Set H)],
    (∃ e : M.orthogonal ≃ₗᵢ[𝕜] (H ⧸ M), ∀ z, e z = M.mkQ z.val) ∧
    Nonempty (InnerProductSpace 𝕜 (H ⧸ M)) ∧ CompleteSpace (H ⧸ M) ∧
    ∀ q : H ⧸ M, ∃ z : H, z ∈ M.orthogonal ∧ M.mkQ z = q ∧ ‖z‖ = ‖q‖ ∧
      ∀ x : H, M.mkQ x = q → ‖z‖ ≤ ‖x‖ ∧ (‖x‖ = ‖z‖ ↔ x = z)

end JointAnalysis.AN07.C01_08.Spec
