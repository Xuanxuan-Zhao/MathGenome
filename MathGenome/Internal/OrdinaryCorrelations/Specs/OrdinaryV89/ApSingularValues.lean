import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Specs.OrdinaryV89

open scoped Matrix

/-- The singular-value assertions in Appendix A.1 of the paper.
Matrices act on the standard Euclidean coordinate spaces via `Matrix.toEuclideanLin`. -/
def singularValuesStatement : Prop := by
  classical
  exact ∀ {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] (M : Matrix m n 𝕜),
    ∃ (e : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (σ : n → ℝ),
      (∀ j, 0 ≤ σ j) ∧
      (∀ j, (Mᴴ * M).toEuclideanLin (e j) = (σ j : 𝕜) ^ 2 • e j) ∧
      Orthonormal 𝕜 (fun j : {j : n // 0 < σ j} =>
        (((σ j.val)⁻¹ : ℝ) : 𝕜) • M.toEuclideanLin (e j.val)) ∧
      (∀ j, ¬ 0 < σ j → M.toEuclideanLin (e j) = 0)

end Specs.OrdinaryV89
