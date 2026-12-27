import Mathlib.LinearAlgebra.TensorProduct.RightExactness

namespace JointAnalysis.AN07

/-- The algebraic quotient map used in AN07-D03-04 and AN07-D03-07. -/
theorem tensorQuotient_surjective_ker {K E F : Type*} [Field K]
    [AddCommGroup E] [AddCommGroup F] [Module K E] [Module K F]
    (M : Submodule K E) (N : Submodule K F) :
    Function.Surjective (TensorProduct.map M.mkQ N.mkQ) ∧
      LinearMap.ker (TensorProduct.map M.mkQ N.mkQ) =
        LinearMap.range (LinearMap.rTensor F M.subtype) ⊔
        LinearMap.range (LinearMap.lTensor E N.subtype) := by
  constructor
  · exact TensorProduct.map_surjective M.mkQ_surjective N.mkQ_surjective
  · rw [sup_comm]
    exact TensorProduct.map_ker (LinearMap.exact_subtype_mkQ M) M.mkQ_surjective
      (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective

end JointAnalysis.AN07
