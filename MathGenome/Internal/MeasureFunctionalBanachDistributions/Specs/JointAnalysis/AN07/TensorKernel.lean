import Mathlib.LinearAlgebra.TensorProduct.RightExactness

namespace Specs.JointAnalysis.AN07

def tensorQuotient_surjective_ker : Prop :=
  ∀ {K E F : Type*} [Field K] [AddCommGroup E] [AddCommGroup F]
    [Module K E] [Module K F] (M : Submodule K E) (N : Submodule K F),
    Function.Surjective (TensorProduct.map M.mkQ N.mkQ) ∧
      LinearMap.ker (TensorProduct.map M.mkQ N.mkQ) =
        LinearMap.range (LinearMap.rTensor F M.subtype) ⊔
        LinearMap.range (LinearMap.lTensor E N.subtype)

end Specs.JointAnalysis.AN07
