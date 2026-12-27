import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.QuotientSeminorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_01
import Mathlib.LinearAlgebra.TensorProduct.Map

open scoped TensorProduct
namespace JointAnalysis.AN07.PiQuotientNormSpec
open D03_01Spec QuotientSeminormSpec

/-- The cost identity holds algebraically, including for closed subspaces
and continuous seminorms on locally convex spaces. -/
def formula : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] (M : Submodule 𝕜 E) (N : Submodule 𝕜 F)
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (v : (E ⧸ M) ⊗[𝕜] (F ⧸ N)),
    projectiveValue (quotientValue M p) (quotientValue N q) v =
      sInf (projectiveValue p q '' {u | TensorProduct.map M.mkQ N.mkQ u = v})

def normFormula : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (M : Submodule 𝕜 E) (N : Submodule 𝕜 F)
    (v : (E ⧸ M) ⊗[𝕜] (F ⧸ N)),
    projectiveValue (normSeminorm 𝕜 (E ⧸ M)) (normSeminorm 𝕜 (F ⧸ N)) v =
      sInf (projectiveValue (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) ''
        {u | TensorProduct.map M.mkQ N.mkQ u = v})

end JointAnalysis.AN07.PiQuotientNormSpec
