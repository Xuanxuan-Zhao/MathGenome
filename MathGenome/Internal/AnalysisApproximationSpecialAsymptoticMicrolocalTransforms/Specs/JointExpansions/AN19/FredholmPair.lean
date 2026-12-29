import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

open scoped QuotientGroup

namespace Specs.JointExpansions.AN19

/-- The Hilbert space criterion used in AN19-C03-05. -/
def fredholmPair : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
    (P : E →L[𝕜] F) (B : F →L[𝕜] E),
    IsCompactOperator (B.comp P - ContinuousLinearMap.id 𝕜 E) →
    IsCompactOperator (P.comp B - ContinuousLinearMap.id 𝕜 F) →
    IsClosed (Set.range P) ∧ FiniteDimensional 𝕜 P.ker ∧
      FiniteDimensional 𝕜 (F ⧸ P.range)

end Specs.JointExpansions.AN19
