import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators
import Mathlib.Order.Bounds.Defs

universe s u

namespace UniversalAlgebra.HSPClosureSpec

open VarietyOperatorSpec

/-- HSP is the least class containing the given class and satisfying all four closure conditions. -/
def HSPIsLeast : Prop :=
  ∀ {sig : Signature.{s}} (K : Set (NonemptyAlg.{s, u} sig)),
    IsLeast {L : Set (NonemptyAlg.{s, u} sig) | K ⊆ L ∧ varietyValue L} (hspValue K)

end UniversalAlgebra.HSPClosureSpec

namespace UniversalAlgebra.SetHSPClosureSpec

universe w

open SetVarietyOperatorSpec

def HSPIsLeast : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig),
    IsLeast {L : SetAlgClass.{s, w} sig | K ≤ L ∧ varietyValue L} (hspValue K)

end UniversalAlgebra.SetHSPClosureSpec
