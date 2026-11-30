import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import Mathlib.Basic.Finite.Defs

universe s u

namespace UniversalAlgebra.IndecomposableFactorsSpec

/-- Every finite nonempty algebra is a finite direct product of finite, nontrivial,
directly indecomposable algebras. The indexing type is empty exactly for a singleton. -/
def FiniteIndecomposableDecomposition : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] [Finite A] (M : Algebra S A),
    ∃ (I : Type) (_ : Finite I) (B : I → NonemptyAlg.{s, u} S),
      (∀ i, Finite (B i).val.Carrier ∧
        @SubdirectClassificationSpec.directlyIndecomposableValue S (B i).val.Carrier
          (B i).property (B i).val.algebra) ∧
      Nonempty (AlgIso M (ProductSpec.nonemptyProductValue B).val.algebra) ∧
      (IsEmpty I ↔ Subsingleton A)

end UniversalAlgebra.IndecomposableFactorsSpec
