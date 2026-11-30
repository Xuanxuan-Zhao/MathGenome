import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import Mathlib.CategoryTheory.Limits.Shapes.Terminal

universe s u

namespace UniversalAlgebra.InitialNonemptyAlgebraSpec

open CategoryTheory.Limits

local instance (S : Signature.{s}) : CategoryTheory.Category (NonemptyAlg.{s, u} S) :=
  HomomorphismSpec.nonemptyCategoryValue S

def ClosedTermAlgebraType :=
  (S : Signature.{s}) →
    Nonempty (Term S PEmpty.{u + 1}) → NonemptyAlg.{s, max s u} S

def closedTermAlgebraValue : ClosedTermAlgebraType.{s, u} := fun S h =>
  ⟨⟨Term S PEmpty.{u + 1}, AbsoluteTermAlgebraSpec.algebraValue S PEmpty.{u + 1}⟩, h⟩

/-- The term algebra on an empty set of variables is initial whenever it has an element. -/
def ClosedTermAlgebraIsInitialType : Prop :=
  ∀ (S : Signature.{s}) (h : Nonempty (Term S PEmpty.{u + 1})),
    Nonempty (IsInitial (closedTermAlgebraValue S h))

/-- The category of nonempty algebras has an initial object exactly when the signature
has an operation of arity zero. The carrier universe contains the signature's universe. -/
def HasInitialIffExistsNullaryType : Prop :=
  ∀ S : Signature.{s},
    HasInitial (NonemptyAlg.{s, max s u} S) ↔ ∃ σ : S.Symbol, S.arity σ = 0

end UniversalAlgebra.InitialNonemptyAlgebraSpec
