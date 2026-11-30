import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s u

namespace UniversalAlgebra.SimplicitySpec

open SubdirectClassificationSpec QuotientAlgebraSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

def SimpleImpliesSubdirectlyIrreducible : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A},
    simpleValue M → subdirectlyIrreducibleValue M

def SubdirectlyIrreducibleImpliesDirectlyIndecomposable : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] {M : Algebra S A},
    subdirectlyIrreducibleValue M → directlyIndecomposableValue M

def QuotientSimpleIffMaximal : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [hA : Nonempty A] {M : Algebra S A}
    (θ : Congruence M), θ < ⊤ →
    (@simpleValue S (Quotient θ.toSetoid) (hA.map (Quotient.mk θ.toSetoid))
      (quotientAlgebraValue θ) ↔
      ∀ φ : Congruence M, θ ≤ φ → φ < ⊤ → φ = θ)

end UniversalAlgebra.SimplicitySpec
