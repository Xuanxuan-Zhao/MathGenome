import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.IdentityModelOperators
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s w x

namespace UniversalAlgebra.IdentityKernelSpec

open SetIdentityModelOperatorsSpec (classSatisfiesIdentityValue)
open SetRelativeFreeSpec (algebra identityCongruence quotientMap)
open SetVarietyOperatorSpec (hspValue)

/-- Equality of term classes is validity of the identity throughout the class. -/
def QuotientMapEqIffSatisfiesIdentityType : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) {X : Type x},
    Nonempty (Term sig X) → ∀ p q : Term sig X,
      quotientMap K X p = quotientMap K X q ↔ classSatisfiesIdentityValue K p q

/-- Adjoining products, subalgebras and homomorphic images leaves the kernel unchanged. -/
def IdentityCongruenceHSPType : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) (X : Type x),
    Nonempty (Term sig X) →
      identityCongruence (hspValue K) X = identityCongruence K X

/-- The quotient isomorphism identifies the classes of each term, including the variables. -/
def QuotientHSPIsoType : Prop :=
  ∀ {sig : Signature.{s}} (K : SetAlgClass.{s, w} sig) (X : Type x),
    Nonempty (Term sig X) →
      ∃ e : AlgIso (algebra K X) (algebra (hspValue K) X),
        ∀ t : Term sig X, e (quotientMap K X t) = quotientMap (hspValue K) X t

end UniversalAlgebra.IdentityKernelSpec
