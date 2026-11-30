import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s w x u v

namespace UniversalAlgebra.FreeIdentificationsSpec

/-- The set of names after closing the prescribed identifications under equivalence. -/
abbrev NameQuotient {X : Type u} (R : X → X → Prop) :=
  Quotient (Relation.EqvGen.setoid R)

/-- The canonical map from the original names to the identified names. -/
def nameMap {X : Type u} (R : X → X → Prop) : X → NameQuotient R :=
  Quotient.mk (Relation.EqvGen.setoid R)

/-- Images of the prescribed pairs under the marking, which may identify names already. -/
def generatorPairs {X : Type u} {A : Type v} (g : X → A) (R : X → X → Prop) :
    A → A → Prop :=
  fun a b => ∃ x y, R x y ∧ g x = a ∧ g y = b

open SetRelativeFreeSpec (algebra generator)

def IdentificationsType : Prop :=
  ∀ {S : Signature.{s}} [Small.{w} S.Symbol] {X : Type x} [Finite X] [Nonempty X]
    (K : SetAlgClass.{s, w} S),
    SetVarietyOperatorSpec.varietyValue K → ∀ (R : X → X → Prop),
      let θ := GeneratedCongruencesSpec.generatedValue (algebra K X)
        (generatorPairs (generator K) R)
      ∃ f : Hom (algebra K X) (algebra K (NameQuotient R)),
        (∀ x, f (generator K x) = generator K (nameMap R x)) ∧
        KernelSpec.kernelValue f = θ ∧
        ∃ e : AlgIso (QuotientAlgebraSpec.quotientAlgebraValue θ)
            (algebra K (NameQuotient R)),
          ∀ a, e (QuotientAlgebraSpec.quotientMapValue θ a) = f a

/-- Equality under the canonical marking implies equality under every assignment
in every member of the class. In S08 the variable type is the quotient of names. -/
def TermsEqualType : Prop :=
  ∀ {S : Signature.{s}} {Y : Type x} (K : SetAlgClass.{s, w} S)
    (p q : Term S Y),
    TermSyntaxSpec.evalValue (algebra K Y) (generator K) p =
      TermSyntaxSpec.evalValue (algebra K Y) (generator K) q →
    ∀ (A : SetAlg.{s, w} S), K A → ∀ v : Y → A.Carrier,
      TermSyntaxSpec.evalValue A.algebra v p = TermSyntaxSpec.evalValue A.algebra v q

end UniversalAlgebra.FreeIdentificationsSpec
