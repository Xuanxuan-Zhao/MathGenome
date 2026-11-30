import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeExtension

universe s x u

namespace UniversalAlgebra.RelativeFreeGeneratorsSpec

open GeneratedSubuniverseSpec (generatedSubuniverseValue)
open RelativeFreeKernelSpec (algebraValue carrierValue generatorValue)
open RelativeFreeExtensionSpec (extensionValue)

/-- The variable leaves generate the term algebra under the grafting operations. -/
def TermVariablesGenerateType : Prop :=
  ∀ (S : Signature.{s}) (X : Type x),
    generatedSubuniverseValue (AbsoluteTermAlgebraSpec.algebraValue S X)
      (Set.range AbsoluteTermAlgebraSpec.variableValue) = Set.univ

/-- A class containing a model with two distinct elements separates variables. -/
def GeneratorInjectiveType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop),
    Nonempty (Term S X) →
    (∃ A, K A ∧ ∃ a b : A.val.Carrier, a ≠ b) →
    Function.Injective (generatorValue K (X := X))

/-- With a nonempty class of singleton models, the free carrier has exactly one element. -/
def OneElementOfSubsingletonType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop),
    Nonempty (Term S X) → (∃ A, K A) → (∀ A, K A → Subsingleton A.val.Carrier) →
    Nonempty (carrierValue K X) ∧ Subsingleton (carrierValue K X)

/-- The variable classes generate the relative free algebra. -/
def GeneratorsGenerateType : Prop :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    generatedSubuniverseValue (algebraValue K X) (Set.range (generatorValue K)) = Set.univ

/-- The canonical extension of a generating assignment into a member of the class is onto. -/
def ExtensionSurjectiveType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop),
    Nonempty (Term S X) →
    ∀ (A : NonemptyAlg.{u, u} S) (hA : K A) (v : X → A.val.Carrier),
      generatedSubuniverseValue A.val.algebra (Set.range v) = Set.univ →
      Function.Surjective (extensionValue K A hA v)

end UniversalAlgebra.RelativeFreeGeneratorsSpec

universe w

namespace UniversalAlgebra.SetRelativeFreeGeneratorsSpec

open GeneratedSubuniverseSpec (generatedSubuniverseValue)
open SetRelativeFreeSpec (algebra Carrier generator)
open SetRelativeFreeExtensionSpec (extension)

/-- A class containing a model with two distinct elements separates variables. -/
def GeneratorInjectiveType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S),
    Nonempty (Term S X) →
    (∃ A, K A ∧ ∃ a b : A.Carrier, a ≠ b) →
    Function.Injective (generator K (X := X))

/-- With a nonempty class of singleton models, the free carrier has exactly one element. -/
def OneElementOfSubsingletonType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S),
    Nonempty (Term S X) → (∃ A, K A) → (∀ A, K A → Subsingleton A.Carrier) →
    Nonempty (Carrier K X) ∧ Subsingleton (Carrier K X)

/-- The variable classes generate the relative free algebra. -/
def GeneratorsGenerateType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    generatedSubuniverseValue (algebra K X) (Set.range (generator K)) = Set.univ

/-- The canonical extension of a generating assignment into a member of the class is onto. -/
def ExtensionSurjectiveType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S),
    Nonempty (Term S X) →
    ∀ (A : SetAlg.{s, w} S) (hA : K A) (v : X → A.Carrier),
      generatedSubuniverseValue A.algebra (Set.range v) = Set.univ →
      Function.Surjective (extension K A hA v)

end UniversalAlgebra.SetRelativeFreeGeneratorsSpec
