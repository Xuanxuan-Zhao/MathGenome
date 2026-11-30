import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermFreeProperty
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientFactorization
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.RelativeFreeKernel

universe u

namespace UniversalAlgebra.RelativeFreeExtensionSpec

open AbsoluteTermFreePropertySpec (evalHomValue isFreeOnValue)
open RelativeFreeKernelSpec (algebraValue generatorValue identityCongruenceValue quotientMapValue)

def ExtensionType :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop)
    (A : NonemptyAlg.{u, u} S), K A → (X → A.val.Carrier) →
      Hom (algebraValue K X) A.val.algebra

def extensionValue : ExtensionType.{u} := fun K A hA v =>
  QuotientFactorizationSpec.quotientLiftValue (identityCongruenceValue K _)
    (evalHomValue A.val.algebra v) (fun _ _ h => h A hA v)

def ExtensionCompQuotientMapType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop)
    (A : NonemptyAlg.{u, u} S) (hA : K A) (v : X → A.val.Carrier),
    HomomorphismSpec.compValue (extensionValue K A hA v) (quotientMapValue K X) =
      evalHomValue A.val.algebra v

def ExtensionGeneratorType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop)
    (A : NonemptyAlg.{u, u} S) (hA : K A) (v : X → A.val.Carrier) (x : X),
    extensionValue K A hA v (generatorValue K x) = v x

def IsFreeOnType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop),
    Nonempty (Term S X) → isFreeOnValue K (algebraValue K X) (generatorValue K)

end UniversalAlgebra.RelativeFreeExtensionSpec

universe s w x

namespace UniversalAlgebra.SetRelativeFreeExtensionSpec

open AbsoluteTermFreePropertySpec (evalHomValue)
open SetRelativeFreeSpec (algebra generator identityCongruence quotientMap)

def ExtensionType :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
    (A : SetAlg.{s, w} S), K A → (X → A.Carrier) →
      Hom (algebra K X) A.algebra

def extension : ExtensionType := fun K A hA v =>
  QuotientFactorizationSpec.quotientLiftValue (identityCongruence K _)
    (evalHomValue A.algebra v) (fun _ _ h => h A hA v)

def ExtensionCompQuotientMapType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
    (A : SetAlg.{s, w} S) (hA : K A) (v : X → A.Carrier),
    HomomorphismSpec.compValue (extension K A hA v) (quotientMap K X) =
      evalHomValue A.algebra v

def ExtensionGeneratorType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
    (A : SetAlg.{s, w} S) (hA : K A) (v : X → A.Carrier) (x : X),
    extension K A hA v (generator K x) = v x

def IsFreeOnType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S),
    Nonempty (Term S X) → SetAlgClass.freeOn K (algebra K X) (generator K)

end UniversalAlgebra.SetRelativeFreeExtensionSpec
