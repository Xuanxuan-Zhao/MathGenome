import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedCongruences
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe u

namespace UniversalAlgebra.RelativeFreeKernelSpec

variable {S : Signature.{u}} {X : Type u}

def IdentityCongruenceType :=
  ∀ {S : Signature.{u}} (_K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    Congruence (AbsoluteTermAlgebraSpec.algebraValue S X)

def identityCongruenceValue : IdentityCongruenceType.{u} := fun K X =>
  { toSetoid :=
      { r := fun p q => ∀ A, K A → ∀ v : X → A.val.Carrier,
            TermSyntaxSpec.evalValue A.val.algebra v p =
              TermSyntaxSpec.evalValue A.val.algebra v q
        iseqv :=
          ⟨fun _ _ _ _ => rfl, fun h A hA v => (h A hA v).symm,
            fun h₁ h₂ A hA v => (h₁ A hA v).trans (h₂ A hA v)⟩ }
    compatible := fun σ _ _ h A hA v =>
      congrArg (A.val.algebra.op σ) (funext fun i => h i A hA v) }

def IdentityCongruenceRelType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop)
    (p q : Term S X),
    identityCongruenceValue K X p q ↔
      ∀ A, K A → ∀ v : X → A.val.Carrier,
        TermSyntaxSpec.evalValue A.val.algebra v p =
          TermSyntaxSpec.evalValue A.val.algebra v q

private def evaluationHom (A : NonemptyAlg.{u, u} S) (v : X → A.val.Carrier) :
    Hom (AbsoluteTermAlgebraSpec.algebraValue S X) A.val.algebra :=
  ⟨TermSyntaxSpec.evalValue A.val.algebra v, fun _ _ => rfl⟩

def IdentityCongruenceIntersectionType : Prop :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    identityCongruenceValue K X =
      GeneratedCongruencesSpec.intersectionValue
        {θ | ∃ (A : NonemptyAlg.{u, u} S), K A ∧
          ∃ v : X → A.val.Carrier, θ = KernelSpec.kernelValue (evaluationHom A v)}

def IdentityCongruenceTotalType : Prop :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    (¬ ∃ A, K A ∧ Nonempty (X → A.val.Carrier)) →
      identityCongruenceValue K X =
        GeneratedCongruencesSpec.totalValue (AbsoluteTermAlgebraSpec.algebraValue S X)

def CarrierType := ∀ {S : Signature.{u}}, (NonemptyAlg.{u, u} S → Prop) → Type u → Type u

def carrierValue : CarrierType.{u} := fun K X =>
  Quotient (identityCongruenceValue K X).toSetoid

def AlgebraType :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    Algebra S (carrierValue K X)

def algebraValue : AlgebraType.{u} := fun K X =>
  QuotientAlgebraSpec.quotientAlgebraValue (identityCongruenceValue K X)

def QuotientMapType :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    Hom (AbsoluteTermAlgebraSpec.algebraValue S X) (algebraValue K X)

def quotientMapValue : QuotientMapType.{u} := fun K X =>
  QuotientAlgebraSpec.quotientMapValue (identityCongruenceValue K X)

def QuotientMapSurjectiveType : Prop :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    Function.Surjective (quotientMapValue K X)

def QuotientMapEqType : Prop :=
  ∀ {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop)
    (p q : Term S X),
    quotientMapValue K X p = quotientMapValue K X q ↔
      ∀ A, K A → ∀ v : X → A.val.Carrier,
        TermSyntaxSpec.evalValue A.val.algebra v p =
          TermSyntaxSpec.evalValue A.val.algebra v q

def GeneratorType :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) {X : Type u},
    X → carrierValue K X

def generatorValue : GeneratorType.{u} := fun {_} K {X} x =>
  Quotient.mk (identityCongruenceValue K X).toSetoid (Term.var x)

def BundledType :=
  ∀ {S : Signature.{u}} (_K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    Nonempty (Term S X) → NonemptyAlg.{u, u} S

def bundledValue : BundledType.{u} := fun K X h =>
  ⟨⟨carrierValue K X, algebraValue K X⟩, h.map (quotientMapValue K X)⟩

def OneElementType : Prop :=
  ∀ {S : Signature.{u}} (K : NonemptyAlg.{u, u} S → Prop) (X : Type u),
    Nonempty (Term S X) → (¬ ∃ A, K A ∧ Nonempty (X → A.val.Carrier)) →
      Nonempty (carrierValue K X) ∧ Subsingleton (carrierValue K X)

end UniversalAlgebra.RelativeFreeKernelSpec

universe s w x

namespace UniversalAlgebra.SetRelativeFreeSpec

set_option linter.checkUnivs false

variable {S : Signature.{s}} {X : Type x}

def IdentityCongruenceType :=
  ∀ {S : Signature.{s}} (_K : SetAlgClass.{s, w} S) (X : Type x),
    Congruence (AbsoluteTermAlgebraSpec.algebraValue S X)

def identityCongruence : IdentityCongruenceType.{s, w, x} := fun K X =>
  { toSetoid :=
      { r := fun p q => ∀ A, K A → ∀ v : X → A.Carrier,
            TermSyntaxSpec.evalValue A.algebra v p =
              TermSyntaxSpec.evalValue A.algebra v q
        iseqv :=
          ⟨fun _ _ _ _ => rfl, fun h A hA v => (h A hA v).symm,
            fun h₁ h₂ A hA v => (h₁ A hA v).trans (h₂ A hA v)⟩ }
    compatible := fun σ _ _ h A hA v =>
      congrArg (A.algebra.op σ) (funext fun i => h i A hA v) }

def IdentityCongruenceRelType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
    (p q : Term S X),
    identityCongruence K X p q ↔
      ∀ A, K A → ∀ v : X → A.Carrier,
        TermSyntaxSpec.evalValue A.algebra v p =
          TermSyntaxSpec.evalValue A.algebra v q

private def evaluationHom (A : SetAlg.{s, w} S) (v : X → A.Carrier) :
    Hom (AbsoluteTermAlgebraSpec.algebraValue S X) A.algebra :=
  ⟨TermSyntaxSpec.evalValue A.algebra v, fun _ _ => rfl⟩

def IdentityCongruenceIntersectionType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    identityCongruence K X =
      GeneratedCongruencesSpec.intersectionValue
        {θ | ∃ (A : SetAlg.{s, w} S), K A ∧
          ∃ v : X → A.Carrier, θ = KernelSpec.kernelValue (evaluationHom A v)}

def IdentityCongruenceTotalType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    (¬ ∃ A, K A ∧ Nonempty (X → A.Carrier)) →
      identityCongruence K X =
        GeneratedCongruencesSpec.totalValue (AbsoluteTermAlgebraSpec.algebraValue S X)

def CarrierType := ∀ {S : Signature.{s}}, SetAlgClass.{s, w} S → Type x → Type (max s x)

def Carrier : CarrierType.{s, w, x} := fun K X =>
  Quotient (identityCongruence K X).toSetoid

def AlgebraType :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    Algebra S (Carrier K X)

def algebra : AlgebraType.{s, w, x} := fun K X =>
  QuotientAlgebraSpec.quotientAlgebraValue (identityCongruence K X)

def QuotientMapType :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    Hom (AbsoluteTermAlgebraSpec.algebraValue S X) (algebra K X)

def quotientMap : QuotientMapType.{s, w, x} := fun K X =>
  QuotientAlgebraSpec.quotientMapValue (identityCongruence K X)

def QuotientMapSurjectiveType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    Function.Surjective (quotientMap K X)

def QuotientMapEqType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
    (p q : Term S X),
    quotientMap K X p = quotientMap K X q ↔
      ∀ A, K A → ∀ v : X → A.Carrier,
        TermSyntaxSpec.evalValue A.algebra v p =
          TermSyntaxSpec.evalValue A.algebra v q

def GeneratorType :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) {X : Type x},
    X → Carrier K X

def generator : GeneratorType.{s, w, x} := fun {_} K {X} x =>
  Quotient.mk (identityCongruence K X).toSetoid (Term.var x)

def TermSmallType : Prop :=
  ∀ (S : Signature.{s}) (X : Type x), Small.{w} S.Symbol → Small.{w} X →
    Small.{w} (Term S X)

def BundledType :=
  ∀ {S : Signature.{s}} (_K : SetAlgClass.{s, w} S) (X : Type x),
    [Small.{w} (Term S X)] → Nonempty (Term S X) → SetAlg.{s, w} S

noncomputable def bundled : BundledType.{s, w, x} := fun K X _ h =>
  letI : Small.{w} (Carrier K X) := small_quotient (identityCongruence K X).toSetoid
  SetAlg.ofAlgebra (algebra K X) (h.map (quotientMap K X))

def BundledIsoType :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s,w} S) (X : Type x)
    [Small.{w} (Term S X)] (h : Nonempty (Term S X)),
    AlgIso (algebra K X) (bundled K X h).algebra

noncomputable def bundledIso : BundledIsoType.{s, w, x} := fun K X _ h =>
  letI : Small.{w} (Carrier K X) := small_quotient (identityCongruence K X).toSetoid
  SetAlg.ofAlgebraIso (algebra K X) (h.map (quotientMap K X))

def OneElementType : Prop :=
  ∀ {S : Signature.{s}} (K : SetAlgClass.{s, w} S) (X : Type x),
    Nonempty (Term S X) → (¬ ∃ A, K A ∧ Nonempty (X → A.Carrier)) →
      Nonempty (Carrier K X) ∧ Subsingleton (Carrier K X)

end UniversalAlgebra.SetRelativeFreeSpec
