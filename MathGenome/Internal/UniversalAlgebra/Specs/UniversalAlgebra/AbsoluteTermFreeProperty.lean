import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms

universe s x y u v

namespace UniversalAlgebra.AbsoluteTermFreePropertySpec

open AbsoluteTermAlgebraSpec (algebraValue variableValue)
open HomomorphismSpec (compValue)

def IsFreeOnType :=
  ∀ {S : Signature.{s}} {X : Type x} {F : Type u},
    (NonemptyAlg.{s, v} S → Prop) → Algebra S F → (X → F) → Prop

/-- The extension property relative to a class, independent of membership of the source. -/
def isFreeOnValue : IsFreeOnType.{s, x, u, v} := fun K F generators =>
  ∀ A : NonemptyAlg _, K A → ∀ assignment : _ → A.val.Carrier,
    ∃! h : Hom F A.val.algebra, ∀ a, h (generators a) = assignment a

def EvalHomType :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u},
    (M : Algebra S A) → (X → A) → Hom (algebraValue S X) M

def evalHomValue : EvalHomType.{s, x, u} := fun M assignment =>
  { toFun := TermSyntaxSpec.evalValue M assignment
    map_op' := fun _ _ => rfl }

def RestrictHomType :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {M : Algebra S A},
    Hom (algebraValue S X) M → (X → A)

def restrictHomValue : RestrictHomType.{s, x, u} := fun h x => h (variableValue x)

def RenameHomType :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y},
    (X → Y) → Hom (algebraValue S X) (algebraValue S Y)

def renameHomValue : RenameHomType.{s, x, y} :=
  fun rename => evalHomValue (algebraValue _ _) (variableValue ∘ rename)

def ExistsUniqueExtensionType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u}
    (M : Algebra S A) (assignment : X → A),
    (∀ x, evalHomValue M assignment (variableValue x) = assignment x) ∧
      ∀ h : Hom (algebraValue S X) M,
        (∀ x, h (variableValue x) = assignment x) → h = evalHomValue M assignment

def RestrictHomBijectiveType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {M : Algebra S A},
    Function.Bijective (restrictHomValue (S := S) (X := X) (M := M))

def EvalHomNaturalTargetType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (assignment : X → A),
    compValue h (evalHomValue M assignment) = evalHomValue N (h ∘ assignment)

def EvalHomNaturalVariablesType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {Y : Type y} {A : Type u}
    (M : Algebra S A) (assignment : Y → A) (rename : X → Y),
    compValue (evalHomValue M assignment) (renameHomValue rename) =
      evalHomValue M (assignment ∘ rename)

def TermIsFreeOnType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} (K : NonemptyAlg.{s, v} S → Prop),
    isFreeOnValue K (algebraValue S X) variableValue

def FreeOnExistsUniqueAlgIsoType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : NonemptyAlg.{s, u} S → Prop}
    {F G : NonemptyAlg.{s, u} S}
    {i : X → F.val.Carrier} {j : X → G.val.Carrier},
    K F → K G → isFreeOnValue K F.val.algebra i → isFreeOnValue K G.val.algebra j →
      ∃! e : AlgIso F.val.algebra G.val.algebra, ∀ x, e (i x) = j x

/-- A nonempty absolute term algebra and any other absolutely free pair on the same
variables have a unique isomorphism carrying each variable leaf to its marked element.
The other pair's universal law is used at the two carrier universes. -/
def TermExistsUniqueAlgIsoType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {F : NonemptyAlg.{s, u} S}
    (i : X → F.val.Carrier), Nonempty (Term S X) →
    isFreeOnValue (fun _ : NonemptyAlg.{s, max s x} S => True) F.val.algebra i →
    isFreeOnValue (fun _ : NonemptyAlg.{s, u} S => True) F.val.algebra i →
      ∃! e : AlgIso (algebraValue S X) F.val.algebra, ∀ x, e (variableValue x) = i x

end UniversalAlgebra.AbsoluteTermFreePropertySpec
