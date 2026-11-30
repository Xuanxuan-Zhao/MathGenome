import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.AbsoluteTermFreeProperty
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedCongruences
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientFactorization
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s x u v

namespace UniversalAlgebra.PresentationSpec

open AbsoluteTermFreePropertySpec (isFreeOnValue)
open GeneratedCongruencesSpec (generatedValue)
open GeneratedSubuniverseSpec (generatedSubuniverseValue)
open KernelSpec (kernelValue)
open QuotientAlgebraSpec (quotientAlgebraValue quotientMapValue)
open QuotientFactorizationSpec (quotientLiftValue)
open VarietyOperatorSpec (classValue imageClosureValue)

set_option linter.checkUnivs false

def ExtensionType :=
  ∀ {S : Signature.{s}} {X : Type x} {B : Type u}
    {K : classValue.{s, v} S} {M : Algebra S B} {i : X → B},
    isFreeOnValue K M i → ∀ {A : NonemptyAlg.{s, v} S}, K A →
      (X → A.val.Carrier) → Hom M A.val.algebra

noncomputable def extensionValue : ExtensionType.{s, x, u, v} :=
  fun free _ inA assignment => Classical.choose (free _ inA assignment)

def ExtensionOnGenerators : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {B : Type u}
    {K : classValue.{s, v} S} {M : Algebra S B} {i : X → B}
    (free : isFreeOnValue K M i) {A : NonemptyAlg.{s, v} S} (inA : K A)
    (assignment : X → A.val.Carrier) (x : X),
    extensionValue free inA assignment (i x) = assignment x

def QuotientType :=
  ∀ {S : Signature.{s}} (F : NonemptyAlg.{s, u} S),
    (F.val.Carrier → F.val.Carrier → Prop) → NonemptyAlg.{s, u} S

def quotientValue : QuotientType.{s, u} := fun F R =>
  let θ := generatedValue F.val.algebra R
  ⟨⟨Quotient θ.toSetoid, quotientAlgebraValue θ⟩, F.property.map (quotientMapValue θ)⟩

def MarkingType :=
  ∀ {S : Signature.{s}} {X : Type x} {F : NonemptyAlg.{s, u} S},
    (X → F.val.Carrier) → (R : F.val.Carrier → F.val.Carrier → Prop) →
      (X → (quotientValue F R).val.Carrier)

def markingValue : MarkingType.{s, x, u} := fun {_ _ F} i R x =>
  quotientMapValue (generatedValue F.val.algebra R) (i x)

def QuotientMem : Prop :=
  ∀ {S : Signature.{s}} {K : classValue.{s, u} S} {F : NonemptyAlg.{s, u} S},
    imageClosureValue K → K F → ∀ R, K (quotientValue F R)

def QuotientSatisfiesRelations : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : classValue.{s, u} S}
    {F : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier}
    (free : isFreeOnValue K F.val.algebra i) (R : F.val.Carrier → F.val.Carrier → Prop)
    (inQ : K (quotientValue F R)),
    ∀ a b, R a b →
      extensionValue free inQ (markingValue i R) a =
        extensionValue free inQ (markingValue i R) b

def FactorType :=
  ∀ {S : Signature.{s}} {F A : NonemptyAlg.{s, u} S}
    (R : F.val.Carrier → F.val.Carrier → Prop) (h : Hom F.val.algebra A.val.algebra),
    (∀ a b, R a b → h a = h b) → Hom (quotientValue F R).val.algebra A.val.algebra

def factorValue : FactorType.{s, u} := fun {_ F _} R h identifies =>
  quotientLiftValue (generatedValue F.val.algebra R) h
    (fun _ _ hab => hab (kernelValue h) (fun {c d} hcd => identifies c d hcd))

def FactorOnClasses : Prop :=
  ∀ {S : Signature.{s}} {F A : NonemptyAlg.{s, u} S}
    (R : F.val.Carrier → F.val.Carrier → Prop) (h : Hom F.val.algebra A.val.algebra)
    (identifies : ∀ a b, R a b → h a = h b) (a : F.val.Carrier),
    factorValue R h identifies (quotientMapValue (generatedValue F.val.algebra R) a) = h a

def MarkedUniversalProperty : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : classValue.{s, u} S}
    {F A : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier}
    (free : isFreeOnValue K F.val.algebra i) (inA : K A)
    (R : F.val.Carrier → F.val.Carrier → Prop) (assignment : X → A.val.Carrier),
    (∀ a b, R a b → extensionValue free inA assignment a =
      extensionValue free inA assignment b) ↔
      ∃! g : Hom (quotientValue F R).val.algebra A.val.algebra,
        ∀ x, g (markingValue i R x) = assignment x

def ExtensionSurjective : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : classValue.{s, u} S}
    {F A : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier}
    (free : isFreeOnValue K F.val.algebra i) (inA : K A) (assignment : X → A.val.Carrier),
    generatedSubuniverseValue A.val.algebra (Set.range assignment) = Set.univ →
      Function.Surjective (extensionValue free inA assignment)

def KernelPresentation : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : classValue.{s, u} S}
    {F A : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier}
    (free : isFreeOnValue K F.val.algebra i) (inA : K A) (assignment : X → A.val.Carrier),
    generatedSubuniverseValue A.val.algebra (Set.range assignment) = Set.univ →
      let h := extensionValue free inA assignment
      let R := (kernelValue h : F.val.Carrier → F.val.Carrier → Prop)
      ∃ e : AlgIso (quotientValue F R).val.algebra A.val.algebra,
        (∀ a, e (quotientMapValue (generatedValue F.val.algebra R) a) = h a) ∧
        (∀ x, e (markingValue i R x) = assignment x)

end UniversalAlgebra.PresentationSpec

namespace UniversalAlgebra.SetPresentationSpec

open GeneratedCongruencesSpec (generatedValue)
open KernelSpec (kernelValue)
open QuotientAlgebraSpec (quotientAlgebraValue quotientMapValue)
open SetVarietyOperatorSpec (imageClosureValue)

/-- The quotient of the given marked model, presented on the same generators. -/
noncomputable def quotient {S : Signature.{s}} (F : SetAlg.{s,u} S)
    (R : F.Carrier → F.Carrier → Prop) : SetAlg.{s,u} S :=
  let θ := generatedValue F.algebra R
  SetAlg.ofAlgebra (quotientAlgebraValue θ) (F.nonempty.map (quotientMapValue θ))

noncomputable def quotientProjection {S : Signature.{s}} (F : SetAlg.{s,u} S)
    (R : F.Carrier → F.Carrier → Prop) : Hom F.algebra (quotient F R).algebra :=
  let θ := generatedValue F.algebra R
  let q := quotientMapValue θ
  HomomorphismSpec.compValue
    (HomomorphismSpec.isoHomValue (SetAlg.ofAlgebraIso (quotientAlgebraValue θ) (F.nonempty.map q))) q

def QuotientUniversalType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : SetAlgClass.{s,u} S}
    (_closed : imageClosureValue K) {F : SetAlg.{s,u} S} (_hF : K F)
    (ι : X → F.Carrier) (_free : SetAlgClass.freeOn K F.algebra ι)
    (R : F.Carrier → F.Carrier → Prop),
    let q := quotientProjection F R
    K (quotient F R) ∧ (∀ a b, R a b → q a = q b) ∧
      ∀ {A : SetAlg.{s,u} S} (_hA : K A) (v : X → A.Carrier)
        (h : Hom F.algebra A.algebra), (∀ x, h (ι x) = v x) →
        let extendsMarking := fun g : Hom (quotient F R).algebra A.algebra =>
          ∀ x, g (q (ι x)) = v x
        ((∀ a b, R a b → h a = h b) ↔ ∃! g, extendsMarking g) ∧
          ∀ g, extendsMarking g → HomomorphismSpec.compValue g q = h

def KernelPresentationType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {K : SetAlgClass.{s,u} S}
    {F A : SetAlg.{s,u} S} (_hA : K A) (ι : X → F.Carrier)
    (_free : SetAlgClass.freeOn K F.algebra ι) (v : X → A.Carrier)
    (h : Hom F.algebra A.algebra), (∀ x, h (ι x) = v x) →
    GeneratedSubuniverseSpec.generatedSubuniverseValue A.algebra (Set.range v) = Set.univ →
    Function.Surjective h ∧
      let R := (kernelValue h : F.Carrier → F.Carrier → Prop)
      ∃ e : AlgIso (quotient F R).algebra A.algebra,
        (∀ a, e (quotientProjection F R a) = h a) ∧
        (∀ x, e (quotientProjection F R (ι x)) = v x)

end UniversalAlgebra.SetPresentationSpec
