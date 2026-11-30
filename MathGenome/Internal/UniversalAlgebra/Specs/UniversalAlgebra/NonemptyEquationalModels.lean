import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.EquationalFreeModelUniverses
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.IdentityModelOperators
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.Operators

universe s u x i w f t y

namespace UniversalAlgebra.NonemptyEquationalModelSpec

open CategoryTheory
set_option linter.checkUnivs false
open IdentitySemanticsSpec (contextualIdentityValue satisfiesIdentitiesValue satisfiesIdentityValue)
open IdentityRenamingSpec (identitySupportValue renameOnValue)

variable {S : Signature.{s}} {E : Set (contextualIdentityValue S)}

def ObjectType :=
  (S : Signature.{s}) → Set (contextualIdentityValue S) → Type (max s (u + 1))

def objectValue : ObjectType.{s, u} := fun S E =>
  {A : EquationalSetAlgebraSpec.objectValue.{s, u} S E // Nonempty A.val.Carrier}

def OfAlgebraType :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {A : Type u}
    (M : Algebra S A), Nonempty A → satisfiesIdentitiesValue M E → objectValue.{s, u} S E

def ofAlgebraValue : OfAlgebraType.{s, u} := fun M hA hM =>
  ⟨EquationalSetAlgebraSpec.ofAlgebraValue M hM, hA⟩

def CategoryType :=
  (S : Signature.{s}) → (E : Set (contextualIdentityValue S)) →
    Category.{u} (objectValue.{s, u} S E)

def categoryValue : CategoryType.{s, u} := fun _ _ =>
  { Hom := fun A B => Hom A.val.val.algebra B.val.val.algebra
    id := fun A => HomomorphismSpec.idValue A.val.val.algebra
    comp := fun f g => HomomorphismSpec.compValue g f
    id_comp := fun _ => DFunLike.coe_injective rfl
    comp_id := fun _ => DFunLike.coe_injective rfl
    assoc := fun _ _ _ => DFunLike.coe_injective rfl }

section

local instance (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    Category.{u} (EquationalSetAlgebraSpec.objectValue.{s, u} S E) :=
  EquationalSetAlgebraSpec.categoryValue S E

local instance (S : Signature.{s}) (E : Set (contextualIdentityValue S)) :
    Category.{u} (objectValue.{s, u} S E) :=
  categoryValue S E

def InclusionType :=
  (S : Signature.{s}) → (E : Set (contextualIdentityValue S)) →
    objectValue.{s, u} S E ⥤ EquationalSetAlgebraSpec.objectValue.{s, u} S E

def inclusionValue : InclusionType.{s, u} := fun _ _ =>
  { obj := Subtype.val
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

def InclusionFull : Prop :=
  ∀ (S : Signature.{s}) (E : Set (contextualIdentityValue S)),
    (inclusionValue.{s, u} S E).Full

def InclusionFaithful : Prop :=
  ∀ (S : Signature.{s}) (E : Set (contextualIdentityValue S)),
    (inclusionValue.{s, u} S E).Faithful

def ForgetType :=
  (S : Signature.{s}) → (E : Set (contextualIdentityValue S)) →
    objectValue.{s, u} S E ⥤ Type u

def forgetValue : ForgetType.{s, u} := fun S E =>
  inclusionValue S E ⋙ EquationalSetAlgebraSpec.forgetValue S E

end

def ModObjectsType :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)),
    objectValue.{s, u} S E ≃ {A : NonemptyAlg.{s, u} S // A ∈ IdentityModelOperatorsSpec.modValue E}

def modObjectsValue : ModObjectsType.{s, u} := fun _ =>
  { toFun := fun A => ⟨⟨A.val.val, A.property⟩, A.val.property⟩
    invFun := fun A => ⟨⟨A.val.val, A.property⟩, A.val.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

def ContextualTheoryType :=
  ∀ {S : Signature.{s}} {I : Type i} {X : I → Type x},
    (∀ j, Term S (X j)) → (∀ j, Term S (X j)) → Set (contextualIdentityValue S)

/-- Include the equations obtained by enumerating the actual variables on both sides. -/
def contextualTheoryValue : ContextualTheoryType.{s, x, i} := fun p q =>
  {eq | ∃ (j : _) (n : ℕ) (e : identitySupportValue (p j) (q j) ≃ Fin n),
    eq = ⟨n, (renameOnValue (p j) _ Set.subset_union_left e,
              renameOnValue (q j) _ Set.subset_union_right e)⟩}

def ContextualTheoryIffType : Prop :=
  ∀ {S : Signature.{s}} {I : Type i} {X : I → Type x}
    (p q : ∀ j, Term S (X j)) {A : Type u} [Nonempty A] (M : Algebra S A),
    satisfiesIdentitiesValue M (contextualTheoryValue p q) ↔
      ∀ j, satisfiesIdentityValue M (p j) (q j)

def SetModelIffType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)) {A : Type u} [Small.{w} A]
    (M : Algebra S A) (hA : Nonempty A),
    SetIdentityModelOperatorsSpec.modValue.{s, w} E (SetAlg.ofAlgebra M hA) ↔
      satisfiesIdentitiesValue M E

def FromSetModelType :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} (B : SetAlg.{s, w} S),
    SetIdentityModelOperatorsSpec.modValue E B → objectValue.{s, w} S E

def fromSetModelValue : FromSetModelType.{s, w} :=
  fun B hB => ofAlgebraValue B.algebra B.nonempty hB

def ModIsVarietyType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)),
    SetVarietyOperatorSpec.varietyValue (SetIdentityModelOperatorsSpec.modValue.{s, w} E)

def ProductSatisfiesType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {I : Type w}
    (A : I → objectValue.{s, u} S E),
    satisfiesIdentitiesValue (ProductSpec.algebraValue (fun j => (A j).val.val.algebra)) E

def QuotientSatisfiesType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} (A : objectValue.{s, u} S E)
    (θ : Congruence A.val.val.algebra),
    satisfiesIdentitiesValue (QuotientAlgebraSpec.quotientAlgebraValue θ) E

/-- A marked model with the shared cross-universe freeness criterion. -/
structure FreeData (S : Signature.{s}) (E : Set (contextualIdentityValue S)) (X : Type x) where
  model : objectValue.{s, f} S E
  generator : X → model.val.val.Carrier
  isFree : EquationalFreeModelUniversesSpec.isNonemptyFreeValue E model.val.val.algebra generator

def FreeModelType :=
  (S : Signature.{s}) → Set (contextualIdentityValue S) → Type x → Type (max s (f + 1) x)

def freeModelValue : FreeModelType.{s, x, f} := fun S E X => FreeData.{s, x, f} S E X

def FreeExtensionType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x}
    (F : freeModelValue.{s, x, f} S E X) (A : objectValue.{s, t} S E)
    (v : X → A.val.val.Carrier),
    ∃! h : Hom F.model.val.val.algebra A.val.val.algebra, ∀ j, h (F.generator j) = v j

open EquationalFreeModelUniversesSpec (algebraValue mkValue generatorValue isNonemptyFreeValue)

def RelativeFreeType : Prop :=
  ∀ {S : Signature.{s}} (E : Set (contextualIdentityValue S)) (X : Type x),
    Nonempty (Term S X) → isNonemptyFreeValue E (algebraValue S E X) (generatorValue S E X)

def RelativeExtensionType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x}
    (_ : Nonempty (Term S X)) (A : objectValue.{s, t} S E) (v : X → A.val.val.Carrier),
    ∃! h : Hom (algebraValue S E X) A.val.val.algebra,
      (∀ j, h (generatorValue S E X j) = v j) ∧
      ∀ p : Term S X, h (mkValue S E X p) = TermSyntaxSpec.evalValue A.val.val.algebra v p

def RelativeExtensionSurjectiveType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x}
    (_ : Nonempty (Term S X)) (A : objectValue.{s, t} S E) (v : X → A.val.val.Carrier)
    (h : Hom (algebraValue S E X) A.val.val.algebra),
    (∀ j, h (generatorValue S E X j) = v j) →
    GeneratedSubuniverseSpec.generatedSubuniverseValue A.val.val.algebra (Set.range v) =
      Set.univ → Function.Surjective h

def PresentationCongruenceType :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x}
    (F : freeModelValue.{s, x, f} S E X),
    Set (F.model.val.val.Carrier × F.model.val.val.Carrier) → Congruence F.model.val.val.algebra

def presentationCongruenceValue : PresentationCongruenceType.{s, x, f} := fun F R =>
  GeneratedCongruencesSpec.generatedValue F.model.val.val.algebra (fun a b => (a, b) ∈ R)

def PresentsType :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x}
    (F : freeModelValue.{s, x, f} S E X),
    Set (F.model.val.val.Carrier × F.model.val.val.Carrier) →
    (A : objectValue.{s, u} S E) → (X → A.val.val.Carrier) → Prop

/-- The quotient is identified with the target by an isomorphism respecting the marking. -/
def presentsValue : PresentsType.{s, u, x, f} := fun F R A v =>
  ∃ e : AlgIso (QuotientAlgebraSpec.quotientAlgebraValue (presentationCongruenceValue F R))
      A.val.val.algebra,
    ∀ j, e (QuotientAlgebraSpec.quotientMapValue (presentationCongruenceValue F R)
      (F.generator j)) = v j

def HasFinitePresentationType :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}, objectValue.{s, u} S E → Prop

/-- Finite names are enumerated by Fin n. The free carrier can be chosen at
the level of the signature, also when the names are empty. -/
def hasFinitePresentationValue : HasFinitePresentationType.{s, u} := fun {S} {E} A =>
  ∃ (n : ℕ) (F : freeModelValue.{s, 0, s} S E (Fin n))
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)),
    R.Finite ∧ ∃ v, presentsValue F R A v

def PresentationTransportType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x} {Y : Type y}
    (F : freeModelValue.{s, x, f} S E X) (G : freeModelValue.{s, y, t} S E Y)
    (e : X ≃ Y) (j : AlgIso F.model.val.val.algebra G.model.val.val.algebra),
    (∀ z, j (F.generator z) = G.generator (e z)) →
    ∀ (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier))
      (A : objectValue.{s, u} S E) (v : X → A.val.val.Carrier),
      presentsValue F R A v →
        presentsValue G ((fun p => (j p.1, j p.2)) '' R) A (v ∘ e.symm)

def SourceFinitePresentationType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} {X : Type x}
    (F : freeModelValue.{s, x, f} S E X)
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier))
    (A : objectValue.{s, u} S E) (v : X → A.val.val.Carrier),
    Finite X → R.Finite → presentsValue F R A v → hasFinitePresentationValue A

def FinitePresentationIffType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} (A : objectValue.{s, u} S E),
    hasFinitePresentationValue A ↔
      ∃ (X : Type x) (F : freeModelValue.{s, x, max s f} S E X)
        (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)),
        Finite X ∧ R.Finite ∧ ∃ v, presentsValue F R A v

def FinitePresentationIsoType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)}
    {A : objectValue.{s, u} S E} {B : objectValue.{s, t} S E},
    AlgIso A.val.val.algebra B.val.val.algebra →
      (hasFinitePresentationValue A ↔ hasFinitePresentationValue B)

def LiftType :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)},
    objectValue.{s, u} S E → objectValue.{s, max u t} S E

def liftValue : LiftType.{s, u, t} := fun A =>
  ofAlgebraValue (A := ULift.{t} A.val.val.Carrier)
    ⟨fun σ a => ULift.up (A.val.val.algebra.op σ (fun i => (a i).down))⟩
    (A.property.map ULift.up) (fun eq he v =>
      by
        have heval (p : Term _ (Fin eq.1)) :
            TermSyntaxSpec.evalValue
                ⟨fun σ a => ULift.up (A.val.val.algebra.op σ (fun i => (a i).down))⟩ v p =
              ULift.up (TermSyntaxSpec.evalValue A.val.val.algebra (ULift.down ∘ v) p) := by
          induction p with
          | var j => cases v j; rfl
          | app σ a ih =>
              change ULift.up (A.val.val.algebra.op σ
                (fun i => (TermSyntaxSpec.evalValue _ v (a i)).down)) = _
              simp only [ih]
              rfl
        rw [heval, heval, A.val.property eq he])

def LiftFinitePresentationType : Prop :=
  ∀ {S : Signature.{s}} {E : Set (contextualIdentityValue S)} (A : objectValue.{s, u} S E),
    hasFinitePresentationValue (liftValue.{s, u, t} A) ↔ hasFinitePresentationValue A

def ExistsFreeOnEmptyWithoutNullaryType : Prop :=
  let S : Signature.{s} := ⟨PEmpty, PEmpty.elim⟩
  let E : Set (contextualIdentityValue S) := {⟨2, (Term.var 0, Term.var 1)⟩}
  (∀ σ : S.Symbol, 0 < S.arity σ) ∧ Nonempty (freeModelValue.{s, 0, s} S E (Fin 0))

end UniversalAlgebra.NonemptyEquationalModelSpec
