import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics

universe s u

namespace UniversalAlgebra.EquationalSetAlgebraSpec

open CategoryTheory

set_option linter.checkUnivs false

def ObjectType :=
  (S : Signature.{s}) → Set (IdentitySemanticsSpec.contextualIdentityValue S) →
    Type (max s (u + 1))

def objectValue : ObjectType.{s, u} := fun S E =>
  {A : Alg.{s, u} S // IdentitySemanticsSpec.satisfiesIdentitiesValue A.algebra E}

def OfAlgebraType :=
  ∀ {S : Signature.{s}} {E : Set (IdentitySemanticsSpec.contextualIdentityValue S)}
    {X : Type u} (M : Algebra S X),
    IdentitySemanticsSpec.satisfiesIdentitiesValue M E → objectValue.{s, u} S E

def ofAlgebraValue : OfAlgebraType.{s, u} := fun M h =>
  ⟨{ Carrier := _, algebra := M }, h⟩

def CategoryType :=
  (S : Signature.{s}) → (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)) →
    Category.{u} (objectValue.{s, u} S E)

def categoryValue : CategoryType.{s, u} := fun _ _ =>
  { Hom := fun A B => Hom A.val.algebra B.val.algebra
    id := fun A => HomomorphismSpec.idValue A.val.algebra
    comp := fun f g => HomomorphismSpec.compValue g f
    id_comp := fun _ => DFunLike.coe_injective rfl
    comp_id := fun _ => DFunLike.coe_injective rfl
    assoc := fun _ _ _ => DFunLike.coe_injective rfl }

section

local instance (S : Signature.{s}) : Category.{u} (Alg.{s, u} S) :=
  HomomorphismSpec.categoryValue S

local instance (S : Signature.{s}) (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)) :
    Category.{u} (objectValue.{s, u} S E) :=
  categoryValue S E

def InclusionType :=
  (S : Signature.{s}) → (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)) →
    objectValue.{s, u} S E ⥤ Alg.{s, u} S

def inclusionValue : InclusionType.{s, u} := fun _ _ =>
  { obj := Subtype.val
    map := fun f => f
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

def InclusionFull : Prop :=
  ∀ (S : Signature.{s}) (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)),
    (inclusionValue.{s, u} S E).Full

def InclusionFaithful : Prop :=
  ∀ (S : Signature.{s}) (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)),
    (inclusionValue.{s, u} S E).Faithful

def ForgetType :=
  (S : Signature.{s}) → (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)) →
    objectValue.{s, u} S E ⥤ Type u

def forgetValue : ForgetType.{s, u} := fun _ _ =>
  { obj := fun A => A.val.Carrier
    map := fun f => TypeCat.ofHom f.toFun
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

def ForgetFaithful : Prop :=
  ∀ (S : Signature.{s}) (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)),
    (forgetValue.{s, u} S E).Faithful

def ForgetReflectsIsomorphisms : Prop :=
  ∀ (S : Signature.{s}) (E : Set (IdentitySemanticsSpec.contextualIdentityValue S)),
    (forgetValue.{s, u} S E).ReflectsIsomorphisms

end

def EmptyCarrierIff : Prop :=
  ∀ {S : Signature.{s}} (E : Set (IdentitySemanticsSpec.contextualIdentityValue S))
    (X : Type u) [IsEmpty X],
    (∃ A : objectValue.{s, u} S E, A.val.Carrier = X) ↔ ∀ σ : S.Symbol, 0 < S.arity σ

end UniversalAlgebra.EquationalSetAlgebraSpec
