import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedAdjunction
import Mathlib.CategoryTheory.Monad.Algebra

/-! Enriched monads, their algebra hom-objects, and the comparison interfaces. -/

noncomputable section

namespace TopicsUA.EnrichedMonadSpec

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory

universe w v u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]

/-- The component of a strict transformation as an arrow of the underlying category. -/
abbrev appHom {F G : EnrichedFunctor V C D} (a : StrictNatTrans F G) (X : C) :
    ForgetEnrichment.of V (F.obj X) ⟶ ForgetEnrichment.of V (G.obj X) :=
  ForgetEnrichment.homOf V (a.app X)

/-- An enriched endofunctor with strict unit and multiplication and the monad equations. -/
structure MonadData (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u) [EnrichedCategory V C] where
  functor : EnrichedFunctor V C C
  η : StrictNatTrans (EnrichedFunctor.id V C) functor
  μ : StrictNatTrans (functor.comp V functor) functor
  left_unit (X : C) :
    appHom η (functor.obj X) ≫ appHom μ X = 𝟙 (ForgetEnrichment.of V (functor.obj X))
  right_unit (X : C) :
    functor.forget.map (appHom η X) ≫ appHom μ X = 𝟙 (ForgetEnrichment.of V (functor.obj X))
  assoc (X : C) : functor.forget.map (appHom μ X) ≫ appHom μ X =
    appHom μ (functor.obj X) ≫ appHom μ X

/-- An enriched monad map preserves the unit and multiplication componentwise. -/
@[ext]
structure HomData (P Q : MonadData V C) where
  toStrictNatTrans : StrictNatTrans P.functor Q.functor
  unit (X : C) : appHom P.η X ≫ appHom toStrictNatTrans X = appHom Q.η X
  mul (X : C) : appHom P.μ X ≫ appHom toStrictNatTrans X =
    P.functor.forget.map (appHom toStrictNatTrans X) ≫
      appHom toStrictNatTrans (Q.functor.obj X) ≫ appHom Q.μ X

/-- An Eilenberg–Moore algebra uses a unit-shaped action and the two algebra equations. -/
structure AlgebraData (P : MonadData V C) where
  carrier : C
  action : ForgetEnrichment.of V (P.functor.obj carrier) ⟶ ForgetEnrichment.of V carrier
  unit : appHom P.η carrier ≫ action = 𝟙 (ForgetEnrichment.of V carrier)
  assoc : appHom P.μ carrier ≫ action = P.functor.forget.map action ≫ action

variable {P Q : MonadData V C}

/-- The equation on the carrier arrow of an ordinary algebra map. -/
def IsAlgebraHom (X Y : AlgebraData P)
    (f : ForgetEnrichment.of V X.carrier ⟶ ForgetEnrichment.of V Y.carrier) : Prop :=
  X.action ≫ f = P.functor.forget.map f ≫ Y.action

abbrev precomposeAction (X Y : AlgebraData P) :
    (X.carrier ⟶[V] Y.carrier) ⟶ (P.functor.obj X.carrier ⟶[V] Y.carrier) :=
  enrichedPrecomp (ForgetEnrichment.homTo V X.action) Y.carrier

def postcomposeAction (X Y : AlgebraData P) :
    (X.carrier ⟶[V] Y.carrier) ⟶ (P.functor.obj X.carrier ⟶[V] Y.carrier) :=
  P.functor.map X.carrier Y.carrier ≫
    enrichedPostcomp (P.functor.obj X.carrier) (ForgetEnrichment.homTo V Y.action)

section Enrichment

variable [HasEqualizers V]

abbrev homObj (X Y : AlgebraData P) : V :=
  equalizer (precomposeAction X Y) (postcomposeAction X Y)

abbrev proj (X Y : AlgebraData P) : homObj X Y ⟶ (X.carrier ⟶[V] Y.carrier) :=
  equalizer.ι _ _

/-- The enriched category operations on the specified equalizers, with their formulas
after the inclusions into the carrier hom-objects. -/
structure AlgebraOperations (P : MonadData V C) where
  identity (X : AlgebraData P) : 𝟙_ V ⟶ homObj X X
  compose (X Y Z : AlgebraData P) : homObj X Y ⊗ homObj Y Z ⟶ homObj X Z
  identity_proj (X : AlgebraData P) : identity X ≫ proj X X = eId V X.carrier
  compose_proj (X Y Z : AlgebraData P) :
    compose X Y Z ≫ proj X Z = (proj X Y ⊗ₘ proj Y Z) ≫ eComp V _ _ _
  id_comp (X Y : AlgebraData P) :
    (λ_ (homObj X Y)).inv ≫ identity X ▷ homObj X Y ≫ compose X X Y = 𝟙 _
  comp_id (X Y : AlgebraData P) :
    (ρ_ (homObj X Y)).inv ≫ homObj X Y ◁ identity Y ≫ compose X Y Y = 𝟙 _
  assoc (W X Y Z : AlgebraData P) :
    (α_ _ _ _).inv ≫ compose W X Y ▷ homObj Y Z ≫ compose W Y Z =
      homObj W X ◁ compose X Y Z ≫ compose W X Z

/-- Read the pointwise data as an enriched category. -/
@[instance_reducible]
def AlgebraOperations.enrichment (ops : AlgebraOperations P) :
    EnrichedCategory V (AlgebraData P) where
  Hom := homObj
  id := ops.identity
  comp := ops.compose
  id_comp := ops.id_comp
  comp_id := ops.comp_id
  assoc := ops.assoc

end Enrichment

set_option linter.checkUnivs false

def MonadType : Type _ :=
  ∀ (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u) [EnrichedCategory V C], Type (max w u)

def expectedMonad : MonadType := MonadData

def HomType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C], MonadData V C → MonadData V C → Type (max w u)

def expectedHom : HomType := @HomData

def AlgebraType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C], MonadData V C → Type (max w u)

def expectedAlgebra : AlgebraType := @AlgebraData

def HomObjectType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {P : MonadData V C} [HasEqualizers V],
    AlgebraData P → AlgebraData P → V

def expectedHomObject : HomObjectType := @homObj

def ProjectionType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {P : MonadData V C} [HasEqualizers V] (X Y : AlgebraData P),
    homObj X Y ⟶ (X.carrier ⟶[V] Y.carrier)

def expectedProjection : ProjectionType := @proj

/-- The monad-morphism category has the prescribed transformation identities
and vertical composition. -/
def MonadCategory : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] {C : Type u} [EnrichedCategory V C],
    ∃ (cat : Category.{max u w} (MonadData V C))
      (e : ∀ P Q, @Quiver.Hom _ cat.toQuiver P Q ≃ HomData P Q),
      (∀ P, (e P P (@CategoryStruct.id _ cat.toCategoryStruct P)).toStrictNatTrans =
        EnrichedBasicsSpec.id P.functor) ∧
      ∀ P Q R (f : @Quiver.Hom _ cat.toQuiver P Q) (g : @Quiver.Hom _ cat.toQuiver Q R),
        (e P R (@CategoryStruct.comp _ cat.toCategoryStruct P Q R f g)).toStrictNatTrans =
          EnrichedBasicsSpec.comp (e P Q f).toStrictNatTrans (e Q R g).toStrictNatTrans

/-- The equalizer universally represents compatible arrows with arbitrary parameter. -/
def HomRepresentation : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] {P : MonadData V C} (X Y : AlgebraData P)
    (Z : V) (f : Z ⟶ X.carrier ⟶[V] Y.carrier),
    f ≫ precomposeAction X Y = f ≫ postcomposeAction X Y ↔
      ∃! h : Z ⟶ homObj X Y, h ≫ proj X Y = f

/-- The equalizer carries the enriched algebra category. -/
def AlgebraEnrichment : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] (P : MonadData V C),
    Nonempty (AlgebraOperations P)

/-- A unit-shaped map into the equalizer is exactly an ordinary algebra arrow. -/
def UnderlyingArrows : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] {P : MonadData V C} (X Y : AlgebraData P)
    (f : (ForgetEnrichment.of V (X.carrier)) ⟶ (ForgetEnrichment.of V (Y.carrier))),
    IsAlgebraHom X Y f ↔ ∃! h : 𝟙_ V ⟶ homObj X Y, h ≫ proj X Y = ForgetEnrichment.homTo V f

/-- The ordinary category underlying the enrichment is the category of algebras
for the underlying monad, via projection on each algebra arrow. -/
def UnderlyingCategory : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] (P : MonadData V C),
    ∃ ops : AlgebraOperations P,
      letI := ops.enrichment
      ∃ (T : Monad (ForgetEnrichment V C))
        (e : ForgetEnrichment V (AlgebraData P) ≌ Monad.Algebra T),
        T.toFunctor = P.functor.forget ∧
        (∀ X : C, HEq (T.η.app (ForgetEnrichment.of V X)) (appHom P.η X)) ∧
        (∀ X : C, HEq (T.μ.app (ForgetEnrichment.of V X)) (appHom P.μ X)) ∧
        (∀ X : AlgebraData P, (e.functor.obj (ForgetEnrichment.of V X)).A =
          ForgetEnrichment.of V X.carrier) ∧
        (∀ X : AlgebraData P, HEq (e.functor.obj (ForgetEnrichment.of V X)).a X.action) ∧
        ∀ (X Y : AlgebraData P) (f : ForgetEnrichment.of V X ⟶ ForgetEnrichment.of V Y),
          HEq (e.functor.map f).f (ForgetEnrichment.homOf V
            (ForgetEnrichment.homTo V f ≫ proj X Y))

/-- The algebra forgetful functor acts by the equalizer projections. -/
def Forgetful : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] {P : MonadData V C} (ops : AlgebraOperations P),
    letI := ops.enrichment
    ∃ F : EnrichedFunctor V (AlgebraData P) C,
      ∃ obj_eq : F.obj = AlgebraData.carrier,
        ∀ X Y, F.map X Y ≫ eqToHom (by rw [obj_eq]) = proj X Y

/-- Restriction of algebra along a monad map composes the action with its component,
and leaves the underlying carrier maps equal after the inclusions. -/
def Restriction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] {P Q : MonadData V C} (p : HomData P Q)
    (opsP : AlgebraOperations P) (opsQ : AlgebraOperations Q),
    letI := opsP.enrichment
    letI := opsQ.enrichment
    ∃ F : EnrichedFunctor V (AlgebraData Q) (AlgebraData P),
      ∃ carrier_eq : ∀ X, (F.obj X).carrier = X.carrier,
        (∀ X, HEq (F.obj X).action (appHom p.toStrictNatTrans X.carrier ≫ X.action)) ∧
        ∀ X Y, F.map X Y ≫ proj (F.obj X) (F.obj Y) ≫
          eqToHom (by rw [carrier_eq, carrier_eq]) = proj X Y

/-- The monad induced by an enriched adjunction has unit η and multiplication GεF. -/
def FromAdjunction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (a : EnrichedAdjunctionSpec.HomIsoData F G),
    ∃ (b : EnrichedAdjunctionSpec.UnitCounitData F G) (P : MonadData V C),
      (∀ X, b.unit.app X = eId V (F.obj X) ≫ (a.homIso X (F.obj X)).hom) ∧
      (∀ Y, b.counit.app Y = eId V (G.obj Y) ≫ (a.homIso (G.obj Y) Y).inv) ∧
      P.functor = F.comp V G ∧ HEq P.η b.unit ∧
      ∀ X, HEq (P.μ.app X)
        (b.counit.app (F.obj X) ≫ G.map (F.obj (G.obj (F.obj X))) (F.obj X))

section TypeSpecialization

attribute [local instance] categoryOfEnrichedCategoryType

/-- For a Type-enriched monad, ordinary unit and multiplication are evaluation
of the strict components at the single element of the tensor unit. -/
def TypeSpecialization : Prop :=
  ∀ {C : Type u} [EnrichedCategory (Type v) C] (P : MonadData (Type v) C),
    ∃ T : Monad C,
      T.toFunctor = enrichedFunctorTypeEquivFunctor P.functor ∧
      (∀ X, HEq (T.η.app X) (P.η.app X PUnit.unit)) ∧
      ∀ X, HEq (T.μ.app X) (P.μ.app X PUnit.unit)

end TypeSpecialization

end TopicsUA.EnrichedMonadSpec
