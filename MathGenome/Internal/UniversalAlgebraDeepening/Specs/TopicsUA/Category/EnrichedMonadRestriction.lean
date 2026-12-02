import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedMonad

/-! Restriction of enriched monads to invariant full images. -/

noncomputable section

namespace TopicsUA.EnrichedMonadRestrictionSpec

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open EnrichedMonadSpec (MonadData HomData AlgebraData appHom AlgebraOperations proj)

universe w v u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]

local notation "⟪" X "⟫" => ForgetEnrichment.of V X

/-- Membership in the replete essential image, in the category of unit-shaped arrows. -/
def InImage (N : EnrichedFunctor V C D) (Y : D) : Prop :=
  ∃ X : C, Nonempty (⟪N.obj X⟫ ≅ ⟪Y⟫)

/-- Stability of the essential image under the monad endofunctor. -/
def Stable (N : EnrichedFunctor V C D) (S : MonadData V D) : Prop :=
  ∀ Y : D, InImage N Y → InImage N (S.functor.obj Y)

/-- A restriction, with the strict enriched comparison and its monad equations. -/
structure Lift (N : EnrichedFunctor V C D) (S : MonadData V D) where
  monad : MonadData V C
  comparison : StrictNatIso (monad.functor.comp V N) (N.comp V S.functor)
  unit (X : C) :
    N.forget.map (appHom monad.η X) ≫ appHom comparison.hom X = appHom S.η (N.obj X)
  mul (X : C) :
    N.forget.map (appHom monad.μ X) ≫ appHom comparison.hom X =
      appHom comparison.hom (monad.functor.obj X) ≫
        S.functor.forget.map (appHom comparison.hom X) ≫ appHom S.μ (N.obj X)

/-- The enriched algebra objects with carriers in the given essential image. -/
def AlgebraImage (N : EnrichedFunctor V C D) (S : MonadData V D) :=
  {Y : AlgebraData S // InImage N Y.carrier}

/-- The full enriched structure on a subtype of objects. -/
@[instance_reducible]
def fullSubtypeEnrichment {A : Type*} [EnrichedCategory V A] (p : A → Prop) :
    EnrichedCategory V (Subtype p) where
  Hom X Y := X.val ⟶[V] Y.val
  id X := eId V X.val
  comp X Y Z := eComp V X.val Y.val Z.val
  id_comp X Y := EnrichedCategory.id_comp X.val Y.val
  comp_id X Y := EnrichedCategory.comp_id X.val Y.val
  assoc W X Y Z := EnrichedCategory.assoc W.val X.val Y.val Z.val

/-- Every enriched monad stabilizing the image admits a restriction. -/
def Restriction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    (N : EnrichedFunctor V C D) (S : MonadData V D),
    EnrichedBasicsSpec.fullyFaithful N → Stable N S → Nonempty (Lift N S)

/-- The enriched equivalence to the full subcategory of algebras in the image.
Its forward functor lies over N and acts by transporting the algebra action
and lifting the carrier hom-object maps to the algebra equalizers. -/
def AlgebraComparison : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    {N : EnrichedFunctor V C D} {S : MonadData V D} (L : Lift N S),
    EnrichedBasicsSpec.fullyFaithful N →
    ∀ (opsP : AlgebraOperations L.monad) (opsS : AlgebraOperations S),
    letI := opsP.enrichment
    letI := opsS.enrichment
    letI : EnrichedCategory V (AlgebraImage N S) :=
      fullSubtypeEnrichment (fun Y : AlgebraData S ↦ InImage N Y.carrier)
    ∃ e : EnrichedEquivalence V (AlgebraData L.monad) (AlgebraImage N S),
      ∃ carrier_eq : ∀ X, (e.functor.obj X).val.carrier = N.obj X.carrier,
        (∀ X, HEq (e.functor.obj X).val.action
          (appHom L.comparison.inv X.carrier ≫ N.forget.map X.action)) ∧
        ∀ X Y, e.functor.map X Y ≫ proj (e.functor.obj X).val (e.functor.obj Y).val ≫
          eqToHom (by rw [carrier_eq, carrier_eq]) = proj X Y ≫ N.map X.carrier Y.carrier

/-- A lifted monad map is the one that commutes with the chosen comparisons. -/
def IsInduced {N : EnrichedFunctor V C D} {S T : MonadData V D}
    (L : Lift N S) (M : Lift N T) (p : HomData S T) (q : HomData L.monad M.monad) : Prop :=
  ∀ X : C, N.forget.map (appHom q.toStrictNatTrans X) ≫ appHom M.comparison.hom X =
    appHom L.comparison.hom X ≫ appHom p.toStrictNatTrans (N.obj X)

/-- A monad map between invariant monads induces a unique map between any
chosen restrictions. -/
def InducedMap : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    {N : EnrichedFunctor V C D} {S T : MonadData V D}
    (L : Lift N S) (M : Lift N T) (p : HomData S T),
    EnrichedBasicsSpec.fullyFaithful N → ∃! q, IsInduced L M p q

end TopicsUA.EnrichedMonadRestrictionSpec
