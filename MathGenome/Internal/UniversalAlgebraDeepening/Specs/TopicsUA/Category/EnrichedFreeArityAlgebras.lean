import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedMonad

/-! DC02: free enriched algebras and the category of labelled free arities. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace TopicsUA.EnrichedFreeArityAlgebrasSpec

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open EnrichedMonadSpec (MonadData AlgebraData AlgebraOperations appHom homObj proj)

universe w v u s

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C]

/-- The algebra with carrier (Pa) and action given by multiplication. -/
def freeObj (P : MonadData V C) (a : C) : AlgebraData P where
  carrier := P.functor.obj a
  action := appHom P.μ a
  unit := P.left_unit a
  assoc := (P.assoc a).symm

/-- Restriction along the monad unit, before imposing the algebra-map equation. -/
abbrev restrictHom (P : MonadData V C) (a : C) (X : AlgebraData P) :
    (P.functor.obj a ⟶[V] X.carrier) ⟶ (a ⟶[V] X.carrier) :=
  enrichedPrecomp (P.η.app a) X.carrier

/-- The carrier hom-object map which extends a family freely. -/
def extendHom (P : MonadData V C) (a : C) (X : AlgebraData P) :
    (a ⟶[V] X.carrier) ⟶ (P.functor.obj a ⟶[V] X.carrier) :=
  P.functor.map a X.carrier ≫
    enrichedPostcomp (P.functor.obj a) (ForgetEnrichment.homTo V X.action)

section Equalizers

variable [HasEqualizers V]

/-- The forgetful enriched functor for the specified algebra composition. -/
def forget (P : MonadData V C) (ops : AlgebraOperations P) :
    @EnrichedFunctor V _ _ (AlgebraData P) ops.enrichment C _ := by
  letI := ops.enrichment
  exact
    { obj := AlgebraData.carrier
      map := proj
      map_id := ops.identity_proj
      map_comp := ops.compose_proj }

/-- The free enriched functor has the stated object map and applies (P) on carrier homs. -/
structure FreeFunctorData (P : MonadData V C) (ops : AlgebraOperations P) where
  map (a b : C) : (a ⟶[V] b) ⟶ homObj (freeObj P a) (freeObj P b)
  map_proj (a b : C) : map a b ≫ proj _ _ = P.functor.map a b
  map_id (a : C) : eId V a ≫ map a a = ops.identity (freeObj P a)
  map_comp (a b c : C) : eComp V a b c ≫ map a c =
    (map a b ⊗ₘ map b c) ≫ ops.compose (freeObj P a) (freeObj P b) (freeObj P c)

/-- The chosen object and hom-object maps interpreted as an enriched functor. -/
def FreeFunctorData.toFunctor {P : MonadData V C} {ops : AlgebraOperations P}
    (F : FreeFunctorData P ops) : @EnrichedFunctor V _ _ C _ (AlgebraData P) ops.enrichment := by
  letI := ops.enrichment
  exact { obj := freeObj P, map := F.map, map_id := F.map_id, map_comp := F.map_comp }

/-- The inverse pair is enriched natural in both variables and uses the specified formulas. -/
def FreeAdjunction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] (P : MonadData V C) (ops : AlgebraOperations P),
    letI := ops.enrichment
    ∃ (F : FreeFunctorData P ops) (adj : EnrichedAdjunctionSpec.HomIsoData F.toFunctor (forget P ops)),
      (∀ a X, (adj.homIso a X).hom = proj (freeObj P a) X ≫ restrictHom P a X) ∧
      (∀ a X, (adj.homIso a X).inv ≫ proj (freeObj P a) X = extendHom P a X)

end Equalizers

/-- A separate type of labels for the free arity category, even when free objects coincide. -/
structure FreeArity (P : MonadData V C) {A : Type s} [EnrichedCategory V A]
    (i : EnrichedFunctor V A C) where
  label : A

section Arities

variable {A : Type s} [EnrichedCategory V A] (P : MonadData V C) (i : EnrichedFunctor V A C)

abbrev arityHom (a b : FreeArity P i) : V :=
  i.obj a.label ⟶[V] P.functor.obj (i.obj b.label)

abbrev arityId (a : FreeArity P i) : 𝟙_ V ⟶ arityHom P i a a :=
  P.η.app (i.obj a.label)

/-- Kleisli composition (h,kmapsto mu P(k)h) on the tensor of hom-objects. -/
def arityComp (a b c : FreeArity P i) :
    arityHom P i a b ⊗ arityHom P i b c ⟶ arityHom P i a c :=
  (i.obj a.label ⟶[V] P.functor.obj (i.obj b.label)) ◁ extendHom P (i.obj b.label) (freeObj P (i.obj c.label)) ≫
    eComp V (i.obj a.label) (P.functor.obj (i.obj b.label)) (P.functor.obj (i.obj c.label))

/-- The pure map on each hom-object of the arities. -/
def pureMap (a b : A) : (a ⟶[V] b) ⟶ arityHom P i ⟨a⟩ ⟨b⟩ :=
  i.map a b ≫ enrichedPostcomp (i.obj a) (P.η.app (i.obj b))

/-- The labelled category laws for the specified unit and composition. -/
structure ArityLaws : Prop where
  id_comp (a b : FreeArity P i) :
    (λ_ (arityHom P i a b)).inv ≫ arityId P i a ▷ _ ≫ arityComp P i a a b = 𝟙 _
  comp_id (a b : FreeArity P i) :
    (ρ_ (arityHom P i a b)).inv ≫ _ ◁ arityId P i b ≫ arityComp P i a b b = 𝟙 _
  assoc (a b c d : FreeArity P i) :
    (α_ _ _ _).inv ≫ arityComp P i a b c ▷ _ ≫ arityComp P i a c d =
      _ ◁ arityComp P i b c d ≫ arityComp P i a b d

@[instance_reducible]
def ArityLaws.enrichment (laws : ArityLaws P i) : EnrichedCategory V (FreeArity P i) where
  Hom := arityHom P i
  id := arityId P i
  comp := arityComp P i
  id_comp := laws.id_comp
  comp_id := laws.comp_id
  assoc := laws.assoc

/-- The pure functor and the fully faithful comparison to the free objects in the
algebra category. The last equation identifies pure maps with the free functor
after the comparison. -/
def FreeArityCategory : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V] [HasEqualizers V]
    {C : Type u} [EnrichedCategory V C] {A : Type s} [EnrichedCategory V A]
    (P : MonadData V C) (i : EnrichedFunctor V A C) (ops : AlgebraOperations P),
    letI := ops.enrichment
    ∃ laws : ArityLaws P i,
      letI := laws.enrichment
      ∃ (j : EnrichedFunctor V A (FreeArity P i))
        (e : EnrichedFunctor V (FreeArity P i) (AlgebraData P)),
        ∃ (j_obj : j.obj = FreeArity.mk) (e_obj : e.obj = fun a ↦ freeObj P (i.obj a.label)),
          (∀ a b, HEq (j.map a b) (pureMap P i a b)) ∧
          (∀ a b, IsIso (e.map a b)) ∧
          (∀ a b, e.map a b ≫ proj (e.obj a) (e.obj b) ≫ eqToHom (by rw [e_obj]; rfl) =
            extendHom P (i.obj a.label) (freeObj P (i.obj b.label))) ∧
          ∀ a b, j.map a b ≫ e.map (j.obj a) (j.obj b) ≫
            proj (e.obj (j.obj a)) (e.obj (j.obj b)) ≫ eqToHom (by rw [e_obj, j_obj]; rfl) =
              i.map a b ≫ P.functor.map (i.obj a) (i.obj b)

end Arities

section TypeSpecialization

attribute [local instance] categoryOfEnrichedCategoryType

/-- On specializing the enriched hom-object to Type, restriction is the hom
equivalence of the ordinary free-algebra adjunction. -/
def TypeComparison : Prop :=
  ∀ {C : Type u} [EnrichedCategory (Type v) C] (P : MonadData (Type v) C),
    ∃ (T : Monad C) (E : AlgebraData P → Monad.Algebra T),
      T.toFunctor = enrichedFunctorTypeEquivFunctor P.functor ∧
      (∀ a, HEq (T.η.app a) (P.η.app a PUnit.unit)) ∧
      (∀ a, HEq (T.μ.app a) (P.μ.app a PUnit.unit)) ∧
      (∀ X, (E X).A = X.carrier) ∧
      (∀ X, HEq (E X).a (ForgetEnrichment.homTo (Type v) X.action PUnit.unit)) ∧
      ∀ (a : C) (X : AlgebraData P),
        ∃ e : homObj (freeObj P a) X ≃ (T.free.obj a ⟶ E X),
          (∀ g, HEq (e g).f (proj (freeObj P a) X g)) ∧
          ∀ g, HEq (T.adj.homEquiv a (E X) (e g))
            (restrictHom P a X (proj (freeObj P a) X g))

end TypeSpecialization

set_option linter.checkUnivs false

def FreeObjType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] (P : MonadData V C), C → AlgebraData P

def FreeArityType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] (_P : MonadData V C)
    {A : Type s} [EnrichedCategory V A], EnrichedFunctor V A C → Type s

def expectedFreeArity : FreeArityType := @FreeArity

end TopicsUA.EnrichedFreeArityAlgebrasSpec
