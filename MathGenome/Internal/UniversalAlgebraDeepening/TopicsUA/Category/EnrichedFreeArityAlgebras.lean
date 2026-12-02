import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedFreeArityAlgebras
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad
import Batteries.Tactic.OpenPrivate

/-! Free enriched algebras and the Kleisli category on labelled arities. -/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits MonoidalCategory
open EnrichedMonadSpec (appHom AlgebraOperations precomposeAction postcomposeAction)
open EnrichedAlgebra (homObj π)
open EnrichedFreeArityAlgebrasSpec (restrictHom extendHom FreeFunctorData)

universe w v u s

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C]

local notation "⟪" x "⟫₀" => ForgetEnrichment.of V x

open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private whisker_middle comp_precomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
open private point_precomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad
open private comp_three from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

namespace EnrichedMonad

/-- The free algebra on an object, with the monad multiplication as action. -/
abbrev freeObj (P : EnrichedMonad V C) (a : C) : EnrichedAlgebra P :=
  EnrichedFreeArityAlgebrasSpec.freeObj P a

variable (P : EnrichedMonad V C)

private theorem extend_condition (a : C) (X : EnrichedAlgebra P) :
    extendHom P a X ≫ precomposeAction (freeObj P a) X =
      extendHom P a X ≫ postcomposeAction (freeObj P a) X := by
  let F := P.functor
  change (F.map a X.carrier ≫ eHomWhiskerLeft V ⟪F.obj a⟫₀ X.action) ≫
      eHomWhiskerRight V (appHom P.μ a) ⟪X.carrier⟫₀ =
    (F.map a X.carrier ≫ eHomWhiskerLeft V ⟪F.obj a⟫₀ X.action) ≫
      F.map (F.obj a) X.carrier ≫ eHomWhiskerLeft V ⟪F.obj (F.obj a)⟫₀ X.action
  have h := P.μ.naturality_hom a X.carrier
  change (F.map a X.carrier ≫ F.map (F.obj a) (F.obj X.carrier)) ≫
      eHomWhiskerLeft V ⟪F.obj (F.obj a)⟫₀ (appHom P.μ X.carrier) =
    F.map a X.carrier ≫ eHomWhiskerRight V (appHom P.μ a) ⟪F.obj X.carrier⟫₀ at h
  rw [Category.assoc, eHom_whisker_exchange]
  change F.map a X.carrier ≫ eHomWhiskerRight V (appHom P.μ a) ⟪F.obj X.carrier⟫₀ ≫
    eHomWhiskerLeft V ⟪F.obj (F.obj a)⟫₀ X.action = _
  rw [← reassoc_of% h]
  simp only [Category.assoc]
  rw [← eHomWhiskerLeft_comp, X.assoc, eHomWhiskerLeft_comp]
  have hk := map_postcomp F (F.obj a) (ForgetEnrichment.homTo V X.action)
  change eHomWhiskerLeft V ⟪F.obj a⟫₀ X.action ≫ F.map (F.obj a) X.carrier =
    F.map (F.obj a) (F.obj X.carrier) ≫
      eHomWhiskerLeft V ⟪F.obj (F.obj a)⟫₀ (F.forget.map X.action) at hk
  rw [← reassoc_of% hk]

private theorem extend_restrict (a : C) (X : EnrichedAlgebra P) :
    extendHom P a X ≫ restrictHom P a X = 𝟙 _ := by
  let F := P.functor
  change (F.map a X.carrier ≫ eHomWhiskerLeft V ⟪F.obj a⟫₀ X.action) ≫
    eHomWhiskerRight V (appHom P.η a) ⟪X.carrier⟫₀ = _
  have h := P.η.naturality_hom a X.carrier
  change 𝟙 (a ⟶[V] X.carrier) ≫ eHomWhiskerLeft V ⟪a⟫₀ (appHom P.η X.carrier) =
    F.map a X.carrier ≫ eHomWhiskerRight V (appHom P.η a) ⟪F.obj X.carrier⟫₀ at h
  rw [Category.id_comp] at h
  rw [Category.assoc, eHom_whisker_exchange]
  change F.map a X.carrier ≫ eHomWhiskerRight V (appHom P.η a) ⟪F.obj X.carrier⟫₀ ≫
    eHomWhiskerLeft V ⟪a⟫₀ X.action = _
  rw [← reassoc_of% h, ← eHomWhiskerLeft_comp, X.unit]
  exact eHomWhiskerLeft_id V ⟪a⟫₀ ⟪X.carrier⟫₀

section Equalizers

variable [HasEqualizers V]

private theorem restrict_extend (a : C) (X : EnrichedAlgebra P) :
    π (freeObj P a) X ≫ restrictHom P a X ≫ extendHom P a X = π (freeObj P a) X := by
  let F := P.functor
  change π (freeObj P a) X ≫
    eHomWhiskerRight V (appHom P.η a) ⟪X.carrier⟫₀ ≫ F.map a X.carrier ≫
    eHomWhiskerLeft V ⟪F.obj a⟫₀ X.action = _
  have h := map_precomp F (P.η.app a) X.carrier
  change eHomWhiskerRight V (appHom P.η a) ⟪X.carrier⟫₀ ≫ F.map a X.carrier =
    F.map (F.obj a) X.carrier ≫
      eHomWhiskerRight V (F.forget.map (appHom P.η a)) ⟪F.obj X.carrier⟫₀ at h
  have hc := EnrichedAlgebra.condition (freeObj P a) X
  change π (freeObj P a) X ≫ eHomWhiskerRight V (appHom P.μ a) ⟪X.carrier⟫₀ =
    π (freeObj P a) X ≫ F.map (F.obj a) X.carrier ≫
      eHomWhiskerLeft V ⟪F.obj (F.obj a)⟫₀ X.action at hc
  let f : ⟪F.obj a⟫₀ ⟶ ⟪F.obj (F.obj a)⟫₀ := F.forget.map (appHom P.η a)
  rw [reassoc_of% h]
  change π (freeObj P a) X ≫ F.map (F.obj a) X.carrier ≫
    eHomWhiskerRight V f ⟪F.obj X.carrier⟫₀ ≫ eHomWhiskerLeft V ⟪F.obj a⟫₀ X.action = _
  rw [← eHom_whisker_exchange V f X.action, ← reassoc_of% hc, ← eHomWhiskerRight_comp]
  have hf : f ≫ appHom P.μ a = 𝟙 ⟪F.obj a⟫₀ := P.right_unit a
  rw [hf, eHomWhiskerRight_id V ⟪F.obj a⟫₀ ⟪X.carrier⟫₀]
  exact Category.comp_id _

/-- Restriction along the unit is inverted by freely extending to an algebra map. -/
def freeHomIso (a : C) (X : EnrichedAlgebra P) :
    homObj (freeObj P a) X ≅ (a ⟶[V] X.carrier) where
  hom := π (freeObj P a) X ≫ restrictHom P a X
  inv := EnrichedAlgebra.lift (extendHom P a X) (extend_condition P a X)
  hom_inv_id := EnrichedAlgebra.hom_ext (by
    simp only [Category.assoc, EnrichedAlgebra.lift_π, Category.id_comp]
    exact restrict_extend P a X)
  inv_hom_id := by
    rw [EnrichedAlgebra.lift_π_assoc, extend_restrict P]

@[reassoc (attr := simp)]
theorem freeHomIso_inv_π (a : C) (X : EnrichedAlgebra P) :
    (freeHomIso P a X).inv ≫ π (freeObj P a) X = extendHom P a X :=
  EnrichedAlgebra.lift_π _ _

omit [HasEqualizers V] in
private theorem free_map_condition (a b : C) :
    P.functor.map a b ≫ precomposeAction (freeObj P a) (freeObj P b) =
      P.functor.map a b ≫ postcomposeAction (freeObj P a) (freeObj P b) := by
  change P.functor.map a b ≫ enrichedPrecomp (P.μ.app a) (P.functor.obj b) =
    P.functor.map a b ≫ P.functor.map (P.functor.obj a) (P.functor.obj b) ≫
      enrichedPostcomp (P.functor.obj (P.functor.obj a)) (P.μ.app b)
  simpa only [EnrichedFunctor.comp, Category.assoc] using (P.μ.naturality_hom a b).symm

/-- The enriched functor of free algebras for the chosen algebra operations. -/
def freeFunctorData (ops : AlgebraOperations P) : FreeFunctorData P ops where
  map a b := EnrichedAlgebra.lift (P.functor.map a b) (free_map_condition P a b)
  map_proj _ _ := EnrichedAlgebra.lift_π _ _
  map_id a := EnrichedAlgebra.hom_ext (by
    rw [Category.assoc, EnrichedAlgebra.lift_π, ops.identity_proj]
    exact P.functor.map_id a)
  map_comp a b c := EnrichedAlgebra.hom_ext (by
    simp only [Category.assoc, EnrichedAlgebra.lift_π, ops.compose_proj,
      tensorHom_comp_tensorHom_assoc]
    exact P.functor.map_comp a b c)

omit [HasEqualizers V] in
private theorem unit_naturality (a b : C) :
    enrichedPostcomp a (P.η.app b) =
      P.functor.map a b ≫ enrichedPrecomp (P.η.app a) (P.functor.obj b) := by
  have h := P.η.naturality_hom a b
  change 𝟙 (a ⟶[V] b) ≫ enrichedPostcomp a (P.η.app b) = _ at h
  rwa [Category.id_comp] at h

/-- The free-algebra adjunction with both enriched naturality equations. -/
def freeAdjunctionWith (ops : AlgebraOperations P) :
    letI := ops.enrichment
    EnrichedAdjunction (freeFunctorData P ops).toFunctor
      (EnrichedFreeArityAlgebrasSpec.forget P ops) := by
  letI := ops.enrichment
  let F := freeFunctorData P ops
  refine { homIso := freeHomIso P, naturality_left := ?_, naturality_right := ?_ }
  · intro a b X
    change (F.map a b ▷ homObj (freeObj P b) X) ≫
      ops.compose (freeObj P a) (freeObj P b) X ≫ π (freeObj P a) X ≫ restrictHom P a X =
      (a ⟶[V] b) ◁ (π (freeObj P b) X ≫ restrictHom P b X) ≫ eComp V a b X.carrier
    simp only [← Category.assoc (ops.compose _ _ _), ops.compose_proj, Category.assoc,
      whiskerRight_comp_tensorHom_assoc, F.map_proj]
    rw [comp_precomp, tensorHom_comp_whiskerRight_assoc]
    change ( (P.functor.map a b ≫ enrichedPrecomp (P.η.app a) (P.functor.obj b)) ⊗ₘ
      π (freeObj P b) X) ≫ eComp V a (P.functor.obj b) X.carrier = _
    rw [← unit_naturality P a b, tensorHom_def'_assoc]
    let η : 𝟙_ V ⟶ b ⟶[V] P.functor.obj b := P.η.app b
    change (a ⟶[V] b) ◁ π (freeObj P b) X ≫
      (enrichedPostcomp a η ▷ (P.functor.obj b ⟶[V] X.carrier)) ≫
      eComp V a (P.functor.obj b) X.carrier = _
    rw [whisker_middle η, ← whiskerLeft_comp_assoc]
  · intro a X Y
    change ops.compose (freeObj P a) X Y ≫ π (freeObj P a) Y ≫ restrictHom P a Y =
      ((π (freeObj P a) X ≫ restrictHom P a X) ⊗ₘ π X Y) ≫ eComp V a X.carrier Y.carrier
    rw [← Category.assoc, ops.compose_proj, Category.assoc, comp_precomp,
      tensorHom_comp_whiskerRight_assoc]
    rfl

theorem freeAdjunction : EnrichedFreeArityAlgebrasSpec.FreeAdjunction := by
  intro V _ _ _ C _ P ops
  exact ⟨freeFunctorData P ops, freeAdjunctionWith P ops, fun _ _ ↦ rfl,
    freeHomIso_inv_π P⟩

/-- The free enriched functor into the algebra category. -/
def free : EnrichedFunctor V C (EnrichedAlgebra P) :=
  (freeFunctorData P (EnrichedAlgebra.operations P)).toFunctor

/-- The free enriched functor is left adjoint to the algebra forgetful functor. -/
def freeForgetAdjunction : EnrichedAdjunction (free P) (EnrichedAlgebra.forget P) :=
  freeAdjunctionWith P (EnrichedAlgebra.operations P)

end Equalizers

end EnrichedMonad

/-- The label type of the free arity category. -/
abbrev FreeArity : EnrichedFreeArityAlgebrasSpec.FreeArityType :=
  @EnrichedFreeArityAlgebrasSpec.FreeArity

namespace FreeArity

open EnrichedFreeArityAlgebrasSpec (arityHom arityId arityComp pureMap ArityLaws)

variable [HasEqualizers V] {A : Type s} [EnrichedCategory V A]
  (P : EnrichedMonad V C) (i : EnrichedFunctor V A C)

private abbrev algebra (a : FreeArity P i) : EnrichedAlgebra P :=
  EnrichedMonad.freeObj P (i.obj a.label)

/-- Restriction from the free algebra hom-object to the Kleisli hom-object. -/
def homIso (a b : FreeArity P i) : homObj (algebra P i a) (algebra P i b) ≅ arityHom P i a b :=
  EnrichedMonad.freeHomIso P (i.obj a.label) (algebra P i b)

@[reassoc]
private theorem identity_inv (ops : AlgebraOperations P) (a : FreeArity P i) :
    arityId P i a ≫ (homIso P i a a).inv = ops.identity (algebra P i a) := by
  apply (cancel_mono (homIso P i a a).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let x := i.obj a.label
  let y := P.functor.obj x
  change P.η.app x = ops.identity (algebra P i a) ≫
    π (algebra P i a) (algebra P i a) ≫ restrictHom P x (algebra P i a)
  rw [← Category.assoc, ops.identity_proj]
  change P.η.app x = eId V y ≫ enrichedPrecomp (P.η.app x) y
  let η : ⟪x⟫₀ ⟶ ⟪y⟫₀ := appHom P.η x
  have h := point_precomp η (𝟙 ⟪y⟫₀)
  rw [Category.comp_id] at h
  simpa only [ForgetEnrichment.homTo_id, ForgetEnrichment.to_of,
    ForgetEnrichment.homTo_homOf, η] using h.symm

@[reassoc]
private theorem composition_inv (ops : AlgebraOperations P) (a b c : FreeArity P i) :
    arityComp P i a b c ≫ (homIso P i a c).inv =
      ((homIso P i a b).inv ⊗ₘ (homIso P i b c).inv) ≫
        ops.compose (algebra P i a) (algebra P i b) (algebra P i c) := by
  letI := ops.enrichment
  let adj := EnrichedMonad.freeAdjunctionWith P ops
  have h := EnrichedAdjunction.inv_naturality_right adj (i.obj a.label)
    (algebra P i b) (algebra P i c)
  change ((arityHom P i a b) ◁ π (algebra P i b) (algebra P i c)) ≫
    eComp V (i.obj a.label) _ _ ≫ (homIso P i a c).inv =
      ((homIso P i a b).inv ▷ homObj (algebra P i b) (algebra P i c)) ≫
        ops.compose (algebra P i a) (algebra P i b) (algebra P i c) at h
  rw [tensorHom_def'_assoc, ← h, ← whiskerLeft_comp_assoc]
  change arityComp P i a b c ≫ (homIso P i a c).inv =
    (arityHom P i a b) ◁ ((homIso P i b c).inv ≫ π (algebra P i b) (algebra P i c)) ≫
      eComp V (i.obj a.label) _ _ ≫ (homIso P i a c).inv
  rw [show (homIso P i b c).inv ≫ π (algebra P i b) (algebra P i c) =
    extendHom P (i.obj b.label) (algebra P i c) from EnrichedMonad.freeHomIso_inv_π P _ _]
  simp only [arityComp, Category.assoc]
  rfl

/-- The labelled Kleisli operations inherit their laws from composition of algebra maps. -/
theorem laws (ops : AlgebraOperations P) : ArityLaws P i where
  id_comp a b := by
    letI := ops.enrichment
    apply (cancel_mono (homIso P i a b).inv).mp
    simp only [Category.assoc, composition_inv P i ops, whiskerRight_comp_tensorHom_assoc, identity_inv P i ops,
      leftUnitor_inv_comp_tensorHom_assoc, Category.id_comp]
    rw [ops.id_comp, Category.comp_id]
  comp_id a b := by
    letI := ops.enrichment
    apply (cancel_mono (homIso P i a b).inv).mp
    simp only [Category.assoc, composition_inv P i ops, whiskerLeft_comp_tensorHom_assoc, identity_inv P i ops,
      rightUnitor_inv_comp_tensorHom_assoc, Category.id_comp]
    rw [ops.comp_id, Category.comp_id]
  assoc a b c d := by
    letI := ops.enrichment
    apply (cancel_mono (homIso P i a d).inv).mp
    simp only [Category.assoc, composition_inv P i ops,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    have h := comp_three (V := V) (C := EnrichedAlgebra P)
      (homIso P i a b).inv (homIso P i b c).inv (homIso P i c d).inv
    change (α_ _ _ _).hom ≫
      ((homIso P i a b).inv ⊗ₘ
        (((homIso P i b c).inv ⊗ₘ (homIso P i c d).inv) ≫
          ops.compose (algebra P i b) (algebra P i c) (algebra P i d))) ≫
      ops.compose (algebra P i a) (algebra P i b) (algebra P i d) =
      ((((homIso P i a b).inv ⊗ₘ (homIso P i b c).inv) ≫
        ops.compose (algebra P i a) (algebra P i b) (algebra P i c)) ⊗ₘ
        (homIso P i c d).inv) ≫ ops.compose (algebra P i a) (algebra P i c) (algebra P i d) at h
    rw [← h, Iso.inv_hom_id_assoc]

/-- The enrichment of the labelled free arity category. -/
instance enrichedCategory : EnrichedCategory V (FreeArity P i) :=
  (laws P i (EnrichedAlgebra.operations P)).enrichment P i

/-- The fully faithful enriched inclusion taking each label to its free algebra. -/
def inclusionWith (ops : AlgebraOperations P) :
    letI := ops.enrichment
    letI := (laws P i ops).enrichment P i
    EnrichedFunctor V (FreeArity P i) (EnrichedAlgebra P) := by
  letI := ops.enrichment
  letI := (laws P i ops).enrichment P i
  exact
    { obj := algebra P i
      map := fun a b ↦ (homIso P i a b).inv
      map_id := identity_inv P i ops
      map_comp := composition_inv P i ops }

private theorem pure_inv (ops : AlgebraOperations P) (a b : A) :
    pureMap P i a b ≫ (homIso P i ⟨a⟩ ⟨b⟩).inv =
      i.map a b ≫ (EnrichedMonad.freeFunctorData P ops).map (i.obj a) (i.obj b) := by
  apply (cancel_mono (homIso P i ⟨a⟩ ⟨b⟩).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let F := EnrichedMonad.freeFunctorData P ops
  change i.map a b ≫ enrichedPostcomp (i.obj a) (P.η.app (i.obj b)) =
    (i.map a b ≫ F.map (i.obj a) (i.obj b)) ≫
      π (EnrichedMonad.freeObj P (i.obj a)) (EnrichedMonad.freeObj P (i.obj b)) ≫
        restrictHom P (i.obj a) (EnrichedMonad.freeObj P (i.obj b))
  rw [Category.assoc, ← Category.assoc (F.map _ _), F.map_proj,
    EnrichedMonad.unit_naturality P (i.obj a) (i.obj b)]
  rfl

/-- The pure functor sends an arity arrow to its image followed by the monad unit. -/
def pureWith (ops : AlgebraOperations P) :
    letI := (laws P i ops).enrichment P i
    EnrichedFunctor V A (FreeArity P i) := by
  letI := (laws P i ops).enrichment P i
  let F := EnrichedMonad.freeFunctorData P ops
  refine { obj := fun a ↦ ⟨a⟩, map := pureMap P i, map_id := ?_, map_comp := ?_ }
  · intro a
    change eId V a ≫ pureMap P i a a = arityId P i ⟨a⟩
    apply (cancel_mono (homIso P i ⟨a⟩ ⟨a⟩).inv).mp
    rw [Category.assoc, pure_inv P i ops, identity_inv P i ops, ← Category.assoc,
      i.map_id, F.map_id]
  · intro a b c
    change eComp V a b c ≫ pureMap P i a c =
      (pureMap P i a b ⊗ₘ pureMap P i b c) ≫ arityComp P i ⟨a⟩ ⟨b⟩ ⟨c⟩
    apply (cancel_mono (homIso P i ⟨a⟩ ⟨c⟩).inv).mp
    rw [Category.assoc, pure_inv P i ops, Category.assoc, composition_inv P i ops,
      tensorHom_comp_tensorHom_assoc, pure_inv P i ops, pure_inv P i ops, ← Category.assoc,
      i.map_comp, Category.assoc, F.map_comp, tensorHom_comp_tensorHom_assoc]

/-- The inclusion of the labelled category into the enriched algebra category. -/
def inclusion : EnrichedFunctor V (FreeArity P i) (EnrichedAlgebra P) :=
  inclusionWith P i (EnrichedAlgebra.operations P)

/-- The pure functor for the canonical algebra enrichment. -/
def pure : EnrichedFunctor V A (FreeArity P i) :=
  pureWith P i (EnrichedAlgebra.operations P)

theorem category : EnrichedFreeArityAlgebrasSpec.FreeArityCategory := by
  intro V _ _ _ C _ A _ P i ops
  letI := ops.enrichment
  letI := (laws P i ops).enrichment P i
  refine ⟨laws P i ops, pureWith P i ops, inclusionWith P i ops, rfl, rfl,
    fun _ _ ↦ HEq.rfl, ?_, ?_, ?_⟩
  · intro a b
    change IsIso (homIso P i a b).inv
    infer_instance
  · intro a b
    change (homIso P i a b).inv ≫ π (algebra P i a) (algebra P i b) ≫ 𝟙 _ = _
    rw [Category.comp_id]
    exact EnrichedMonad.freeHomIso_inv_π P _ _
  · intro a b
    let F := EnrichedMonad.freeFunctorData P ops
    change pureMap P i a b ≫ (homIso P i ⟨a⟩ ⟨b⟩).inv ≫
      π (algebra P i ⟨a⟩) (algebra P i ⟨b⟩) ≫ 𝟙 _ = _
    rw [Category.comp_id, ← Category.assoc, pure_inv P i ops,
      Category.assoc, F.map_proj]

end FreeArity

namespace EnrichedMonad

section TypeSpecialization

attribute [local instance] categoryOfEnrichedCategoryType

variable {K : Type u} [EnrichedCategory (Type v) K] (P : EnrichedMonad (Type v) K)

/-- Evaluate the action of a Type-enriched algebra at the unit point. -/
def typeAlgebra (X : EnrichedAlgebra P) : Monad.Algebra (toTypeMonad P) where
  A := X.carrier
  a := ForgetEnrichment.homTo (Type v) X.action PUnit.unit
  unit := congrArg (fun f : ForgetEnrichment.of (Type v) X.carrier ⟶
    ForgetEnrichment.of (Type v) X.carrier ↦
      ForgetEnrichment.homTo (Type v) f PUnit.unit) X.unit
  assoc := congrArg (fun f : ForgetEnrichment.of (Type v) (P.functor.obj (P.functor.obj X.carrier)) ⟶
    ForgetEnrichment.of (Type v) X.carrier ↦
      ForgetEnrichment.homTo (Type v) f PUnit.unit) X.assoc

theorem freeTypeComparison : EnrichedFreeArityAlgebrasSpec.TypeComparison := by
  intro K _ P
  let T := toTypeMonad P
  let E := typeAlgebra P
  refine ⟨T, E, rfl, fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl, fun _ ↦ rfl, fun _ ↦ HEq.rfl, ?_⟩
  intro a X
  let φ := freeHomIso P a X
  let e := T.adj.homEquiv a (E X)
  refine ⟨φ.toEquiv.trans e.symm, ?_, ?_⟩
  · intro g
    change HEq (e.symm (φ.hom g)).f (π (freeObj P a) X g)
    apply heq_of_eq
    have h := types_congr_hom
      (congrArg (fun f ↦ f ≫ π (freeObj P a) X) φ.hom_inv_id) g
    rw [Category.assoc, freeHomIso_inv_π, Category.id_comp] at h
    rw [show e.symm (φ.hom g) = T.free.map (φ.hom g) ≫ T.adj.counit.app (E X)
      from T.adj.homEquiv_counit a (E X) (φ.hom g)]
    rw [Monad.adj_counit]
    exact h
  · intro g
    change HEq (e (e.symm (φ.hom g))) (φ.hom g)
    rw [e.apply_symm_apply]

end TypeSpecialization

end EnrichedMonad

end TopicsUA
