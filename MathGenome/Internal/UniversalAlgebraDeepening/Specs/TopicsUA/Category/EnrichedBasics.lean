import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Basic interfaces for enriched categories

The indexing object type lies in `Type i` when ordinary small limits and colimits
are taken at size `.{i, i}`. The enriched hom-objects and the hom-sets of the base
have independent universes. The general transformation operations need only a
monoidal base. The enriched opposite uses the braiding, and the base acts on
itself by Mathlib's scoped `MonoidalClosed.enrichedCategorySelf` instance.
-/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v i u₁ u₂ u₃

/-- The base of the weighted constructions at indexing universe `i`. -/
class EnrichedBase (V : Type v) [Category.{w} V] [MonoidalCategory V] extends
    SymmetricCategory V, MonoidalClosed V, HasLimitsOfSize.{i, i} V,
    HasColimitsOfSize.{i, i} V

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
  {E : Type u₃} [EnrichedCategory V E]

/-- Postcomposition on a hom-object with a unit-shaped enriched morphism. -/
abbrev enrichedPostcomp (X : D) {Y Z : D} (f : 𝟙_ V ⟶ Y ⟶[V] Z) :
    (X ⟶[V] Y) ⟶ (X ⟶[V] Z) :=
  eHomWhiskerLeft V (ForgetEnrichment.of V X) (ForgetEnrichment.homOf V f)

/-- Precomposition on a hom-object with a unit-shaped enriched morphism. -/
abbrev enrichedPrecomp {X Y : D} (f : 𝟙_ V ⟶ X ⟶[V] Y) (Z : D) :
    (Y ⟶[V] Z) ⟶ (X ⟶[V] Z) :=
  eHomWhiskerRight V (ForgetEnrichment.homOf V f) (ForgetEnrichment.of V Z)

/-- Naturality of unit-shaped components as an equation on the full hom-object. -/
def StrictNaturality (F G : EnrichedFunctor V C D)
    (a : ∀ x : C, 𝟙_ V ⟶ F.obj x ⟶[V] G.obj x) : Prop :=
  ∀ x y : C, F.map x y ≫ enrichedPostcomp (F.obj x) (a y) =
    G.map x y ≫ enrichedPrecomp (a x) (G.obj y)

-- The shared type makes these transformations usable in independent downstream Specs.
/-- A strict enriched transformation between enriched functors. -/
@[ext]
structure StrictNatTrans (F G : EnrichedFunctor V C D) where
  app : ∀ x : C, 𝟙_ V ⟶ F.obj x ⟶[V] G.obj x
  naturality : StrictNaturality F G app

namespace StrictNatTrans

variable {F G H : EnrichedFunctor V C D}

@[reassoc]
theorem naturality_hom (a : StrictNatTrans F G) (x y : C) :
    F.map x y ≫ enrichedPostcomp (F.obj x) (a.app y) =
      G.map x y ≫ enrichedPrecomp (a.app x) (G.obj y) := a.naturality x y

end StrictNatTrans

namespace EnrichedBasicsSpec

open Category MonoidalCategory

def base (V : Type v) [Category.{w} V] [MonoidalCategory V] : Type (max v w) :=
  EnrichedBase.{w, v, i} V

def transformation (F G : EnrichedFunctor V C D) : Type (max u₁ w) :=
  StrictNatTrans F G

variable {F G H : EnrichedFunctor V C D}

def id (F : EnrichedFunctor V C D) : StrictNatTrans F F where
  app x := eId V (F.obj x)
  naturality := by
    intro x y
    change F.map x y ≫ (ρ_ _).inv ≫ _ ◁ eId V (F.obj y) ≫ eComp V _ _ _ =
      F.map x y ≫ (λ_ _).inv ≫ eId V (F.obj x) ▷ _ ≫ eComp V _ _ _
    simp

set_option backward.isDefEq.respectTransparency false in
def comp (a : StrictNatTrans F G) (b : StrictNatTrans G H) : StrictNatTrans F H where
  app x := (λ_ (𝟙_ V)).inv ≫ (a.app x ⊗ₘ b.app x) ≫ eComp V _ _ _
  naturality := by
    intro x y
    change F.map x y ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (F.obj x))
      (ForgetEnrichment.homOf V _) =
        H.map x y ≫
          eHomWhiskerRight V (ForgetEnrichment.homOf V _) (ForgetEnrichment.of V (H.obj y))
    rw [ForgetEnrichment.homOf_comp, ForgetEnrichment.homOf_comp,
      eHomWhiskerLeft_comp, eHomWhiskerRight_comp,
      a.naturality_hom_assoc, ← eHom_whisker_exchange, b.naturality_hom_assoc]

def whiskerLeft (K : EnrichedFunctor V E C) (a : StrictNatTrans F G) :
    StrictNatTrans (K.comp V F) (K.comp V G) where
  app x := a.app (K.obj x)
  naturality := by
    intro x y
    change (K.map x y ≫ F.map (K.obj x) (K.obj y)) ≫
      enrichedPostcomp (F.obj (K.obj x)) (a.app (K.obj y)) =
        (K.map x y ≫ G.map (K.obj x) (K.obj y)) ≫
          enrichedPrecomp (a.app (K.obj x)) (G.obj (K.obj y))
    simpa only [Category.assoc] using
      congrArg (K.map x y ≫ ·) (a.naturality_hom (K.obj x) (K.obj y))

private theorem map_postcomp (K : EnrichedFunctor V D E) (X : D) {Y Z : D}
    (f : 𝟙_ V ⟶ Y ⟶[V] Z) :
    enrichedPostcomp X f ≫ K.map X Z =
      K.map X Y ≫ enrichedPostcomp (K.obj X) (f ≫ K.map Y Z) := by
  change ((ρ_ _).inv ≫ _ ◁ f ≫ eComp V X Y Z) ≫ K.map X Z =
    K.map X Y ≫ (ρ_ _).inv ≫ _ ◁ (f ≫ K.map Y Z) ≫ eComp V _ _ _
  simp only [Category.assoc, EnrichedFunctor.map_comp, rightUnitor_inv_naturality_assoc,
    whiskerLeft_comp_assoc, tensorHom_def_assoc, ← whisker_exchange_assoc]

private theorem map_precomp (K : EnrichedFunctor V D E) {X Y : D}
    (f : 𝟙_ V ⟶ X ⟶[V] Y) (Z : D) :
    enrichedPrecomp f Z ≫ K.map X Z =
      K.map Y Z ≫ enrichedPrecomp (f ≫ K.map X Y) (K.obj Z) := by
  change ((λ_ _).inv ≫ f ▷ _ ≫ eComp V X Y Z) ≫ K.map X Z =
    K.map Y Z ≫ (λ_ _).inv ≫ (f ≫ K.map X Y) ▷ _ ≫ eComp V _ _ _
  simp only [Category.assoc, EnrichedFunctor.map_comp, leftUnitor_inv_naturality_assoc,
    comp_whiskerRight_assoc, tensorHom_def'_assoc, whisker_exchange_assoc]

def whiskerRight (a : StrictNatTrans F G) (K : EnrichedFunctor V D E) :
    StrictNatTrans (F.comp V K) (G.comp V K) where
  app x := a.app x ≫ K.map (F.obj x) (G.obj x)
  naturality := by
    intro x y
    change (F.map x y ≫ K.map (F.obj x) (F.obj y)) ≫
      enrichedPostcomp (K.obj (F.obj x)) (a.app y ≫ K.map _ _) =
        (G.map x y ≫ K.map (G.obj x) (G.obj y)) ≫
          enrichedPrecomp (a.app x ≫ K.map _ _) (K.obj (G.obj y))
    rw [Category.assoc, ← map_postcomp, a.naturality_hom_assoc, map_precomp,
      Category.assoc]

@[simp] theorem id_app (F : EnrichedFunctor V C D) (x : C) :
    (id F).app x = eId V (F.obj x) := rfl

@[simp] theorem comp_app (a : StrictNatTrans F G) (b : StrictNatTrans G H) (x : C) :
    (comp a b).app x = (λ_ (𝟙_ V)).inv ≫ (a.app x ⊗ₘ b.app x) ≫ eComp V _ _ _ := rfl

def fullyFaithful (F : EnrichedFunctor V C D) : Prop :=
  ∀ x y : C, IsIso (F.map x y)

end EnrichedBasicsSpec

/-- A type synonym for the category of enriched functors with strict transformations. -/
def StrictEnrichedFunctor (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] :=
  EnrichedFunctor V C D

namespace StrictEnrichedFunctor

/-- Regard an enriched functor as an object of the strict functor category. -/
abbrev of (F : EnrichedFunctor V C D) : StrictEnrichedFunctor V C D := F

/-- Retrieve the enriched functor. -/
abbrev toEnrichedFunctor (F : StrictEnrichedFunctor V C D) : EnrichedFunctor V C D := F

instance : Category (StrictEnrichedFunctor V C D) where
  Hom F G := StrictNatTrans F.toEnrichedFunctor G.toEnrichedFunctor
  id F := EnrichedBasicsSpec.id F.toEnrichedFunctor
  comp a b := EnrichedBasicsSpec.comp a b
  id_comp a := by
    apply StrictNatTrans.ext
    funext x
    simp only [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  comp_id a := by
    apply StrictNatTrans.ext
    funext x
    simp only [EnrichedBasicsSpec.comp_app, EnrichedBasicsSpec.id_app, unitors_inv_equal,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
  assoc a b c := by
    apply StrictNatTrans.ext
    funext x
    have h := Category.assoc (ForgetEnrichment.homOf V (a.app x))
      (ForgetEnrichment.homOf V (b.app x)) (ForgetEnrichment.homOf V (c.app x))
    simp only [← ForgetEnrichment.homOf_comp] at h
    exact congrArg (ForgetEnrichment.homTo V) h

end StrictEnrichedFunctor

/-- An isomorphism given by strict enriched transformations in both directions. -/
structure StrictNatIso (F G : EnrichedFunctor V C D) where
  hom : StrictNatTrans F G
  inv : StrictNatTrans G F
  hom_inv_id : EnrichedBasicsSpec.comp hom inv = EnrichedBasicsSpec.id F
  inv_hom_id : EnrichedBasicsSpec.comp inv hom = EnrichedBasicsSpec.id G

/-- Equivalence data for enriched categories. -/
structure EnrichedEquivalence (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] where
  functor : EnrichedFunctor V C D
  inverse : EnrichedFunctor V D C
  unitIso : StrictNatIso (EnrichedFunctor.id V C) (functor.comp V inverse)
  counitIso : StrictNatIso (inverse.comp V functor) (EnrichedFunctor.id V D)

namespace EnrichedBasicsSpec

def naturalIso (F G : EnrichedFunctor V C D) : Type (max u₁ w) :=
  StrictNatIso F G

def equivalence (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D] :
    Type (max w u₁ u₂) :=
  EnrichedEquivalence V C D

section TypeContracts

-- These are closed dependent function types. Their resulting sorts combine
-- universes whose roles are separate in the bodies.
set_option linter.checkUnivs false

def BaseType : Type _ :=
  ∀ (V : Type v) [Category.{w} V] [MonoidalCategory V], Type (max v w)

def TransformationType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (_F _G : EnrichedFunctor V C D), Type (max u₁ w)

def IdentityType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D), StrictNatTrans F F

def CompositionType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    {F G H : EnrichedFunctor V C D}, StrictNatTrans F G → StrictNatTrans G H → StrictNatTrans F H

def WhiskerLeftType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    {E : Type u₃} [EnrichedCategory V E] {F G : EnrichedFunctor V C D}
    (K : EnrichedFunctor V E C), StrictNatTrans F G → StrictNatTrans (K.comp V F) (K.comp V G)

def WhiskerRightType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    {E : Type u₃} [EnrichedCategory V E] {F G : EnrichedFunctor V C D}, StrictNatTrans F G →
    ∀ K : EnrichedFunctor V D E, StrictNatTrans (F.comp V K) (G.comp V K)

def FullyFaithfulType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D], EnrichedFunctor V C D → Prop

def NaturalIsoType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (_F _G : EnrichedFunctor V C D), Type (max u₁ w)

def EquivalenceType : Type _ :=
  ∀ (V : Type v) [Category.{w} V] [MonoidalCategory V]
    (C : Type u₁) [EnrichedCategory V C] (D : Type u₂) [EnrichedCategory V D],
    Type (max w u₁ u₂)

end TypeContracts

/-- The expected comparison of the hom-object equation with the naturality formula
for a graded transformation parametrized by the tensor unit. -/
def NaturalityFormula : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (F G : EnrichedFunctor V C D)
    (a : ∀ x : C, 𝟙_ V ⟶ F.obj x ⟶[V] G.obj x),
    StrictNaturality F G a ↔ ∀ x y : C,
      (λ_ (x ⟶[V] y)).inv ≫ (a x ⊗ₘ G.map x y) ≫ eComp V _ _ _ =
        (ρ_ (x ⟶[V] y)).inv ≫ (F.map x y ⊗ₘ a y) ≫ eComp V _ _ _

attribute [local instance] categoryOfEnrichedCategoryType

/-- The Type-valued specialization of the hom-object naturality equation. -/
def TypeNaturality : Prop :=
  ∀ {C : Type u₁} [EnrichedCategory (Type v) C]
    {D : Type u₂} [EnrichedCategory (Type v) D]
    (F G : EnrichedFunctor (Type v) C D)
    (a : ∀ x : C, (F.obj x) ⟶[Type v] (G.obj x)),
    StrictNaturality F G (fun x ↦ ↾fun _ ↦ a x) ↔
      ∀ (x y : C) (f : x ⟶ y),
        (enrichedFunctorTypeEquivFunctor F).map f ≫ a y =
          a x ≫ (enrichedFunctorTypeEquivFunctor G).map f

end EnrichedBasicsSpec
end TopicsUA
