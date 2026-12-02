import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedLimits

/-! Enriched adjunctions and their weighted preservation laws. -/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Category MonoidalCategory
open scoped MonoidalClosed

universe w v u u' i

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]

namespace EnrichedAdjunctionSpec

/-- An enriched adjunction, expressed by hom-object isomorphisms with naturality in
each enriched variable. -/
@[ext]
structure HomIsoData (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) where
  homIso (x : C) (y : D) : (F.obj x ⟶[V] y) ≅ (x ⟶[V] G.obj y)
  naturality_left (x x' : C) (y : D) :
    (F.map x x' ▷ (F.obj x' ⟶[V] y)) ≫ eComp V (F.obj x) (F.obj x') y ≫ (homIso x y).hom =
      ((x ⟶[V] x') ◁ (homIso x' y).hom) ≫ eComp V x x' (G.obj y)
  naturality_right (x : C) (y y' : D) :
    eComp V (F.obj x) y y' ≫ (homIso x y').hom =
      ((homIso x y).hom ⊗ₘ G.map y y') ≫ eComp V x (G.obj y) (G.obj y')

/-- The unit and counit description, with strict enriched naturality and both triangles. -/
@[ext]
structure UnitCounitData (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) where
  unit : StrictNatTrans (EnrichedFunctor.id V C) (F.comp V G)
  counit : StrictNatTrans (G.comp V F) (EnrichedFunctor.id V D)
  left_triangle (x : C) :
    (λ_ (𝟙_ V)).inv ≫
      ((unit.app x ≫ F.map x (G.obj (F.obj x))) ⊗ₘ counit.app (F.obj x)) ≫
        eComp V (F.obj x) (F.obj (G.obj (F.obj x))) (F.obj x) = eId V (F.obj x)
  right_triangle (y : D) :
    (λ_ (𝟙_ V)).inv ≫
      (unit.app (G.obj y) ⊗ₘ (counit.app y ≫ G.map (F.obj (G.obj y)) y)) ≫
        eComp V (G.obj y) (G.obj (F.obj (G.obj y))) (G.obj y) = eId V (G.obj y)

set_option linter.checkUnivs false

def AdjunctionType : Type _ :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    (_F : EnrichedFunctor V C D) (_G : EnrichedFunctor V D C), Type (max u u' w)

def adjunction : AdjunctionType := @HomIsoData
def unitCounit : AdjunctionType := @UnitCounitData

/-- The bridge uses the enriched identities to recover the unit and counit, and
the enriched functor maps followed by whiskering to transpose arrows. -/
def Bridge : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C),
    ∃ e : HomIsoData F G ≃ UnitCounitData F G,
    (∀ (a : HomIsoData F G) (x : C),
      (e a).unit.app x = eId V (F.obj x) ≫ (a.homIso x (F.obj x)).hom) ∧
    (∀ (a : HomIsoData F G) (y : D),
      (e a).counit.app y = eId V (G.obj y) ≫ (a.homIso (G.obj y) y).inv) ∧
    (∀ (a : UnitCounitData F G) (x : C) (y : D),
      ((e.symm a).homIso x y).hom =
        G.map (F.obj x) y ≫ enrichedPrecomp (a.unit.app x) (G.obj y)) ∧
    (∀ (a : UnitCounitData F G) (x : C) (y : D),
      ((e.symm a).homIso x y).inv =
        F.map x (G.obj y) ≫ enrichedPostcomp (F.obj x) (a.counit.app y))

def PreservesColimits : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {J : Type i} [EnrichedCategory V J] [EnrichedBase.{w, v, i} V],
    HomIsoData F G →
    ∀ W : EnrichedFunctor V Jᵒᵖ V, WeightedLimitsSpec.PreservesColimitsOfWeight F W

def PreservesLimits : Prop :=
  ∀ {V : Type v} [Category.{w} V] [MonoidalCategory V]
    {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {J : Type i} [EnrichedCategory V J] [EnrichedBase.{w, v, i} V],
    HomIsoData F G →
    ∀ W : EnrichedFunctor V J V, WeightedLimitsSpec.PreservesLimitsOfWeight G W

end EnrichedAdjunctionSpec

end TopicsUA
