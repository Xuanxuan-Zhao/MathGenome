import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Sites
import Mathlib.CategoryTheory.Subfunctor.Basic

open CategoryTheory CategoryTheory.Limits Opposite
namespace Specs.JointFoundations.FND08

universe w v u t

def sieveSubpresheaves : Prop :=
  ∀ {C : Type u} [Category.{v} C] (X : C),
    ∃ e : Sieve X ≃ Subfunctor (yoneda.obj X),
      ∀ (S : Sieve X) {Y : C} (f : Y ⟶ X), f ∈ (e S).obj (op Y) ↔ S f

def coverEnlargement : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C)
    (S T : Sieve X), S ≤ T → Covers J S → Covers J T

def coverFiniteIntersection : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} (J : GrothendieckTopology C)
    {I : Type t} (s : Finset I) (S : I → Sieve X),
    (∀ i ∈ s, Covers J (S i)) → Covers J (s.inf S)

def maximalRestriction : Prop :=
  ∀ {C : Type u} [Category.{v} C] (X : C) (F : Cᵒᵖ ⥤ Type w),
    Function.Bijective (siteRestriction (⊤ : Sieve X) F)

def matchingOverlaps : Prop :=
  ∀ {C : Type u} [Category.{v} C] {X : C} (F : Cᵒᵖ ⥤ Type w)
    {I : Type t} (U : I → C) (f : ∀ i, U i ⟶ X)
    [p : ∀ i j, HasPullback (f i) (f j)],
    ∃ e : Matching (Sieve.ofArrows U f) F ≃
      {x : ∀ i, F.obj (op (U i)) // ∀ i j,
        F.map (pullback.fst (f i) (f j)).op (x i) =
        F.map (pullback.snd (f i) (f j)).op (x j)},
      ∀ a i, (e a).val i = matchingValues _ F a (f i) (Sieve.ofArrows_mk U f i)

end Specs.JointFoundations.FND08
