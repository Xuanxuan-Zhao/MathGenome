import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Additive

open CategoryTheory CategoryTheory.Limits
open scoped Classical

namespace Specs.JointFoundations.FND08

universe u v u' v' w w' w''

def biconeCriterionType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} (b : Bicone A),
    (∑ j, b.π j ≫ b.ι j) = 𝟙 b.pt ↔ Nonempty b.IsBilimit

def productInjectionsType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} (t : Cone (Discrete.functor A)),
    IsLimit t → ∃! i : ∀ j, A j ⟶ t.pt,
      (∀ j k, i j ≫ t.π.app ⟨k⟩ = if h : j = k then eqToHom (congrArg A h) else 0) ∧
      (∑ j, t.π.app ⟨j⟩ ≫ i j) = 𝟙 t.pt

def coproductProjectionsType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} (t : Cocone (Discrete.functor A)),
    IsColimit t → ∃! p : ∀ j, t.pt ⟶ A j,
      (∀ j k, t.ι.app ⟨j⟩ ≫ p k = if h : j = k then eqToHom (congrArg A h) else 0) ∧
      (∑ j, p j ≫ t.ι.app ⟨j⟩) = 𝟙 t.pt

def emptyBiproductZeroType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C} [IsEmpty J] (b : Bicone A),
    Nonempty b.IsBilimit ↔ IsZero b.pt

def additiveMapsBiproductType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (b : Bicone A), b.IsBilimit → Nonempty (F.mapBicone b).IsBilimit

def biproductCompositionType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {K : Type w'} [Fintype K] {B : K → C} {L : Type w''} [Fintype L] {Z : L → C}
    (a : Bicone A) (b : Bicone B) (c : Bicone Z), b.IsBilimit →
    ∀ (g : a.pt ⟶ b.pt) (h : b.pt ⟶ c.pt) (j : J) (l : L),
      a.ι j ≫ (g ≫ h) ≫ c.π l =
        ∑ k, (a.ι j ≫ g ≫ b.π k) ≫ (b.ι k ≫ h ≫ c.π l)

def biproductReconstructionType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {K : Type w'} [Fintype K] {B : K → C} (a : Bicone A) (b : Bicone B),
    a.IsBilimit → b.IsBilimit → ∀ (g : a.pt ⟶ b.pt),
      (∑ k, ∑ j, a.π j ≫ (a.ι j ≫ g ≫ b.π k) ≫ b.ι k) = g

def biproductEntriesType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C]
    {J : Type w} [Fintype J] {A : J → C}
    {K : Type w'} [Fintype K] {B : K → C} (a : Bicone A) (b : Bicone B)
    (f : ∀ k j, A j ⟶ B k) (i : J) (l : K),
    a.ι i ≫ (∑ k, ∑ j, a.π j ≫ f k j ≫ b.ι k) ≫ b.π l = f l i

end Specs.JointFoundations.FND08
