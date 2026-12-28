import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.EpiMono

open CategoryTheory Opposite
namespace Specs.JointFoundations.FND08.C01_01
universe v u

def categoryLaws : Prop :=
  ∀ (C : Type u) [Category.{v} C],
    (∀ {X Y : C} (f : X ⟶ Y), 𝟙 X ≫ f = f ∧ f ≫ 𝟙 Y = f) ∧
    (∀ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
      (f ≫ g) ≫ h = f ≫ (g ≫ h))

def oppositeLaws : Prop :=
  ∀ (C : Type u) [Category.{v} C],
    Function.Bijective (op : C → Cᵒᵖ) ∧
    (∀ X Y : C, Function.Bijective (fun f : X ⟶ Y => f.op)) ∧
    (∀ X : C, (𝟙 X).op = 𝟙 (op X)) ∧
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), (f ≫ g).op = g.op ≫ f.op)

def doubleOpposite : Prop :=
  ∀ (C : Type u) [Category.{v} C],
    (∀ X : C, (op (op X)).unop.unop = X) ∧
    (∀ X : Cᵒᵖᵒᵖ, op (op X.unop.unop) = X) ∧
    (∀ {X Y : C} (f : X ⟶ Y), f.op.op.unop.unop = f) ∧
    (∀ {X Y : Cᵒᵖᵒᵖ} (f : X ⟶ Y), f.unop.unop.op.op = f) ∧
    (∀ X : C, (𝟙 (op (op X))).unop.unop = 𝟙 X) ∧
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      (f.op.op ≫ g.op.op).unop.unop = f ≫ g)

def uniqueInverse : Prop :=
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y) [IsIso f],
    ∃! g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y

def cancellation : Prop :=
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    (Mono f ↔ ∀ {W : C} (a b : W ⟶ X), a ≫ f = b ≫ f → a = b) ∧
    (Epi f ↔ ∀ {Z : C} (a b : Y ⟶ Z), f ≫ a = f ≫ b → a = b)

def isoMonoEpi : Prop :=
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y) [IsIso f],
    Mono f ∧ Epi f

def compositionClosure : Prop :=
  ∀ (C : Type u) [Category.{v} C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    (Mono f → Mono g → Mono (f ≫ g)) ∧ (Epi f → Epi g → Epi (f ≫ g))

def oppositeCancellation : Prop :=
  ∀ (C : Type u) [Category.{v} C] {X Y : C} (f : X ⟶ Y),
    (Epi f.op ↔ Mono f) ∧ (Mono f.op ↔ Epi f)

def posetCategory : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    (∀ x y : P, Subsingleton (x ⟶ y) ∧ (Nonempty (x ⟶ y) ↔ x ≤ y)) ∧
    (∀ x : P, homOfLE (le_refl x) = 𝟙 x) ∧
    (∀ {x y z : P} (h : x ≤ y) (k : y ≤ z),
      homOfLE h ≫ homOfLE k = homOfLE (h.trans k)) ∧
    (∀ x y : P, Subsingleton (op x ⟶ op y) ∧ (Nonempty (op x ⟶ op y) ↔ y ≤ x))

def monoidCategory : Prop :=
  ∀ (M : Type u) [m : Monoid M],
    (∀ X : SingleObj M, X = SingleObj.star M) ∧
    (∀ X Y : SingleObj M, (X ⟶ Y) = M) ∧
    (∀ X : SingleObj M, 𝟙 X = (1 : M)) ∧
    (∀ {X Y Z : SingleObj M} (f : X ⟶ Y) (g : Y ⟶ Z), f ≫ g = (g : M) * (f : M)) ∧
    ((∀ (X Y : SingleObj M) (f : X ⟶ Y), IsIso f) ↔ ∃ G : Group M, G.toMonoid = m)

end Specs.JointFoundations.FND08.C01_01
