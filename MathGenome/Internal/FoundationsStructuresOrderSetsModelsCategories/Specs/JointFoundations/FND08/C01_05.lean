import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C01_04
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08

universe v w u z

def initialSingleton : Prop :=
  ∀ {C : Type u} [Category.{v} C] (X : C),
    Nonempty (IsInitial X) ↔ ∀ Y : C, ∃! _f : X ⟶ Y, True

def initialUniqueIso : Prop :=
  ∀ {C : Type u} [Category.{v} C] (X Y : C),
    IsInitial X → IsInitial Y → ∃! _e : X ≅ Y, True

def initialUniversalIff : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B]
    (U : A ⥤ B) (b : B) (X : StructuredArrow b U),
    (∀ (a : A) (g : b ⟶ U.obj a), ∃! f : X.right ⟶ a, X.hom ≫ U.map f = g) ↔
      Nonempty (IsInitial X)

def initialComparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B]
    (U : A ⥤ B) (b : B) (X Y : StructuredArrow b U),
    IsInitial X → IsInitial Y →
      ∃! e : X.right ≅ Y.right, X.hom ≫ U.map e.hom = Y.hom

def terminalSingleton : Prop :=
  ∀ {C : Type u} [Category.{v} C] (X : C),
    Nonempty (IsTerminal X) ↔ ∀ Y : C, ∃! _f : Y ⟶ X, True

def terminalUniqueIso : Prop :=
  ∀ {C : Type u} [Category.{v} C] (X Y : C),
    IsTerminal X → IsTerminal Y → ∃! _e : X ≅ Y, True

def terminalUniversalIff : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B]
    (U : A ⥤ B) (b : B) (X : CostructuredArrow U b),
    (∀ (a : A) (g : U.obj a ⟶ b), ∃! f : a ⟶ X.left, U.map f ≫ X.hom = g) ↔
      Nonempty (IsTerminal X)

def terminalComparison : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type z} [Category.{w} B]
    (U : A ⥤ B) (b : B) (X Y : CostructuredArrow U b),
    IsTerminal X → IsTerminal Y →
      ∃! e : X.left ≅ Y.left, U.map e.hom ≫ Y.hom = X.hom

end Specs.JointFoundations.FND08
