import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Categories
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-! FND08-C04-04 and D01. The monoidal and symmetric structures include
naturality, the pentagon and triangle, both hexagons and involutivity.
For the D01 convention we transport the left tensor adjunction along
the natural isomorphism with components U ⊗ T ≅ T ⊗ U. -/

open CategoryTheory MonoidalCategory
noncomputable section
namespace Specs.JointFoundations.FND08

universe v u

def MonoidalStructureType :=
  ∀ (C : Type u) [Category.{v} C],
    Type (max u v)

abbrev MonoidalStructure (C : Type u) [Category.{v} C] :
    Type (max u v) :=
  MonoidalCategory C

def SymmetricStructureType :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
    Type (max u v)

abbrev SymmetricStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) :=
  SymmetricCategory C

def ClosedStructureType :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
    Type (max u v)

abbrev ClosedStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) :=
  MonoidalClosed C

def TensorFunctorType :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
    C × C ⥤ C

abbrev TensorFunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    C × C ⥤ C :=
  MonoidalCategory.tensor C

def TensorUnitType :=
  ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C],
    C

abbrev TensorUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    C :=
  𝟙_ C

def TensorAssociatorType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B D : C),
    (A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D)

abbrev TensorAssociator {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B D : C) :
    (A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D) :=
  α_ A B D

def TensorLeftUnitorType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C),
    (𝟙_ C) ⊗ A ≅ A

abbrev TensorLeftUnitor {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) :
    (𝟙_ C) ⊗ A ≅ A :=
  λ_ A

def TensorRightUnitorType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C),
    A ⊗ (𝟙_ C) ≅ A

abbrev TensorRightUnitor {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) :
    A ⊗ (𝟙_ C) ≅ A :=
  ρ_ A

def TensorSymmetryType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A B : C),
    A ⊗ B ≅ B ⊗ A

abbrev TensorSymmetry {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A B : C) :
    A ⊗ B ≅ B ⊗ A :=
  β_ A B

def InternalHomType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C] (U W : C),
    C

abbrev InternalHom {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C] (U W : C) :
    C :=
  (ihom U).obj W

def RightTensorAdjunctionType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (U : C),
    tensorRight U ⊣ ihom U

abbrev RightTensorAdjunction {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (U : C) :
    tensorRight U ⊣ ihom U :=
  (ihom.adjunction U).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight U)

def RightTensorHomEquivType :=
  ∀ {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (T U W : C),
    (T ⊗ U ⟶ W) ≃ (T ⟶ InternalHom U W)

abbrev RightTensorHomEquiv {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (T U W : C) :
    (T ⊗ U ⟶ W) ≃ (T ⟶ InternalHom U W) :=
  (RightTensorAdjunction U).homEquiv T W

end Specs.JointFoundations.FND08
