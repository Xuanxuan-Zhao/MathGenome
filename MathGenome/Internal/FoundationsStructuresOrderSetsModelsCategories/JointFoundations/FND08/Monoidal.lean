import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Categories
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Monoidal

open CategoryTheory MonoidalCategory
noncomputable section
namespace JointFoundations.FND08

universe v u

abbrev MonoidalStructure (C : Type u) [Category.{v} C] :
    Type (max u v) :=
  MonoidalCategory C

abbrev SymmetricStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) :=
  SymmetricCategory C

abbrev ClosedStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Type (max u v) :=
  MonoidalClosed C

abbrev TensorFunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    C × C ⥤ C :=
  MonoidalCategory.tensor C

abbrev TensorUnit (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    C :=
  𝟙_ C

abbrev TensorAssociator {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B D : C) :
    (A ⊗ B) ⊗ D ≅ A ⊗ (B ⊗ D) :=
  α_ A B D

abbrev TensorLeftUnitor {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) :
    (𝟙_ C) ⊗ A ≅ A :=
  λ_ A

abbrev TensorRightUnitor {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) :
    A ⊗ (𝟙_ C) ≅ A :=
  ρ_ A

abbrev TensorSymmetry {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] (A B : C) :
    A ⊗ B ≅ B ⊗ A :=
  β_ A B

abbrev InternalHom {C : Type u} [Category.{v} C] [MonoidalCategory C] [MonoidalClosed C] (U W : C) :
    C :=
  (ihom U).obj W

abbrev RightTensorAdjunction {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (U : C) :
    tensorRight U ⊣ ihom U :=
  (ihom.adjunction U).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight U)

abbrev RightTensorHomEquiv {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C] (T U W : C) :
    (T ⊗ U ⟶ W) ≃ (T ⟶ InternalHom U W) :=
  (RightTensorAdjunction U).homEquiv T W

end JointFoundations.FND08
