import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.Basic
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Model.Localization

/-! D03-01. Diagram size w is independent of v and u. The ambient
universe max u v contains both objects and arrows. The bifibrant
quotient itself can stay in the original category universes. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomotopicalAlgebra DerivedFormalization

namespace Specs.JointFoundations.FND08.Models

universe w v u
 
set_option linter.checkUnivs false

def AxiomsType :=
  ∀ (C : Type u) [Category.{v} C], MorphismProperty C → MorphismProperty C → MorphismProperty C → Prop

abbrev Axioms : AxiomsType.{v, u} :=
  fun C _ W Cof Fib =>
    HasLimitsOfSize.{w,w} C ∧ HasColimitsOfSize.{w,w} C ∧
    MorphismProperty.isomorphisms C ≤ W ∧ W.IsStableUnderRetracts ∧
    W.HasTwoOutOfThreeProperty ∧
    IsWeakFactorizationSystem Cof (Fib ⊓ W) ∧
    HasFunctorialFactorization Cof (Fib ⊓ W) ∧
    IsWeakFactorizationSystem (Cof ⊓ W) Fib ∧
    HasFunctorialFactorization (Cof ⊓ W) Fib

def axioms_iff_modelType : Prop :=
  ∀ (C : Type u) [Category.{v} C] (W Cof Fib : MorphismProperty C),
    Axioms.{w,v,u} C W Cof Fib ↔
      ∃ m : ModelCategory C,
        letI := m
        weakEquivalences C = W ∧ cofibrations C = Cof ∧ fibrations C = Fib ∧
        HasLimitsOfSize.{w,w} C ∧ HasColimitsOfSize.{w,w} C ∧
        HasFunctorialFactorization (cofibrations C) (trivialFibrations C) ∧
        HasFunctorialFactorization (trivialCofibrations C) (fibrations C)

def axioms_iff_functorialType : Prop :=
  ∀ (C : Type u) [Category.{v} C] (W Cof Fib : MorphismProperty C),
    Axioms.{v,v,u} C W Cof Fib ↔
      ∃ m : FunctorialModelCategory C,
        letI := m
        weakEquivalences C = W ∧ cofibrations C = Cof ∧ fibrations C = Fib

def objectCriteriaType : Prop :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] (X : C),
    (IsCofibrant X ↔ cofibrations C (initial.to X)) ∧
    (IsFibrant X ↔ fibrations C (terminal.from X))

def CylinderType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C], C → Type (max u v)

abbrev Cylinder : CylinderType.{v, u} :=
  @Model.Cylinder

def GoodCylinderType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] {X : C}, Model.Cylinder X → Prop

abbrev GoodCylinder : GoodCylinderType.{v, u} :=
  @Model.Cylinder.IsGood

def PathObjectType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C], C → Type (max u v)

abbrev PathObject : PathObjectType.{v, u} :=
  @Model.PathObject

def GoodPathObjectType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] {X : C}, Model.PathObject X → Prop

abbrev GoodPathObject : GoodPathObjectType.{v, u} :=
  @Model.PathObject.IsGood

def LeftHomotopicType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → Prop

abbrev LeftHomotopic : LeftHomotopicType.{v, u} :=
  @Model.LeftHomotopic

def RightHomotopicType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C] {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → Prop

abbrev RightHomotopic : RightHomotopicType.{v, u} :=
  @Model.RightHomotopic

def HomotopyCategoryType :=
  ∀ (C : Type u) [Category.{v} C] [ModelCategory C], Type u

abbrev HomotopyCategory : HomotopyCategoryType.{v, u} :=
  BifibrantObject.HoCat

def ReplacementType :=
  ∀ (C : Type u) [Category.{v} C] [ModelCategory C], Type (max u v)

abbrev Replacement : ReplacementType.{v, u} :=
  Model.Replacement

def localizationType :=
  ∀ {C : Type u} [Category.{v} C] [ModelCategory C],
    Model.Replacement C → (C ⥤ BifibrantObject.HoCat C)

abbrev localization : localizationType.{v, u} :=
  fun {_} [_] [_] r => r.toBifibrant ⋙ BifibrantObject.toHoCat

end Specs.JointFoundations.FND08.Models
