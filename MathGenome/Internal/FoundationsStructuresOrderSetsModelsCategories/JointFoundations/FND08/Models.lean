import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Models

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open HomotopicalAlgebra DerivedFormalization

namespace JointFoundations.FND08.Models

universe w v u

abbrev Axioms : Specs.JointFoundations.FND08.Models.AxiomsType.{v, u} :=
  fun C _ W Cof Fib =>
    HasLimitsOfSize.{w,w} C ∧ HasColimitsOfSize.{w,w} C ∧
    MorphismProperty.isomorphisms C ≤ W ∧ W.IsStableUnderRetracts ∧
    W.HasTwoOutOfThreeProperty ∧
    IsWeakFactorizationSystem Cof (Fib ⊓ W) ∧
    HasFunctorialFactorization Cof (Fib ⊓ W) ∧
    IsWeakFactorizationSystem (Cof ⊓ W) Fib ∧
    HasFunctorialFactorization (Cof ⊓ W) Fib

theorem axioms_iff_model :
    Specs.JointFoundations.FND08.Models.axioms_iff_modelType.{w,v,u} := by
  intro C _ W Cof Fib
  constructor
  · rintro ⟨lim, colim, _, _, two, first, ff, second, gg⟩
    let : CategoryWithFibrations C := ⟨Fib⟩
    let : CategoryWithCofibrations C := ⟨Cof⟩
    let : CategoryWithWeakEquivalences C := ⟨W⟩
    let : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize C
    let : HasFiniteColimits C := hasFiniteColimits_of_hasColimitsOfSize C
    let : (weakEquivalences C).HasTwoOutOfThreeProperty := two
    let : IsWeakFactorizationSystem (cofibrations C) (trivialFibrations C) := first
    let : IsWeakFactorizationSystem (trivialCofibrations C) (fibrations C) := second
    exact ⟨ModelCategory.mk' C, rfl, rfl, rfl, lim, colim, ff, gg⟩
  · rintro ⟨m, rfl, rfl, rfl, lim, colim, ff, gg⟩
    obtain ⟨l₁, r₁, l₂, r₂⟩ := Model.liftingClasses C
    exact ⟨lim, colim, (Model.isomorphisms C).1, m.cm3a, m.cm2,
      ⟨r₁, l₁, m.cm5b⟩, ff, ⟨r₂, l₂, m.cm5a⟩, gg⟩

theorem axioms_iff_functorial :
    Specs.JointFoundations.FND08.Models.axioms_iff_functorialType.{v,u} := by
  intro C _ W Cof Fib
  rw [axioms_iff_model.{v,v,u} C W Cof Fib]
  constructor
  · rintro ⟨m, rfl, rfl, rfl, lim, colim, ff, gg⟩
    exact ⟨FunctorialModelCategory.ofInstances C, rfl, rfl, rfl⟩
  · rintro ⟨m, rfl, rfl, rfl⟩
    exact ⟨m.toModelCategory, rfl, rfl, rfl, m.hasLimits, m.hasColimits,
      m.cofibrationFactorization, m.fibrationFactorization⟩

theorem objectCriteria :
    Specs.JointFoundations.FND08.Models.objectCriteriaType.{v,u} := by
  intro C _ _ X
  exact ⟨Model.isCofibrant_iff X, Model.isFibrant_iff X⟩

abbrev Cylinder : Specs.JointFoundations.FND08.Models.CylinderType.{v, u} :=
  @Model.Cylinder

abbrev GoodCylinder : Specs.JointFoundations.FND08.Models.GoodCylinderType.{v, u} :=
  @Model.Cylinder.IsGood

abbrev PathObject : Specs.JointFoundations.FND08.Models.PathObjectType.{v, u} :=
  @Model.PathObject

abbrev GoodPathObject : Specs.JointFoundations.FND08.Models.GoodPathObjectType.{v, u} :=
  @Model.PathObject.IsGood

abbrev LeftHomotopic : Specs.JointFoundations.FND08.Models.LeftHomotopicType.{v, u} :=
  @Model.LeftHomotopic

abbrev RightHomotopic : Specs.JointFoundations.FND08.Models.RightHomotopicType.{v, u} :=
  @Model.RightHomotopic

abbrev HomotopyCategory : Specs.JointFoundations.FND08.Models.HomotopyCategoryType.{v, u} :=
  BifibrantObject.HoCat

abbrev Replacement : Specs.JointFoundations.FND08.Models.ReplacementType.{v, u} :=
  Model.Replacement

abbrev localization : Specs.JointFoundations.FND08.Models.localizationType.{v, u} :=
  fun {_} [_] [_] r => r.toBifibrant ⋙ BifibrantObject.toHoCat

end JointFoundations.FND08.Models
