import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.FiniteModuleCategory
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Localization
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
import Mathlib.RingTheory.Localization.Finiteness

/-!
# Finite torsion modules and module localization (D05)
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.D05Torsion

abbrev FiniteModules (R : Type u) [Ring R] :=
  C02Modules.finiteModuleCategoryValue.{u, v} R

set_option linter.checkUnivs false in
def TorsionPropertyType :=
  ∀ (R : Type u) [CommRing R], Submonoid R → ObjectProperty (FiniteModules.{u, v} R)

/-- Every element is annihilated by some denominator for the original right action. -/
abbrev torsionPropertyValue : TorsionPropertyType.{u, v} :=
  fun R _ S M => ∀ m : M.obj, ∃ s : S, MulOpposite.op (s : R) • m = 0

set_option linter.checkUnivs false in
def TorsionCategoryType :=
  ∀ (R : Type u) [CommRing R], Submonoid R → Type (max (v + 1) u)

abbrev torsionCategoryValue : TorsionCategoryType.{u, v} :=
  fun R _ S => (torsionPropertyValue.{u, v} R S).FullSubcategory

set_option linter.checkUnivs false in
def TorsionInclusionType :=
  ∀ (R : Type u) [CommRing R] (S : Submonoid R),
    torsionCategoryValue.{u, v} R S ⥤ FiniteModules.{u, v} R

abbrev torsionInclusionValue : TorsionInclusionType.{u, v} :=
  fun R _ S => (torsionPropertyValue.{u, v} R S).ι

set_option linter.checkUnivs false in
def AmbientLocalizationType :=
  ∀ (R : Type u) [CommRing R] [Small.{v} R] (S : Submonoid R),
    ModuleCat.{v} Rᵐᵒᵖ ⥤ ModuleCat.{v} (Localization S)ᵐᵒᵖ

/-- Transport localization across the usual right and left module identifications. -/
noncomputable abbrev ambientLocalizationValue : AmbientLocalizationType.{u, v} :=
  fun R _ _ S =>
    ModuleCat.restrictScalars (RingEquiv.toOpposite R).toRingHom ⋙
      ModuleCat.localizedModuleFunctor S ⋙
      ModuleCat.restrictScalars (RingEquiv.toOpposite (Localization S)).symm.toRingHom

private theorem finite_restrictScalars {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) (M : ModuleCat.{v} B) [Module.Finite B M] :
    Module.Finite A ((ModuleCat.restrictScalars e.toRingHom).obj M) := by
  let f : M →ₛₗ[e.symm.toRingHom] ((ModuleCat.restrictScalars e.toRingHom).obj M) :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun b m => by
        change b • m = (e (e.symm b)) • m
        rw [e.apply_symm_apply] }
  exact Module.Finite.of_surjective f Function.surjective_id

private theorem finite_ambientLocalization (R : Type u) [CommRing R] [Small.{v} R]
    (S : Submonoid R) (M : FiniteModules.{u, v} R) :
    C02Modules.finiteRightModulePropertyValue (Localization S)
      ((ambientLocalizationValue R S).obj M.obj) := by
  let : Module.Finite Rᵐᵒᵖ M.obj := M.property
  let N := (ModuleCat.restrictScalars (RingEquiv.toOpposite R).toRingHom).obj M.obj
  let : Module.Finite R N := finite_restrictScalars (RingEquiv.toOpposite R) M.obj
  let : Module.Finite (Localization S) (N.localizedModule S) :=
    Module.Finite.of_isLocalizedModule S (N.localizedModuleMkLinearMap S)
  exact finite_restrictScalars (RingEquiv.toOpposite (Localization S)).symm (N.localizedModule S)

set_option linter.checkUnivs false in
def LocalizationType :=
  ∀ (R : Type u) [CommRing R] [Small.{v} R] (S : Submonoid R),
    FiniteModules.{u, v} R ⥤ FiniteModules.{u, v} (Localization S)

noncomputable abbrev localizationValue : LocalizationType.{u, v} :=
  fun R _ _ S =>
    (C02Modules.finiteRightModulePropertyValue (Localization S)).lift
      (C02Modules.inclusionValue R ⋙ ambientLocalizationValue R S)
      (finite_ambientLocalization R S)

def LocalizationExact : Prop :=
  ∀ {R : Type u} [CommRing R] [Small.{v} R] (S : Submonoid R) [IsNoetherianRing R],
    PreservesFiniteLimits (localizationValue R S) ∧
      PreservesFiniteColimits (localizationValue R S)

def LocalizationKernel : Prop :=
  ∀ {R : Type u} [CommRing R] (S : Submonoid R) [Small.{v} R],
    torsionPropertyValue R S = (localizationValue R S).kernel

def TorsionSerre : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [Small.{v} R] (S : Submonoid R),
    ∃ ab : Abelian (FiniteModules.{u, v} R),
      let : Abelian (FiniteModules.{u, v} R) := ab
      (torsionPropertyValue.{u, v} R S).IsSerreClass

def TorsionAbelianWithInheritedExactStructure : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [Small.{v} R] (S : Submonoid R),
    let T := torsionCategoryValue.{u, v} R S
    ∃ ab : Abelian T,
      let : Abelian T := ab
      let : HasFiniteProducts T := ab.has_finite_products
      let : HasFiniteBiproducts T := HasFiniteBiproducts.of_hasFiniteProducts
      ∃ A : ExactStructureData T,
        ∀ K : ShortComplex T,
          (A.IsConflation K ↔ K.ShortExact) ∧
          (A.IsConflation K ↔ (K.map (torsionInclusionValue.{u, v} R S)).ShortExact)

end KTheoryFoundations.Specs.D05Torsion
