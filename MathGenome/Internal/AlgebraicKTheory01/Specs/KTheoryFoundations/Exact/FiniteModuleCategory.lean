import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StandardExactStructures
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Finitely generated right modules (C02)
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.C02Modules

set_option linter.checkUnivs false in
def FiniteRightModulePropertyType :=
  ∀ (R : Type u) [Ring R], ObjectProperty (ModuleCat.{v} Rᵐᵒᵖ)

abbrev finiteRightModulePropertyValue : FiniteRightModulePropertyType.{u, v} :=
  fun R _ M => Module.Finite Rᵐᵒᵖ M

set_option linter.checkUnivs false in
def FiniteModuleCategoryType :=
  ∀ (R : Type u) [Ring R], Type (max (v + 1) u)

abbrev finiteModuleCategoryValue : FiniteModuleCategoryType.{u, v} :=
  fun R _ => (finiteRightModulePropertyValue.{u, v} R).FullSubcategory

set_option linter.checkUnivs false in
def InclusionType :=
  ∀ (R : Type u) [Ring R], finiteModuleCategoryValue.{u, v} R ⥤ ModuleCat.{v} Rᵐᵒᵖ

abbrev inclusionValue : InclusionType.{u, v} :=
  fun R _ => (finiteRightModulePropertyValue.{u, v} R).ι

def ClosedUnderQuotients : Prop :=
  ∀ (R : Type u) [Ring R], (finiteRightModulePropertyValue.{u, v} R).IsClosedUnderQuotients

/-- Finite products in modules are also finite sums, including the empty sum. -/
def ClosedUnderFiniteSums : Prop :=
  ∀ (R : Type u) [Ring R], (finiteRightModulePropertyValue.{u, v} R).IsClosedUnderFiniteProducts

def ClosedUnderExtensions : Prop :=
  ∀ (R : Type u) [Ring R], (finiteRightModulePropertyValue.{u, v} R).IsClosedUnderExtensions

def ClosedUnderSubobjects : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    (finiteRightModulePropertyValue.{u, v} R).IsClosedUnderSubobjects

/-- Kernels and cokernels of maps of finite modules are computed in all modules. -/
def InheritsKernelsAndCokernels : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
      {X Y : finiteModuleCategoryValue.{u, v} R} (f : X ⟶ Y),
    PreservesLimit (parallelPair f 0) (inclusionValue R) ∧
      PreservesColimit (parallelPair f 0) (inclusionValue R)


/-- The usual abelian exact structure agrees with short exactness in all right modules. -/
def AbelianWithInheritedExactStructure : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    let E := finiteModuleCategoryValue.{u, v} R
    ∃ ab : Abelian E,
      letI : HasFiniteProducts E := ab.has_finite_products
      letI : HasFiniteBiproducts E := HasFiniteBiproducts.of_hasFiniteProducts
      ∃ A : ExactStructureData E,
        ∀ S : ShortComplex E,
          (A.IsConflation S ↔ S.ShortExact) ∧
            (A.IsConflation S ↔ (S.map (inclusionValue R)).ShortExact)

end KTheoryFoundations.Specs.C02Modules
