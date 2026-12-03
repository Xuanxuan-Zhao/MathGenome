import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ProjectiveModuleCategory
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.CategoryTheory.EssentiallySmall

/-!
# Small models for finite right modules and finite projectives

An object of the finite-module model consists of a rank and a submodule of
the corresponding free right module. Morphisms are the linear maps of
the quotients. Different presentations of isomorphic modules remain
different objects.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.C02SmallModels

variable (R : Type u) [Ring R]

/-- The presentations range over all submodules, for every finite rank. -/
abbrev QuotientPresentation : Type u :=
  Σ n : ℕ, Submodule Rᵐᵒᵖ (Fin n → R)

/-- Interpret a presentation as a quotient right module in the ring universe. -/
abbrev quotientModule (P : QuotientPresentation R) : ModuleCat.{u} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ ((Fin P.1 → R) ⧸ P.2)

abbrev SmallFiniteModule : Type u :=
  InducedCategory (ModuleCat.{u} Rᵐᵒᵖ) (quotientModule R)

abbrev realizeModule : SmallFiniteModule R ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  inducedFunctor (quotientModule R)

/-- The full subcategory on the presentations whose quotient is projective. -/
abbrev projectiveProperty : ObjectProperty (SmallFiniteModule R) :=
  fun P => Module.Projective Rᵐᵒᵖ (quotientModule R P)

abbrev SmallFiniteProjective : Type u := (projectiveProperty R).FullSubcategory

abbrev realizeProjective : SmallFiniteProjective R ⥤ ModuleCat.{u} Rᵐᵒᵖ :=
  (projectiveProperty R).ι ⋙ realizeModule R

/-- A quotient of the finite free right module is finitely generated. -/
theorem quotientModule_finite (P : QuotientPresentation R) :
    Module.Finite Rᵐᵒᵖ (quotientModule R P) :=
  letI : Module.Finite Rᵐᵒᵖ (Fin P.1 → R) := (Specs.freeColumns R P.1).property.1
  Module.Finite.of_surjective P.2.mkQ P.2.mkQ_surjective

/-- Realize the quotient in any carrier universe containing the ring universe. -/
abbrev moduleComparison :
    SmallFiniteModule R ⥤ C02Modules.finiteModuleCategoryValue.{u, max u v} R :=
  (C02Modules.finiteRightModulePropertyValue R).lift
    (realizeModule R ⋙ ModuleCat.uliftFunctor.{v} Rᵐᵒᵖ) (fun P => by
      let := quotientModule_finite R P
      change Module.Finite Rᵐᵒᵖ (ULift.{v} (quotientModule R P))
      exact Module.Finite.of_surjective ULift.moduleEquiv.symm.toLinearMap
        ULift.moduleEquiv.symm.surjective)

/-- The projective comparison realizes the same quotients with their projectivity proofs. -/
abbrev projectiveComparison :
    SmallFiniteProjective R ⥤ Specs.FiniteProjective.{u, max u v} R :=
  (Specs.IsFiniteProjective R).lift
    (realizeProjective R ⋙ ModuleCat.uliftFunctor.{v} Rᵐᵒᵖ) (fun P => by
      let : Module.Projective Rᵐᵒᵖ (quotientModule R P.obj) := P.property
      exact ⟨((moduleComparison.{u, v} R).obj P.obj).property, inferInstanceAs
        (Module.Projective Rᵐᵒᵖ (ULift.{v} (quotientModule R P.obj)))⟩)

abbrev SmallFiniteModuleType := ∀ (R : Type u) [Ring R], Type u
abbrev SmallFiniteProjectiveType := ∀ (R : Type u) [Ring R], Type u

set_option linter.checkUnivs false in
abbrev ModuleComparisonType :=
  ∀ (R : Type u) [Ring R],
    SmallFiniteModule R ⥤ C02Modules.finiteModuleCategoryValue.{u, max u v} R

set_option linter.checkUnivs false in
abbrev ProjectiveComparisonType :=
  ∀ (R : Type u) [Ring R],
    SmallFiniteProjective R ⥤ Specs.FiniteProjective.{u, max u v} R

/-- The fixed comparison is fully faithful and essentially surjective. -/
def ModuleComparisonIsEquivalence : Prop :=
  ∀ (R : Type u) [Ring R], (moduleComparison.{u, v} R).IsEquivalence

/-- The fixed comparison of projectives is fully faithful and essentially surjective. -/
def ProjectiveComparisonIsEquivalence : Prop :=
  ∀ (R : Type u) [Ring R], (projectiveComparison.{u, v} R).IsEquivalence

/-- The smallness claim also covers carrier universes smaller than the ring universe. -/
def FiniteModulesEssentiallySmall : Prop :=
  ∀ (R : Type u) [Ring R],
    EssentiallySmall.{u} (C02Modules.finiteModuleCategoryValue.{u, v} R)

def FiniteProjectivesEssentiallySmall : Prop :=
  ∀ (R : Type u) [Ring R], EssentiallySmall.{u} (Specs.FiniteProjective.{u, v} R)

/-- The split structure and its ambient characterization transport to the fixed
projective model. The comparison and its chosen inverse are exact. -/
def ProjectiveExactModel : Prop :=
  ∀ (R : Type u) [Ring R],
    let F := projectiveComparison.{u, v} R
    ∃ e : F.IsEquivalence,
      letI := e
      ∃ (h : HasFiniteBiproducts (SmallFiniteProjective R))
        (k : HasFiniteBiproducts (Specs.FiniteProjective.{u, max u v} R)),
        letI := h
        letI := k
        ∃ (A : ExactStructureData (SmallFiniteProjective R))
          (B : ExactStructureData (Specs.FiniteProjective.{u, max u v} R)),
          (∀ S : ShortComplex (SmallFiniteProjective R),
            (A.IsConflation S ↔ Nonempty S.Splitting) ∧
            (A.IsConflation S ↔ (S.map (F ⋙ Specs.inclusion R)).ShortExact)) ∧
          (∀ T : ShortComplex (Specs.FiniteProjective.{u, max u v} R),
            (B.IsConflation T ↔ Nonempty T.Splitting) ∧
            (B.IsConflation T ↔ (T.map (Specs.inclusion R)).ShortExact)) ∧
          C01.isExactFunctorValue A B F ∧ C01.isExactFunctorValue B A F.inv

/-- Over a right Noetherian ring, the fixed finite-module model is abelian and
its usual exact structure agrees with the ambient short exact sequences.
The comparison and its chosen inverse are exact for the usual structures. -/
def ModuleExactModel : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    let D := C02Modules.finiteModuleCategoryValue.{u, max u v} R
    let F := moduleComparison.{u, v} R
    ∃ e : F.IsEquivalence,
      letI := e
      ∃ (a : Abelian (SmallFiniteModule R)) (b : Abelian D),
        letI := a
        letI := b
        letI : HasFiniteProducts (SmallFiniteModule R) := a.has_finite_products
        letI : HasFiniteProducts D := b.has_finite_products
        letI : HasFiniteBiproducts (SmallFiniteModule R) :=
          HasFiniteBiproducts.of_hasFiniteProducts
        letI : HasFiniteBiproducts D := HasFiniteBiproducts.of_hasFiniteProducts
        ∃ (A : ExactStructureData (SmallFiniteModule R)) (B : ExactStructureData D),
          (∀ S : ShortComplex (SmallFiniteModule R),
            (A.IsConflation S ↔ S.ShortExact) ∧
            (A.IsConflation S ↔ (S.map (F ⋙ C02Modules.inclusionValue R)).ShortExact)) ∧
          (∀ T : ShortComplex D,
            (B.IsConflation T ↔ T.ShortExact) ∧
            (B.IsConflation T ↔ (T.map (C02Modules.inclusionValue R)).ShortExact)) ∧
          C01.isExactFunctorValue A B F ∧ C01.isExactFunctorValue B A F.inv

end KTheoryFoundations.Specs.C02SmallModels
