import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ProjectiveModuleCategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Small exact models of right modules

The comparison functors realize the finite free quotients. To find a
presentation for a given module, choose a surjection from a finite free
module and take its kernel.
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations

open Specs.C02SmallModels (QuotientPresentation quotientModule)

variable (R : Type u) [Ring R]

abbrev SmallFiniteModule : Type u := Specs.C02SmallModels.SmallFiniteModule R
abbrev SmallFiniteProjective : Type u := Specs.C02SmallModels.SmallFiniteProjective R

abbrev SmallFiniteModule.comparison :
    SmallFiniteModule R ⥤ FiniteModuleCategory.{u, max u v} R :=
  Specs.C02SmallModels.moduleComparison.{u, v} R

abbrev SmallFiniteProjective.comparison :
    SmallFiniteProjective R ⥤ FiniteProjective.{u, max u v} R :=
  Specs.C02SmallModels.projectiveComparison.{u, v} R

private theorem exists_quotient_equiv (M : ModuleCat.{v} Rᵐᵒᵖ)
    [Module.Finite Rᵐᵒᵖ M] :
    ∃ P : QuotientPresentation R, Nonempty (quotientModule R P ≃ₗ[Rᵐᵒᵖ] M) := by
  obtain ⟨n, q, hq⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let columns : (Fin n → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → Rᵐᵒᵖ) :=
    LinearEquiv.piCongrRight (fun _ => MulOpposite.opLinearEquiv Rᵐᵒᵖ)
  let f : (Fin n → R) →ₗ[Rᵐᵒᵖ] M :=
    q.comp columns.toLinearMap
  exact ⟨⟨n, f.ker⟩, ⟨f.quotKerEquivOfSurjective
    (hq.comp columns.surjective)⟩⟩

instance SmallFiniteModule.comparison_isEquivalence :
    (SmallFiniteModule.comparison.{u, v} R).IsEquivalence where
  essSurj := ⟨fun M => by
    let : Module.Finite Rᵐᵒᵖ M.obj := M.property
    obtain ⟨P, ⟨e⟩⟩ := exists_quotient_equiv R M.obj
    exact ⟨P, ⟨ObjectProperty.isoMk (finiteRightModuleProperty R)
      (ULift.moduleEquiv.trans e).toModuleIso⟩⟩⟩

instance SmallFiniteProjective.comparison_isEquivalence :
    (SmallFiniteProjective.comparison.{u, v} R).IsEquivalence where
  essSurj := ⟨fun M => by
    let : Module.Finite Rᵐᵒᵖ M.obj := M.property.1
    let : Module.Projective Rᵐᵒᵖ M.obj := M.property.2
    obtain ⟨P, ⟨e⟩⟩ := exists_quotient_equiv R M.obj
    let Q : SmallFiniteProjective R := ⟨P, Module.Projective.of_equiv' e.symm⟩
    exact ⟨Q, ⟨ObjectProperty.isoMk (IsFiniteProjective R)
      (ULift.moduleEquiv.trans e).toModuleIso⟩⟩⟩

instance FiniteModuleCategory.essentiallySmall :
    EssentiallySmall.{u} (FiniteModuleCategory.{u, v} R) := by
  let F := (finiteRightModuleProperty.{u, max u v} R).lift
    (FiniteModuleCategory.inclusion.{u, v} R ⋙ ModuleCat.uliftFunctor.{u} Rᵐᵒᵖ)
    (fun M => by
      let : Module.Finite Rᵐᵒᵖ M.obj := M.property
      change Module.Finite Rᵐᵒᵖ (ULift.{u} M.obj)
      exact Module.Finite.of_surjective ULift.moduleEquiv.symm.toLinearMap
        ULift.moduleEquiv.symm.surjective)
  let : EssentiallySmall.{u} (FiniteModuleCategory.{u, max u v} R) :=
    EssentiallySmall.mk' (SmallFiniteModule.comparison.{u, v} R).asEquivalence.symm
  exact essentiallySmall_of_fully_faithful F

instance FiniteProjective.essentiallySmall :
    EssentiallySmall.{u} (FiniteProjective.{u, v} R) := by
  let F := (IsFiniteProjective.{u, max u v} R).lift
    (FiniteProjective.inclusion.{u, v} R ⋙ ModuleCat.uliftFunctor.{u} Rᵐᵒᵖ)
    (fun M => by
      let : Module.Finite Rᵐᵒᵖ M.obj := M.property.1
      let : Module.Projective Rᵐᵒᵖ M.obj := M.property.2
      change Module.Finite Rᵐᵒᵖ (ULift.{u} M.obj) ∧ Module.Projective Rᵐᵒᵖ (ULift.{u} M.obj)
      exact ⟨Module.Finite.of_surjective ULift.moduleEquiv.symm.toLinearMap
        ULift.moduleEquiv.symm.surjective, inferInstance⟩)
  let : EssentiallySmall.{u} (FiniteProjective.{u, max u v} R) :=
    EssentiallySmall.mk' (SmallFiniteProjective.comparison.{u, v} R).asEquivalence.symm
  exact essentiallySmall_of_fully_faithful F

private theorem splitting_iff_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (S : ShortComplex C) : Nonempty S.Splitting ↔ Nonempty (S.map F).Splitting := by
  let e := F.asEquivalence
  let : e.functor.Additive := (inferInstance : F.Additive)
  let : F.inv.Additive := e.inverse_additive
  constructor
  · rintro ⟨s⟩
    exact ⟨s.map F⟩
  · rintro ⟨s⟩
    exact ⟨(s.map F.inv).ofIso (S.mapNatIso e.unitIso.symm)⟩

private theorem shortExact_iff_map {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    (S : ShortComplex C) : S.ShortExact ↔ (S.map F).ShortExact := by
  let e := F.asEquivalence
  let : e.functor.Additive := (inferInstance : F.Additive)
  let : F.inv.Additive := e.inverse_additive
  constructor
  · intro h
    exact h.map_of_exact F
  · intro h
    exact ShortComplex.shortExact_of_iso (S.mapNatIso e.unitIso.symm)
      (h.map_of_exact F.inv)

instance SmallFiniteModule.hasFiniteProducts : HasFiniteProducts (SmallFiniteModule R) where
  out _ := Adjunction.hasLimitsOfShape_of_equivalence (SmallFiniteModule.comparison.{u, 0} R)

instance SmallFiniteProjective.hasFiniteProducts :
    HasFiniteProducts (SmallFiniteProjective R) := by
  have : HasFiniteBiproducts (FiniteProjective.{u, u} R) :=
    (FiniteProjective.exactStructure_exists R).choose
  exact ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence
    (SmallFiniteProjective.comparison.{u, 0} R)⟩

instance SmallFiniteModule.hasFiniteBiproducts : HasFiniteBiproducts (SmallFiniteModule R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

instance SmallFiniteProjective.hasFiniteBiproducts :
    HasFiniteBiproducts (SmallFiniteProjective R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

noncomputable instance SmallFiniteModule.abelian [IsNoetherianRing Rᵐᵒᵖ] :
    Abelian (SmallFiniteModule R) :=
  abelianOfEquivalence (SmallFiniteModule.comparison.{u, 0} R)

/-- The split structure on the fixed model of finite projectives. -/
noncomputable def SmallFiniteProjective.exactStructure : ExactStructure (SmallFiniteProjective R) :=
  ExactStructure.splitExactStructure _

/-- The usual structure on the fixed model of finite modules over a right Noetherian ring. -/
noncomputable def SmallFiniteModule.exactStructure [IsNoetherianRing Rᵐᵒᵖ] :
    ExactStructure (SmallFiniteModule R) :=
  ExactStructure.abelianExactStructure _

theorem SmallFiniteProjective.exactModel : Specs.C02SmallModels.ProjectiveExactModel.{u, v} := by
  intro R _
  let F := SmallFiniteProjective.comparison.{u, v} R
  let : F.IsEquivalence := inferInstance
  let : F.Additive := inferInstance
  let : F.asEquivalence.functor.Additive := (inferInstance : F.Additive)
  let : F.inv.Additive := F.asEquivalence.inverse_additive
  obtain ⟨h, B, hB⟩ := FiniteProjective.exactStructure_exists.{u, max u v} R
  let A := SmallFiniteProjective.exactStructure R
  refine ⟨inferInstance, inferInstance, h, A, B, ?_, hB, ?_, ?_⟩
  · intro S
    exact ⟨Iff.rfl, (splitting_iff_map F S).trans
      (((hB (S.map F)).1).symm.trans ((hB (S.map F)).2))⟩
  · refine ⟨inferInstance, fun {S} hS => (hB (S.map F)).1.mpr ?_⟩
    exact (splitting_iff_map F S).mp hS
  · exact ⟨inferInstance, fun {T} hT => (splitting_iff_map F.inv T).mp ((hB T).1.mp hT)⟩

theorem SmallFiniteModule.exactModel : Specs.C02SmallModels.ModuleExactModel.{u, v} := by
  intro R _ _
  let F := SmallFiniteModule.comparison.{u, v} R
  let : F.IsEquivalence := inferInstance
  let : F.Additive := inferInstance
  let : F.asEquivalence.functor.Additive := (inferInstance : F.Additive)
  let : F.inv.Additive := F.asEquivalence.inverse_additive
  let A := SmallFiniteModule.exactStructure R
  let B := FiniteModuleCategory.exactStructure.{u, max u v} R
  refine ⟨inferInstance, inferInstance, inferInstance, A, B, ?_, ?_, ?_, ?_⟩
  · intro S
    exact ⟨Iff.rfl, (shortExact_iff_map F S).trans
      (FiniteModuleCategory.shortExact_iff_map R (S.map F))⟩
  · intro T
    exact ⟨Iff.rfl, FiniteModuleCategory.isConflation_iff R T⟩
  · exact ⟨inferInstance, fun {S} hS => (shortExact_iff_map F S).mp hS⟩
  · exact ⟨inferInstance, fun {T} hT => (shortExact_iff_map F.inv T).mp hT⟩

end KTheoryFoundations
