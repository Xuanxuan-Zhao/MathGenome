import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Adams
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Theories
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.StableCones

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.Adams
universe u
set_option maxHeartbeats 1000000

abbrev Triangle : AdamsSpec.TriangleType.{u} := @AdamsSpec.Triangle.{u}
abbrev smash : AdamsSpec.smashType.{u} := @AdamsSpec.smash.{u}
abbrev right : AdamsSpec.rightType.{u} := @AdamsSpec.right.{u}
abbrev sphere : AdamsSpec.sphereType.{u} := @AdamsSpec.sphere.{u}
abbrev unit : AdamsSpec.unitType.{u} := @AdamsSpec.unit.{u}
abbrev insert : AdamsSpec.insertType.{u} := @AdamsSpec.insert.{u}
abbrev Fiber : AdamsSpec.FiberType.{u} := @AdamsSpec.FiberValue.{u}
abbrev stage : AdamsSpec.stageType.{u} := @AdamsSpec.stage.{u}
abbrev layer : AdamsSpec.layerType.{u} := @AdamsSpec.layer.{u}
abbrev step : AdamsSpec.stepType.{u} := @AdamsSpec.step.{u}
abbrev Resolution : AdamsSpec.ResolutionType.{u} := @AdamsSpec.ResolutionValue.{u}
abbrev toInput : AdamsSpec.toInputType.{u} := @AdamsSpec.toInput.{u}
abbrev Quotients : AdamsSpec.QuotientsType.{u} := @AdamsSpec.QuotientsValue.{u}
abbrev Completion : AdamsSpec.CompletionType.{u} := @AdamsSpec.CompletionValue.{u}
abbrev group : AdamsSpec.groupType.{u} := @AdamsSpec.group.{u}
abbrev E₁ : AdamsSpec.E₁Type.{u} := @AdamsSpec.E₁.{u}
abbrev destination : AdamsSpec.destinationType := @AdamsSpec.destination
abbrev filtration : AdamsSpec.filtrationType.{u} := @AdamsSpec.filtration.{u}
abbrev derivedVanishes : AdamsSpec.derivedVanishesType.{u} := @AdamsSpec.derivedVanishes.{u}
abbrev descend : AdamsSpec.descendType.{u} := @AdamsSpec.descend.{u}
abbrev permanent : AdamsSpec.permanentType.{u} := @AdamsSpec.permanent.{u}
abbrev StrongConvergence : AdamsSpec.StrongConvergenceType.{u} := @AdamsSpec.StrongConvergence.{u}
abbrev A : AdamsSpec.AType.{u} := @AdamsSpec.A.{u}
abbrev Gamma : AdamsSpec.GammaType.{u} := @AdamsSpec.Gamma.{u}
abbrev M : AdamsSpec.MType.{u} := @AdamsSpec.M.{u}
abbrev etaL : AdamsSpec.etaLType.{u} := @AdamsSpec.etaL.{u}
abbrev etaR : AdamsSpec.etaRType.{u} := @AdamsSpec.etaR.{u}
abbrev counit : AdamsSpec.counitType.{u} := @AdamsSpec.counit.{u}
abbrev coaction : AdamsSpec.coactionType.{u} := @AdamsSpec.coaction.{u}
abbrev coproduct : AdamsSpec.coproductType.{u} := @AdamsSpec.coproduct.{u}
abbrev Word : AdamsSpec.WordType.{u} := @AdamsSpec.WordValue.{u}
abbrev internalDegree : AdamsSpec.internalDegreeType.{u} := @AdamsSpec.internalDegree.{u}
abbrev cobarObject : AdamsSpec.cobarObjectType.{u} := @AdamsSpec.cobarObject.{u}
abbrev degeneracy : AdamsSpec.degeneracyType.{u} := @AdamsSpec.degeneracy.{u}
abbrev normalized : AdamsSpec.normalizedType.{u} := @AdamsSpec.normalized.{u}

open Functor IndexGeometry.TOP05.Sequential TheoriesSpec OrthogonalComparison OrthogonalSpec

local instance : localizeSpectrum.{u}.IsLocalization stableEquivalences :=
  inferInstanceAs (stableEquivalences.{u}.Q.IsLocalization stableEquivalences)

private def onSequential (P : Presentation.{u}) (j : ℤ) :
    (localizeSpectrum ⋙ P.comparison.functor) ⋙ homotopy j ≅ stableGroupFunctor j := by
  let S := stableGroupFunctor.{u} j
  have hS : stableEquivalences.IsInvertedBy S := fun _ _ _ h => h j
  let H := Localization.lift S hS localizeSpectrum
  let e : localizeSpectrum ⋙ H ≅ S := Localization.fac S hS localizeSpectrum
  let G := P.comparison.inverse ⋙ H
  letI : Localization.Lifting orthQ orthWeak (restriction ⋙ S) G :=
    ⟨(Functor.associator _ _ _).symm ≪≫ isoWhiskerRight P.restricts.some H ≪≫
      Functor.associator _ _ _ ≪≫ isoWhiskerLeft restriction e⟩
  letI : Localization.Lifting orthQ orthWeak (restriction ⋙ S) (homotopy j) :=
    ⟨Theories.homotopyOnRepresentative j⟩
  let i := Localization.liftNatIso orthQ orthWeak (restriction ⋙ S) (restriction ⋙ S)
    (homotopy j) G (Iso.refl _)
  exact isoWhiskerLeft (localizeSpectrum ⋙ P.comparison.functor) i ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft localizeSpectrum
      ((Functor.associator _ _ _).symm ≪≫
       isoWhiskerRight P.comparison.unitIso.symm H ≪≫ Functor.leftUnitor H) ≪≫ e

private theorem transportExact {A B C A' B' C' : AddCommGrpCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C) (f' : A' ⟶ B') (g' : B' ⟶ C')
    (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = b.hom ≫ g')
    (h : Function.Exact f' g') : Function.Exact f g := by
  intro x
  have eq (y : A) : b.hom (f y) = f' (a.hom y) :=
    ConcreteCategory.congr_hom hf y
  have eg : c.hom (g x) = g' (b.hom x) := ConcreteCategory.congr_hom hg x
  constructor
  · intro hx
    rw [hx, map_zero] at eg
    obtain ⟨y,hy⟩ := (h _).mp eg.symm
    refine ⟨a.inv y, ?_⟩
    apply b.addCommGroupIsoToAddEquiv.injective
    change b.hom _ = b.hom _
    rw [eq, show a.hom (a.inv y) = y from a.addCommGroupIsoToAddEquiv.apply_symm_apply y, hy]
  · rintro ⟨y,hy⟩
    have hz := (h (b.hom x)).mpr ⟨a.hom y, (eq y).symm.trans (congrArg b.hom hy)⟩
    apply c.addCommGroupIsoToAddEquiv.injective
    change c.hom _ = c.hom _
    rw [map_zero, eg, hz]

theorem triangleExact {P : Presentation.{u}} {A B C : Ho.{u}}
    {f : A ⟶ B} {g : B ⟶ C} (h : AdamsSpec.Triangle P f g) (j : ℤ) :
    Function.Exact ((homotopy j).map f) ((homotopy j).map g) := by
  obtain ⟨D,F,k,a,b,c,hf,hg⟩ := h
  let H := homotopy.{u} j
  let L := localizeSpectrum ⋙ P.comparison.functor
  let e := onSequential P j
  refine transportExact _ _ ((stableGroupFunctor j).map k)
    ((stableGroupFunctor j).map (convenientCofiberInclusion k))
    (H.mapIso a ≪≫ e.app D) (H.mapIso b ≪≫ e.app F)
    (H.mapIso c ≪≫ e.app _) ?_ ?_ ?_
  · change H.map f ≫ H.map b.hom ≫ e.hom.app F =
      (H.map a.hom ≫ e.hom.app D) ≫ _
    rw [← Category.assoc, ← H.map_comp, hf, H.map_comp, Category.assoc,
      Category.assoc, ← e.hom.naturality k]
    rfl
  · change H.map g ≫ H.map c.hom ≫ e.hom.app _ =
      (H.map b.hom ≫ e.hom.app F) ≫ _
    rw [← Category.assoc, ← H.map_comp, hg, H.map_comp, Category.assoc,
      Category.assoc, ← e.hom.naturality (convenientCofiberInclusion k)]
    rfl
  · obtain ⟨hs,hseq,_⟩ := StableCones.exactness.{u}
    have he := ((hseq k).2 (j-1)).1
    rw [sub_add_cancel] at he
    exact he

theorem filtrationImage : AdamsSpec.imageFormula.{u} := by
  intro P E R F X D T L h j s x
  let H := homotopy.{u} j
  let e := H.mapIso (asIso L.compare)
  have he := triangleExact (T.cofiber s) j
  have he' := transportExact (H.map (AdamsSpec.toInput D s ≫ L.compare))
    (H.map (L.into ≫ L.pr s)) _ _ (Iso.refl _) e.symm (Iso.refl _) (by
      change H.map (_ ≫ _) ≫ e.inv = 𝟙 _ ≫ _
      rw [H.map_comp, Category.assoc, Category.id_comp]
      change H.map _ ≫ e.hom ≫ e.inv = _
      rw [e.hom_inv_id, Category.comp_id]) (by
      change _ ≫ 𝟙 _ = e.inv ≫ H.map (T.q s)
      rw [Category.comp_id, ← L.compatible s, H.map_comp L.compare]
      change _ = e.inv ≫ e.hom ≫ _
      rw [e.inv_hom_id_assoc]) he
  exact he' x

end IndexGeometry.TOP05.Adams
