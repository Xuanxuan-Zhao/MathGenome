import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineAcyclicity
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open SchemeFoundations
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open LinearAlgebraicGroups.Specs.OrderedCechComparison (groundRingHomOpen)
open scoped AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.ZCoh

theorem degreeZero : Specs.GeoVolumeTwo.ZCoh.degreeZero.{u} := by
  refine ⟨DerivedSchemeSections.degreeZero, ?_⟩
  intro A X p U
  obtain ⟨e, he⟩ := DerivedSchemeSections.degreeZero.1 U
  exact ⟨Functor.isoWhiskerRight e (DerivedSchemeSections.baseScalars p U),
    congrArg (fun t => Functor.whiskerRight t (DerivedSchemeSections.baseScalars p U)) he⟩

theorem boundaries : Specs.GeoVolumeTwo.ZCoh.boundaries.{u} :=
  ⟨DerivedSchemeSections.cohomologyLongExact, DerivedSchemeSections.forgetCoefficients⟩

theorem localDescription : Specs.GeoVolumeTwo.ZCoh.localDescription.{u} :=
  ⟨DerivedSchemeSections.openComparison, DerivedSchemeSections.localEvaluation,
   DerivedSchemeSections.localSheafification⟩

theorem cech : Specs.GeoVolumeTwo.ZCoh.cech.{u} :=
  ⟨AffineCoverCohomology.affineIntersections, AffineCoverCohomology.cechBounded,
   AffineCoverCohomology.affineCoverComparison⟩

theorem acyclicity : Specs.GeoVolumeTwo.ZCoh.acyclicity.{u} :=
  ⟨AffineAcyclicity.affineAcyclicity, AffineAcyclicity.affinePushforwardAcyclicity⟩

theorem affineComparison : Specs.GeoVolumeTwo.ZCoh.affineComparison.{u} := by
  intro X Y f _ U
  obtain ⟨L, _, h, _⟩ := AcyclicPushforwardCohomology.leray f U
  exact ⟨L, fun F hF => h F (@acyclicity.2 X Y f _ F hF)⟩

open private homologyMap_mul cohomologyBaseChange_of_cover from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticCohomologyBaseChange

private lemma multiply_natural {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (a : A) {F G : X.Modules} (f : F ⟶ G) :
    f ≫ multiply (Over.mk p) a G = multiply (Over.mk p) a F ≫ f := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact (Scheme.Modules.Hom.app_smul f (groundRingHomOpen (Over.mk p) U a) x).symm

set_option backward.isDefEq.respectTransparency false in
theorem scalarAction : Specs.GeoVolumeTwo.ZCoh.scalarAction.{u} := by
  intro A X p U F a q
  let I := injectiveResolution F
  let t : I.cocomplex ⟶ I.cocomplex :=
    { f := fun i => multiply (Over.mk p) a (I.cocomplex.X i)
      comm' := fun i j _ => (multiply_natural p a (I.cocomplex.d i j)).symm }
  let S := DerivedSchemeSections.sections U
  let C := (S.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let r : Γ(X, U) := groundRingHomOpen (Over.mk p) U a
  have ht : (S.mapHomologicalComplex (.up ℕ)).map t = r • 𝟙 C := by
    ext i x
    rfl
  have hm : (S.rightDerived q).map (multiply (Over.mk p) a F) =
      r • 𝟙 ((S.rightDerived q).obj F) := by
    apply (cancel_mono (I.isoRightDerivedObj S q).hom).mp
    rw [InjectiveResolution.isoRightDerivedObj_hom_naturality (multiply (Over.mk p) a F) I I t
      (multiply_natural p a (I.ι.f 0)) S q]
    change _ ≫ homologyMap ((S.mapHomologicalComplex (.up ℕ)).map t) q = _
    rw [ht, homologyMap_mul]
    ext x
    exact (map_smul (I.isoRightDerivedObj S q).hom.hom r x).symm
  unfold r at hm
  rw [Specs.SchemeFoundations.AffineCoverCohomology.groundRingHomOpen_eq] at hm
  change (DerivedSchemeSections.baseScalars p U).map ((S.rightDerived q).map _) = _
  rw [hm]
  rfl

section Principal
open CategoryTheory.Functor Opposite TopologicalSpace
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.SeparatedCohomologyLocalization
open private localizedAdjoint localized_of_square openPullbackResolution openUnitLift
  openUnitLift_comm baseTopIso evalMap evalRestriction pushforwardRestrictionIso
  openUnitIsoOnImage res directImagePresheaf evalResolutionIso evalResolutionIso_res from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization

/- The argument of SeparatedCohomologyLocalization.restrictionLocalizes
with the flat comparison provided by the given cover. Separatedness was
used there to find a cover, and is unnecessary for the resolution square. -/
set_option backward.isDefEq.respectTransparency false in
private theorem coverLocalizes {A : CommRingCat.{u}} (X : GeoVolumeTwo.SchemeOverRing A)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.left.Opens)
    (hU : IsFiniteAffineCover U) (F : X.left.Modules) [F.IsQuasicoherent]
    (a : A) (q : ℕ) :
    IsLocalizedModule.Away a
      ((basePresheaf (localCohomology X.hom F q)).map (PrimeSpectrum.basicOpen a).leTop.op).hom := by
  let B := Localization.Away a
  let φ := algebraMap A B
  let D : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let p := X.hom
  let Y := (changeBase φ).obj X
  let j := fibreProjection φ X
  let hf := fibreProjection_over φ X
  let η := (Scheme.Modules.pullbackPushforwardAdjunction j).unit
  let R := ModuleCat.restrictScalars φ
  let g := Spec.map (CommRingCat.ofHom φ)
  let : IsOpenImmersion g := by dsimp [g, φ, B]; infer_instance
  let : IsOpenImmersion j := MorphismProperty.pullback_fst _ _ (inferInstanceAs (IsOpenImmersion g))
  have hj : j.opensRange = p ⁻¹ᵁ D := by
    change (pullback.fst p g).opensRange = _
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.opensRange_localizationAway]
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B (.powers a))
  obtain ⟨e, he⟩ := cohomologyBaseChange_of_cover φ X F U hφ hU q
  let m := (ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom
  have hm : IsLocalizedModule.Away a m.hom := localizedAdjoint a _ _ e
  let I := injectiveResolution F
  let J := openPullbackResolution j I
  let l := openUnitLift j I
  let K := I.cocomplex
  let T := ((Scheme.Modules.pushforward j).mapHomologicalComplex (.up ℕ)).obj J.cocomplex
  let r := D.leTop
  have hl : m = derivedMapOfLift φ j hf I J l q := (he I J).2 l (openUnitLift_comm j I)
  let topIso := Functor.mapHomologicalComplexCompIso (baseTopIso p) (.up ℕ)
  let pushIso :
      ((sectionsFunctor X).mapHomologicalComplex (.up ℕ)).obj T ≅
        (R.mapHomologicalComplex (.up ℕ)).obj
          (((sectionsFunctor Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) :=
    Hom.isoOfComponents (fun n => (pushforwardSectionsIso φ j hf).app (J.cocomplex.X n))
      (fun i k _ => ((pushforwardSectionsIso φ j hf).hom.naturality (J.cocomplex.d i k)).symm)
  let es := I.isoRightDerivedObj (sectionsFunctor X) q
  let et := (restrictCohomologyIso φ
      (((sectionsFunctor Y).mapHomologicalComplex (.up ℕ)).obj J.cocomplex) q).symm ≪≫
    R.mapIso (J.isoRightDerivedObj (sectionsFunctor Y) q).symm
  let u := homologyMapIso (topIso.app K) q ≪≫ es.symm
  let v := homologyMapIso (topIso.app T ≪≫ pushIso) q ≪≫ et
  have hTop : evalMap p ⊤ l ≫ (topIso.app T ≪≫ pushIso).hom =
      (topIso.app K).hom ≫ sectionsComplexPullback φ j hf l := by
    change evalMap p ⊤ l ≫ (topIso.app T).hom ≫ pushIso.hom =
      (topIso.app K).hom ≫ ((sectionsFunctor X).mapHomologicalComplex (.up ℕ)).map l ≫ pushIso.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pushIso.hom) (topIso.hom.naturality l)).trans (Category.assoc _ _ _))
  have hloc : IsLocalizedModule.Away a (homologyMap (evalMap p ⊤ l) q).hom := by
    apply localized_of_square a _ m u.hom v.hom _ hm
    change homologyMap _ q ≫ homologyMap _ q ≫ et.hom =
      (homologyMap _ q ≫ es.inv) ≫ m
    rw [hl]
    change _ = (homologyMap _ q ≫ es.inv) ≫ es.hom ≫
      homologyMap (sectionsComplexPullback φ j hf l) q ≫ et.hom
    simp only [Category.assoc, es.inv_hom_id_assoc]
    simp only [← Category.assoc, ← homologyMap_comp, hTop]
  have hpre : j ⁻¹ᵁ (p ⁻¹ᵁ D) = j ⁻¹ᵁ (p ⁻¹ᵁ (⊤ : (Spec A).Opens)) := by
    rw [← hj, p.preimage_top, j.preimage_top]
    ext y
    exact ⟨fun _ => trivial, fun _ => ⟨y, rfl⟩⟩
  have : IsIso (evalRestriction p r T) := by
    let (n : ℕ) : IsIso ((evalRestriction p r T).f n) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      exact pushforwardRestrictionIso j ((Opens.map p.base).map r) hpre (J.cocomplex.X n)
    exact HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (evalMap p D l) := by
    let (n : ℕ) : IsIso ((evalMap p D l).f n) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      have := openUnitIsoOnImage j (p ⁻¹ᵁ D) (le_of_eq hj.symm) (K.X n)
      exact ConcreteCategory.bijective_of_isIso
        ((η.app (K.X n)).val.app (op (p ⁻¹ᵁ D)))
    exact HomologicalComplex.Hom.isIso_of_components _
  have hres : IsLocalizedModule.Away a (homologyMap (evalRestriction p r K) q).hom := by
    apply localized_of_square a _ (homologyMap (evalMap p ⊤ l) q) (𝟙 _)
      (homologyMap (evalMap p D l) q ≫ inv (homologyMap (evalRestriction p r T) q))
      _ hloc
    rw [Category.id_comp, ← Category.assoc, ← homologyMap_comp]
    have hs := (NatTrans.mapHomologicalComplex (res r) (.up ℕ)).naturality
      (((directImagePresheaf p).mapHomologicalComplex (.up ℕ)).map l)
    change evalMap p ⊤ l ≫ evalRestriction p r T =
      evalRestriction p r K ≫ evalMap p D l at hs
    rw [← hs, homologyMap_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  exact localized_of_square a _ (homologyMap (evalRestriction p r K) q)
    (evalResolutionIso p I ⊤ q).hom (evalResolutionIso p I D q).hom
    (evalResolutionIso_res p I r q) hres

theorem localization : Specs.GeoVolumeTwo.ZCoh.localization.{u} := by
  refine ⟨SeparatedCohomologyLocalization.globalEvaluation,
    SeparatedCohomologyLocalization.associatedHigherDirectImage,
    SeparatedCohomologyLocalization.principalLocalization, ?_⟩
  intro A X p J _ _ U hc ha F hF q a
  exact @coverLocalizes A (Over.mk p) J _ _ U ⟨hc, ha⟩ F hF a q

end Principal
end GeoVolumeTwo.ZCoh
