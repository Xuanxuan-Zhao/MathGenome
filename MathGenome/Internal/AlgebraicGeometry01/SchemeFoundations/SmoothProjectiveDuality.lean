import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothProjectiveDuality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedPushforwardTraceSections
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CechDerivedUnitEvaluation
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CechEvaluationComposition
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothProjectiveCanonicalLine
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
import Mathlib.Algebra.Homology.ShortComplex.Linear

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDerivedClassComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularEmbeddingDualizingSheaf
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.SmoothProjectiveDuality

open Specs.SchemeFoundations.SmoothProjectiveDuality
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (P)
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.DerivedSheafHom
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

variable {k : Type u} [Field k] {n d : ℕ} {Z : Scheme.{u}}

open private finite_free_coherent coherent_of_locally_coherent coherent_of_iso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private theorem coherent_of_finiteLocallyFree {X : Scheme.{u}} [IsLocallyNoetherian X]
    {E : X.Modules} (hE : IsFiniteLocallyFree E) :
    Specs.SchemeFoundations.CoherentModules.IsCoherent E := by
  apply coherent_of_locally_coherent E
  intro x
  obtain ⟨U, hx, n, ⟨e⟩⟩ := hE x
  letI := isLocallyNoetherian_of_isOpenImmersion U.ι
  exact ⟨U, hx, coherent_of_iso e.symm (finite_free_coherent (X := U.toScheme) (ULift.{u} (Fin n)))⟩

private theorem projective_isProper (M : ProjectiveComparison (CommRingCat.of k) n) :
    IsProper (structuralMap M) := by
  have h : M.C.compare.inv ≫
      (LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace
        (CommRingCat.of k) n).hom = structuralMap M := by
    rw [← M.C.over_base, Iso.inv_hom_id_assoc]
  letI := LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.projectiveSpace_proper
    (CommRingCat.of k) n
  rw [← h]
  infer_instance

private theorem projective_locallyNoetherian (M : ProjectiveComparison (CommRingCat.of k) n) :
    IsLocallyNoetherian (P M.p) := by
  letI := projective_isProper M
  exact LocallyOfFiniteType.isLocallyNoetherian (structuralMap M)

/-- A closed immersion pulls the ordered standard affine cover back to a
finite affine cover, including for the empty source. -/
theorem embeddingAffineCover (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) [IsClosedImmersion i] :
    let U := fun j : ULift.{u} (Fin (n + 1)) =>
      i ⁻¹ᵁ Specs.SchemeFoundations.ProjectiveTwistSheaves.chart M.G {j.down}
    IsSeparated (i ≫ structuralMap M) ∧ (⨆ j, U j) = ⊤ ∧ ∀ j, IsAffineOpen (U j) := by
  letI := projective_isProper M
  refine ⟨inferInstance, ?_, fun j => ?_⟩
  · rw [← Scheme.Hom.preimage_iSup]
    have hc : (⨆ j : ULift.{u} (Fin (n + 1)),
        Specs.SchemeFoundations.ProjectiveTwistSheaves.chart M.G {j.down}) = ⊤ := by
      apply top_unique
      rw [← M.C.cover]
      exact iSup_le (fun j => le_iSup (fun b : ULift.{u} (Fin (n + 1)) =>
        Specs.SchemeFoundations.ProjectiveTwistSheaves.chart M.G {b.down}) (ULift.up j))
    rw [hc, Scheme.Hom.preimage_top]
  · have h := LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness.standardOpen_isAffine
      (CommRingCat.of k) n (Finset.singleton_nonempty j.down)
    rw [← M.C.preimage] at h
    have h' := h.preimage_of_isIso M.C.compare.inv
    simp only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] at h'
    exact h'.preimage i

private theorem coherentPush (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) [IsClosedImmersion i] [Smooth (i ≫ structuralMap M)]
    {E : Z.Modules} (hE : IsFiniteLocallyFree E) :
    Specs.SchemeFoundations.CoherentModules.IsCoherent ((push i).obj E) := by
  letI := projective_locallyNoetherian M
  letI := LocallyOfFiniteType.isLocallyNoetherian (i ≫ structuralMap M)
  exact SchemeFoundations.CoherentModules.closed_pushforward_coherent i E
    (coherent_of_finiteLocallyFree hE)

/-- Taking the inverse of the derived annihilator adjunction preserves shifted
precomposition by the exact pushforward of the first morphism. -/
theorem inverseAdjunction_comp {X Y : Scheme.{u}} {i : X ⟶ Y}
    {A : ClosedAdjunction i} {I : InjectiveComplex Y} (L : InjectiveAdjunction A I)
    (hL : ShiftedComposition L) {B B' : DC X} (a r : ℤ)
    (f : B' ⟶ B⟦a⟧) (g : B ⟶ (DerivedCategory.Q.obj (asInjective L).obj)⟦r⟧) :
    (L.homEquiv B' (r + a)).symm (shiftPrecomp f g) =
      shiftPrecomp (applyShifted (pushDerived A) a f) ((L.homEquiv B r).symm g) := by
  apply (L.homEquiv B' (r + a)).injective
  simpa [applyShifted] using (hL a r f ((L.homEquiv B r).symm g)).symm

private def pushedInputIsoBounded (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) (A : ClosedAdjunction i) (E : Z.Modules) :
    pushedInput M i E ≅ (boundedQ _).obj ((singleBounded _ 0).obj ((push i).obj E)) :=
  DerivedCategory.Bounded.ι.preimageIso
    (DerivedCategory.Plus.ι.mapIso (pushedInputIso M i A E))

private theorem ambientIsoOnPushed (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) [IsClosedImmersion i] [Smooth (i ≫ structuralMap M)]
    (A : ClosedAdjunction i) {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)
    {L : Specs.DerivedFormalization.DerivedHomModels.Models.{u,u} k}
    (T : sourceFunctor M D ⟶ targetFunctor M L)
    (hT : ∀ F : (P M.p).Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F →
      IsIso (T.app (op ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F))))
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    IsIso (T.app (op (pushedInput M i E))) := by
  let e := (pushedInputIsoBounded M i A E).op
  letI : IsIso (T.app (op ((boundedQ _).obj
      ((singleBounded _ 0).obj ((push i).obj E))))) := hT _ (coherentPush M i hE)
  letI : IsIso ((targetFunctor M L).map e.hom) := ((targetFunctor M L).mapIso e).isIso_hom
  exact IsIso.of_isIso_fac_left (T.naturality e.hom)

open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open Specs.SchemeFoundations.DerivedSchemeSections
  (rightDerivedPostcompose derivedBaseSectionsValue rightDerivedIso unitOnStalk)
open Specs.SchemeFoundations.ClosedPushforwardTraceSections
  (sectionsStalkIso sectionsPushIsoType OnComplex exactPush exactPushStalkValue
    derivedGlobalSections globalSectionClass unitSection globalSections)
open SchemeFoundations.ClosedPushforwardTraceSections (sectionsPushIso sectionsPushIso_onComplex)

private def pushedInputSectionsIso (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) (A : ClosedAdjunction i) [IsClosedImmersion i]
    [IsLocallyNoetherian (P M.p)] (E : Z.Modules) :
    (RGamma M).obj ((boundedToPlus _).obj (pushedInput M i E)) ≅
      (derivedSheafSections (i ≫ structuralMap M)).obj E := by
  letI := A.exactPush
  exact (RGamma M).mapIso (pushedInputIso M i A E) ≪≫
    DerivedCategory.Plus.ι.mapIso (sectionsStalkIso i (structuralMap M)
      (sectionsPushIso i (structuralMap M)) E)

private theorem pushedInputIso_natural (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) (A : ClosedAdjunction i) {E E' : Z.Modules} (f : E ⟶ E') :
    (boundedToPlus _).map (pushedMap M i f) ≫ (pushedInputIso M i A E').hom =
      (pushedInputIso M i A E).hom ≫
        (DerivedCategory.Plus.singleFunctor _ 0).map ((push i).map f) := by
  letI := A.exactPush
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp, pushedInputIso, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom]
  let s := (HomologicalComplex.single Z.Modules (.up ℤ) 0).map f
  let e := (push i).mapDerivedCategoryFactors
  let b := (push i).mapDerivedCategorySingleFunctor 0
  change DerivedCategory.Q.map ((pushComplex i).map s) ≫ e.inv.app _ ≫ b.hom.app _ =
    (e.inv.app _ ≫ b.hom.app _) ≫ (single _).map ((push i).map f)
  calc
    _ = e.inv.app _ ≫ (pushDerived A).map (DerivedCategory.Q.map s) ≫ b.hom.app _ :=
      e.inv.naturality_assoc s _
    _ = _ := by
      rw [Category.assoc]
      exact congrArg (fun g => e.inv.app _ ≫ g) (b.hom.naturality f)

private theorem pushedInputSectionsIso_natural (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) (A : ClosedAdjunction i) [IsClosedImmersion i]
    [IsLocallyNoetherian (P M.p)] {E E' : Z.Modules} (f : E ⟶ E') :
    (RGamma M).map ((boundedToPlus _).map (pushedMap M i f)) ≫
      (pushedInputSectionsIso M i A E').hom =
    (pushedInputSectionsIso M i A E).hom ≫
      (derivedSheafSections (i ≫ structuralMap M)).map f := by
  letI := A.exactPush
  let F := RGamma M
  let p := structuralMap M
  let e := Specs.SchemeFoundations.ClosedPushforwardTraceSections.exactPushStalkValue i
  let g := sectionsPushIso i p
  let sZ := (DerivedCategory.Plus.singleFunctor Z.Modules 0).map f
  let sP := (DerivedCategory.Plus.singleFunctor (P M.p).Modules 0).map ((push i).map f)
  have h₁ := pushedInputIso_natural M i A f
  have h₂ : sP ≫ e.inv.app E' = e.inv.app E ≫
      (Specs.SchemeFoundations.ClosedPushforwardTraceSections.exactPush i).map sZ :=
    e.inv.naturality f
  have h₃ : F.map ((Specs.SchemeFoundations.ClosedPushforwardTraceSections.exactPush i).map sZ) ≫
        DerivedCategory.Plus.ι.map (g.hom.app (sheafStalk E')) =
      DerivedCategory.Plus.ι.map (g.hom.app (sheafStalk E)) ≫
        (derivedSheafSections (i ≫ p)).map f := by
    have h := DerivedCategory.Plus.ι.congr_map (g.hom.naturality sZ)
    simp only [Functor.map_comp] at h
    exact h
  change F.map ((boundedToPlus _).map (pushedMap M i f)) ≫
      (F.map (pushedInputIso M i A E').hom ≫
        DerivedCategory.Plus.ι.map
          (((Specs.SchemeFoundations.ClosedPushforwardTraceSections.derivedGlobalSections p).map
            (e.inv.app E')) ≫ g.hom.app (sheafStalk E'))) =
    (F.map (pushedInputIso M i A E).hom ≫
        DerivedCategory.Plus.ι.map
          (((Specs.SchemeFoundations.ClosedPushforwardTraceSections.derivedGlobalSections p).map
            (e.inv.app E)) ≫ g.hom.app (sheafStalk E))) ≫
      (derivedSheafSections (i ≫ p)).map f
  simp only [Functor.map_comp, Category.assoc]
  rw [← F.map_comp_assoc ((boundedToPlus _).map (pushedMap M i f))
    (pushedInputIso M i A E').hom, h₁]
  simp only [F.map_comp, Category.assoc]
  change _ ≫ F.map sP ≫ F.map (e.inv.app E') ≫ _ = _
  rw [← F.map_comp_assoc sP (e.inv.app E'), h₂]
  simp only [F.map_comp, Category.assoc, h₃]
  rfl

private theorem regularOnModel (h : dualizingComparisonType.{u})
    (M : ProjectiveComparison (CommRingCat.of k) n) {i : Z ⟶ P M.p} [IsClosedImmersion i]
    [Smooth (i ≫ structuralMap M)] (hZ : Specs.SchemeFoundations.SmoothEmbeddingAdjunction.PureDimension Z d)
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex (P M.p)} {L : InjectiveAdjunction A I} (G : HomAdjunction F C L)
    (ρ : shapeSingle (P M.p) (TopForms M) ⟶ I.obj) (hρ : QuasiIso ρ) :
    ∃ K : DualizingComparison (p := structuralMap M) F G n d,
      IsNormalizedRegularComparison ρ K := by
  let predicate (Q : Over (Spec (CommRingCat.of k))) : Prop :=
    ∀ (j : Z ⟶ Q.left) [IsClosedImmersion j] [Smooth (j ≫ Q.hom)],
      Specs.SchemeFoundations.SmoothEmbeddingAdjunction.PureDimension Z d →
      ∀ {A : ClosedAdjunction j} {H : InternalMaps.{u}} {F : ClosedHom A H}
        {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
        {I : InjectiveComplex Q.left} {L : InjectiveAdjunction A I} (G : HomAdjunction F C L)
        (ρ : shapeSingle Q.left (ωP Q.hom n) ⟶ I.obj), QuasiIso ρ →
        ∃ K : DualizingComparison (p := Q.hom) F G n d,
          IsNormalizedRegularComparison ρ K
  have hp : predicate (Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n) := by
    intro j _ _ hj A H F S D C I L G ρ hρ
    exact h k n d j hj G ρ hρ
  exact (congrArg predicate
    (Specs.SchemeFoundations.ProjectiveTwistSheaves.model_eq (CommRingCat.of k) n M.p) ▸ hp) i hZ G ρ hρ

/-- The ambient duality and the regular-embedding comparison give the derived
isomorphism by composing through the common sheaf Hom model. -/
theorem assembleWithDerivedModel
    (hForms : CanonicalFormsStatement.{u}) (hTrace : CoefficientTraceStatement.{u})
    (hAmbient : TraceDualityStatement.{u}) (hClosed : closedAdjunctionType.{u})
    (hInjectives : injectiveAdjunctionType.{u}) (hHom : homAdjunctionType.{u})
    (hRegular : dualizingComparisonType.{u})
    {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S) (C : SectionsComparison D)
    (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p) [IsClosedImmersion i]
    [Smooth (i ≫ structuralMap M)]
    (hZ : Specs.SchemeFoundations.SmoothEmbeddingAdjunction.PureDimension Z d)
    (hC : Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.HasCanonicalBaseComparison
      C (structuralMap M)) :
    ∃ B : Assembly M i d,
      IsNormalizedRegularComparison B.augmentation B.regular ∧
      Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.HasCanonicalBaseComparison
        B.cohomology (structuralMap M) ∧
      ∃ hP : IsLocallyNoetherian (P M.p),
      letI := hP
      letI := B.closed.exactPush
      ∀ E, B.closedSections E =
        (RGamma M).mapIso (pushedInputIso M i B.closed E) ≪≫
          DerivedCategory.Plus.ι.mapIso
            (sectionsStalkIso i (structuralMap M) (sectionsPushIso i (structuralMap M)) E) := by
  letI := projective_locallyNoetherian M
  obtain ⟨e, he⟩ := hForms k n M
  obtain ⟨_, t, ht, _⟩ := hTrace k n M e he
  obtain ⟨L, J, T, hT, hIso⟩ := hAmbient k n M D C e t he ht
  obtain ⟨A, hA⟩ := hClosed i
  obtain ⟨F⟩ := hA H
  let R := injectiveResolution (TopForms M)
  let I : InjectiveComplex (P M.p) :=
    ⟨R.cochainComplex, ⟨⟨0, inferInstance⟩, fun r => inferInstance⟩⟩
  obtain ⟨V, hV⟩ := hInjectives A I
  obtain ⟨G⟩ := hHom F C V
  have hρ : QuasiIso R.ι' := inferInstance
  obtain ⟨K, hK⟩ := regularOnModel hRegular M hZ G R.ι' hρ
  refine ⟨{
    canonicalForms := e
    frames := he
    projectiveTrace := t
    traceCoefficient := ht
    internalMaps := H
    signed := S
    derived := D
    cohomology := C
    scalarModel := L
    scalarCohomology := J
    ambient := T
    ambientTrace := hT
    closed := A
    closedHom := F
    injectives := I
    augmentation := R.ι'
    augmentationQuasiIso := hρ
    adjunction := V
    adjunctionComposition := hV
    homAdjunction := G
    regular := K
    closedSections := pushedInputSectionsIso M i A
    closedSections_natural := pushedInputSectionsIso_natural M i A
    ambientIso := ambientIsoOnPushed M i A D T hIso }, hK, hC, inferInstance, fun _ => rfl⟩

open Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison
  (HasCanonicalBaseComparison comparisonOnPlus comparisonOnSections classComparisonType
    comparisonNaturalityType homInSecond baseSections pushedSource pushedSourceMap
    stalk dualCoefficientMap)

/-- Use the canonical scalar restriction comparison for the shared sheaf Hom. -/
private def canonicalSectionsComparison {H : InternalMaps.{u}} {S : SignedModel H}
    {D : DerivedModel H S} (C : SectionsComparison D) : SectionsComparison D :=
  { C with baseIso := SchemeFoundations.DerivedSheafHom.Comparison.baseHypercohomologyIso }

private theorem canonicalSectionsComparison_spec {H : InternalMaps.{u}} {S : SignedModel H}
    {D : DerivedModel H S} (C : SectionsComparison D) {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) :
    HasCanonicalBaseComparison (canonicalSectionsComparison C) p := by
  intro a V
  rfl

theorem comparisonOnSections_eq {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    (e : letI := B.closed.exactPush
         Specs.SchemeFoundations.ClosedPushforwardTraceSections.sectionsPushIsoType i
           (structuralMap M))
    (he : letI := B.closed.exactPush
          ∀ F, B.closedSections F =
            (RGamma M).mapIso (pushedInputIso M i B.closed F) ≪≫
              DerivedCategory.Plus.ι.mapIso (sectionsStalkIso i (structuralMap M) e F))
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    B.compare E hE = comparisonOnSections B.regular B.augmentationIso E hE e := by
  letI := B.closed.exactPush
  have h (F : Z.Modules) :
      (RGamma M).mapIso (pushedInputIso M i B.closed F).symm ≪≫ B.closedSections F =
        DerivedCategory.Plus.ι.mapIso (sectionsStalkIso i (structuralMap M) e F) := by
    rw [he F, Functor.mapIso_symm]
    exact Iso.symm_self_id_assoc _ _
  unfold Assembly.compare comparisonOnSections comparisonOnPlus
  dsimp only
  rw [h]
  simp only [Iso.trans_assoc]

private def sheafCohomologyComparison {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (a : ℕ) : derivedSheafSections p ⋙ Hk k (a : ℤ) ≅ baseCohomologyValue p ⊤ a :=
  Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.sectionCohomology p a

private theorem unit_finiteLocallyFree (X : Scheme.{u}) : IsFiniteLocallyFree (unit X) := by
  intro x
  let U : X.Opens := ⊤
  refine ⟨U, by simp [U], 1, ⟨Scheme.Modules.restrictUnitIso U.ι ≪≫ ?_⟩⟩
  let j : ULift.{u} (Fin 1) := ULift.up 0
  let f := SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) j
  let R := U.toScheme.ringCatSheaf
  let r := Sigma.desc (fun _ : ULift.{u} (Fin 1) => 𝟙 (SheafOfModules.unit R))
  have hf : f ≫ r = 𝟙 (SheafOfModules.unit R) := Sigma.ι_comp_desc _ _
  refine ⟨f, r, hf, ?_⟩
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _)
  intro b
  obtain rfl : b = j := Subsingleton.elim _ _
  change f ≫ (r ≫ f) = f ≫ 𝟙 _
  rw [← Category.assoc, hf]
  exact (Category.id_comp f).trans (Category.comp_id f).symm

/-- Use the normalized ordered Čech evaluation on a finite affine cover. -/
theorem cupModelForCover (hEval : Specs.SchemeFoundations.CechEvaluationComposition.evaluationCompositionType.{u})
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [IsSeparated p]
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    (hU : (⨆ j, U j) = ⊤) (hAff : ∀ j, IsAffineOpen (U j))
    (W : X.Modules) (hW : W.IsQuasicoherent) :
    ∃ Q : CupModel p W, ∀ F a, Q.cohomology F a = (sheafCohomologyComparison p a).app F := by
  obtain ⟨e, eval, _, _⟩ := hEval p U hU hAff
  exact ⟨{
    index := J
    order := inferInstance
    finite := inferInstance
    opens := U
    covers := hU
    affine := hAff
    descent := e
    quasicoherent := hW
    evaluation := fun E hE => eval E W hE hW
    unitEvaluation := eval (unit X) W (unit_finiteLocallyFree X) hW
    cohomology := fun F a => (sheafCohomologyComparison p a).app F
    cohomology_natural := fun a {_ _} f => (sheafCohomologyComparison p a).hom.naturality f },
    fun _ _ => rfl⟩

theorem emptyDuality {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p}
    (B : Assembly M i d) (hZ : IsEmpty Z) :
    IsZero (HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d) ∧
    ∀ (E : Z.Modules) (_hE : IsFiniteLocallyFree E),
      IsZero (scalarDual B.scalarModel ((derivedSheafSections (i ≫ structuralMap M)).obj E)) ∧
      IsZero (((derivedSheafSections (i ≫ structuralMap M)).obj
        (dualCoefficients (ωZ i (structuralMap M) d) E))⟦(d : ℤ)⟧) := by
  letI := hZ
  let p := i ≫ structuralMap M
  have zeroSections (F : Z.Modules) : IsZero ((derivedSheafSections p).obj F) := by
    letI : (baseScalars p (⊤ : Z.Opens)).Additive := by unfold baseScalars; infer_instance
    change IsZero (((sections (⊤ : Z.Opens) ⋙ baseScalars p ⊤).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.ι).obj (sheafStalk F))
    exact Functor.map_isZero _
      (SchemeFoundations.ClosedPushforwardTraceSections.derivedIsZeroOfEmpty (sheafStalk F))
  constructor
  · exact ((Hk k (d : ℤ)).map_isZero (zeroSections _)).of_iso ((sheafCohomologyComparison p d).app _).symm
  · intro E hE
    have h := (shiftFunctor (Dk k) (d : ℤ)).map_isZero (zeroSections (dualCoefficients (ωZ i (structuralMap M) d) E))
    exact ⟨h.of_iso (B.inverseDuality E hE).symm, h⟩

private theorem derivedSheafSections_isGE {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (E : X.Modules) : ((derivedSheafSections p).obj E).IsGE 0 := by
  let T := baseScalars p (⊤ : X.Opens)
  letI : T.Additive := by
    unfold T baseScalars
    infer_instance
  let F := sections (⊤ : X.Opens) ⋙ T
  letI : F.Additive := by
    unfold F
    infer_instance
  let R := injectiveResolution E
  let K : CochainComplex.Plus X.Modules := ⟨R.cochainComplex, 0, inferInstance⟩
  let J : CochainComplex.Plus X.Modules :=
    ⟨(CochainComplex.singleFunctor X.Modules 0).obj E, 0, inferInstance⟩
  let f : J ⟶ K := (CochainComplex.plus _).homMk R.ι'
  letI : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) f (inferInstanceAs (QuasiIso R.ι'))
  letI : IsIso (F.rightDerivedFunctorPlusUnit.app K) := by
    have h : ∀ r : ℤ, Injective (K.obj.X r) := fun r =>
      inferInstanceAs (Injective (R.cochainComplex.X r))
    rw [Functor.rightDerivedFunctorPlusUnit_app]
    infer_instance
  let e := DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso
      (asIso (DerivedCategory.Plus.Q.map f)) ≪≫ (asIso (F.rightDerivedFunctorPlusUnit.app K)).symm)
  let J' := (F.mapHomologicalComplex (.up ℤ)).obj R.cochainComplex
  letI : (DerivedCategory.Plus.ι.obj ((F.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).obj K)).IsGE 0 :=
    (DerivedCategory.isGE_Q_obj_iff J' 0).mpr inferInstance
  exact DerivedCategory.TStructure.t.isGE_of_iso e.symm 0

/-- Sections of a sheaf have no cohomology in negative cohomological degrees. -/
theorem negativeSheafCohomology {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    (E : X.Modules) (a : ℤ) (ha : a < 0) :
    IsZero ((Hk k a).obj ((derivedSheafSections p).obj E)) := by
  letI := derivedSheafSections_isGE p E
  exact DerivedCategory.isZero_of_isGE _ 0 a ha

section ScalarCohomology

open HomologicalComplex

open CochainComplex.HomComplex

private theorem nullHomotopic_of_homologyMapToSingle_zero {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (a : ℤ) (I : C) [Injective I]
    (φ : K ⟶ (CochainComplex.singleFunctor C a).obj I) (h : homologyMap φ a = 0) :
    Nonempty (Homotopy φ 0) := by
  obtain ⟨f, hf, hφ⟩ :=
    Cocycle.toSingleMk_surjective (Cocycle.ofHom φ) a (add_zero a) (a-1) (by omega)
  have hfa : f = φ.f a ≫ (singleObjXSelf (.up ℤ) a I).hom := by
    have hv := Cochain.congr_v (congrArg Subtype.val hφ) a a (add_zero a)
    simp only [Cocycle.toSingleMk_coe, Cochain.toSingleMk_v, Cocycle.ofHom_coe,
      Cochain.ofHom_v] at hv
    rw [← hv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hc : K.iCycles a ≫ f = 0 := by
    rw [hfa, ← cyclesMap_i_assoc, ← singleObjCyclesSelfIso_hom,
      ← homologyπ_singleObjHomologySelfIso_hom, ← homologyπ_naturality_assoc, h]
    simp
  let S : ShortComplex C := ShortComplex.mk (K.iCycles a) (K.d a (a+1)) (K.iCycles_d a (a+1))
  have he : S.Exact := S.exact_of_f_is_kernel (K.cyclesIsKernel a (a+1) (by simp))
  have hcob : Cocycle.ofHom φ ∈ coboundaries _ _ 0 := by
    rw [← hφ]
    apply (Cocycle.toSingleMk_mem_coboundaries_iff f (add_zero a) (a-1)
      (by omega) hf (a+1) rfl).mpr
    exact ⟨he.descToInjective f hc, he.comp_descToInjective f hc⟩
  obtain ⟨β, hβ⟩ := (mem_coboundaries_iff _ (-1) (by omega)).mp hcob
  refine ⟨(Cochain.equivHomotopy φ 0).symm ⟨β, ?_⟩⟩
  simpa [Cocycle.ofHom] using hβ.symm

private theorem derivedToSingle_zero_of_homology_zero {C : Type*} [Category* C] [Abelian C]
    {K : CochainComplex C ℤ} {a : ℤ} {I : C} [Injective I]
    (φ : DerivedCategory.Q.obj K ⟶ DerivedCategory.Q.obj ((CochainComplex.singleFunctor C a).obj I))
    (h : (DerivedCategory.homologyFunctor C a).map φ = 0) : φ = 0 := by
  let Q := DerivedCategory.Q (C := C)
  obtain ⟨L, _, g, ι, hι, rfl⟩ := DerivedCategory.left_fac_of_isStrictlyGE φ a
  have hπ : IsSplitMono ι := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso] at hι
    exact CochainComplex.isSplitMono_from_singleFunctor_obj_of_injective ι
  have h₁ : inv (Q.map ι) = Q.map (retraction ι) := by
    rw [← cancel_epi (Q.map ι), IsIso.hom_inv_id, ← Q.map_comp, IsSplitMono.id, Q.map_id]
  rw [h₁, ← Q.map_comp] at h ⊢
  have hy := (DerivedCategory.homologyFunctorFactors C a).hom.naturality (g ≫ retraction ι)
  change (DerivedCategory.homologyFunctor C a).map (Q.map (g ≫ retraction ι)) ≫ _ =
    _ ≫ homologyMap (g ≫ retraction ι) a at hy
  rw [h, zero_comp] at hy
  have hz : homologyMap (g ≫ retraction ι) a = 0 := by
    apply (cancel_epi ((DerivedCategory.homologyFunctorFactors C a).hom.app K)).mp
    simpa using hy.symm
  obtain ⟨H⟩ := nullHomotopic_of_homologyMapToSingle_zero _ _ _ _ hz
  rw [DerivedCategory.Q_map_eq_of_homotopy C H, Q.map_zero]


private theorem injectiveVectorSpace (V : ModuleCat.{u} k) : Injective V := by
  constructor
  intro X Y g f _
  obtain ⟨s, hs⟩ := f.hom.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr ((ModuleCat.mono_iff_injective f).mp inferInstance))
  refine ⟨ModuleCat.ofHom (g.hom.comp s), ?_⟩
  ext x
  change g (s (f x)) = g x
  rw [show s (f x) = x from LinearMap.congr_fun hs x]

private theorem homologyMapToSingle_surjective {C : Type*} [Category* C] [Abelian C]
    (K : CochainComplex C ℤ) (a : ℤ) (I : C) [Injective I] :
    Function.Surjective fun f : K ⟶ (CochainComplex.singleFunctor C a).obj I =>
      homologyMap f a ≫ (singleObjHomologySelfIso (.up ℤ) a I).hom := by
  intro ℓ
  let g := Injective.factorThru (K.homologyπ a ≫ ℓ) (K.iCycles a)
  have hg : ∀ j, (ComplexShape.up ℤ).Rel j a → K.d j a ≫ g = 0 := by
    intro j hj
    rw [← K.toCycles_i j a, Category.assoc, Injective.comp_factorThru,
      K.toCycles_comp_homologyπ_assoc, zero_comp]
  refine ⟨mkHomToSingle g hg, ?_⟩
  rw [← cancel_epi (K.homologyπ a), homologyπ_naturality_assoc,
    homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom, cyclesMap_i_assoc, mkHomToSingle_f,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Injective.comp_factorThru]


private def scalarShiftIso (a : ℤ) :
    (scalarStalk (CommRingCat.of k))⟦-a⟧ ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} k) a).obj (ModuleCat.of k k) :=
  ((DerivedCategory.singleFunctors (ModuleCat.{u} k)).shiftIso (-a) a 0 (by omega)).app _

theorem homologyMapToShiftedScalar_surjective (X : Dk k) (a : ℤ) :
    Function.Surjective ((Hk k a).map :
      (X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) → _) := by
  intro ℓ
  let Q := DerivedCategory.Q (C := ModuleCat.{u} k)
  let F := Hk k a
  let K := Q.objPreimage X
  let eK := Q.objObjPreimageIso X
  let s := scalarShiftIso (k := k) a
  let I := ModuleCat.of k k
  let J := (CochainComplex.singleFunctor (ModuleCat.{u} k) a).obj I
  let e := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} k) a
  let t : F.obj (Q.obj J) ≅ I := e.app J ≪≫ singleObjHomologySelfIso (.up ℤ) a I
  letI := injectiveVectorSpace I
  obtain ⟨f, hf⟩ := homologyMapToSingle_surjective K a I
    (e.inv.app K ≫ F.map eK.hom ≫ ℓ ≫ F.map s.hom ≫ t.hom)
  change homologyMap f a ≫ (singleObjHomologySelfIso (.up ℤ) a I).hom = _ at hf
  have hf' : F.map (Q.map f) ≫ t.hom = F.map eK.hom ≫ ℓ ≫ F.map s.hom ≫ t.hom := by
    change F.map (Q.map f) ≫ (e.hom.app J ≫ _) = _
    rw [← Functor.comp_map, e.hom.naturality_assoc]
    change e.hom.app K ≫ homologyMap f a ≫ _ = _
    rw [hf, Iso.hom_inv_id_app_assoc]
  refine ⟨eK.inv ≫ Q.map f ≫ s.inv, ?_⟩
  change F.map (eK.inv ≫ Q.map f ≫ s.inv) = ℓ
  simp only [Functor.map_comp]
  apply (cancel_epi (F.map eK.hom)).mp
  apply (cancel_mono (F.map s.hom ≫ t.hom)).mp
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc, Iso.hom_inv_id_map_assoc]
  exact hf'


theorem homologyMapToShiftedScalar_injective (X : Dk k) (a : ℤ) :
    Function.Injective ((Hk k a).map :
      (X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) → _) := by
  intro f g hfg
  apply sub_eq_zero.mp
  let Q := DerivedCategory.Q (C := ModuleCat.{u} k)
  let e := Q.objObjPreimageIso X
  let s := scalarShiftIso (k := k) a
  let F := Hk k a
  letI := injectiveVectorSpace (ModuleCat.of k k)
  have h : F.map (e.hom ≫ (f-g) ≫ s.hom) = 0 := by
    simp only [Functor.map_comp, Functor.map_sub]
    have hfg' : F.map f = F.map g := hfg
    rw [hfg', sub_self, zero_comp, comp_zero]
  have hh := derivedToSingle_zero_of_homology_zero (e.hom ≫ (f-g) ≫ s.hom) h
  apply (cancel_mono s.hom).mp
  apply (cancel_epi e.hom).mp
  simpa [Category.assoc] using hh

open CategoryTheory.Localization

private theorem scalarHomology_linear (a : ℤ) : Functor.Linear k (Hk k a) := by
  let C := ModuleCat.{u} k
  let Q := DerivedCategory.Q (C := C)
  let W := HomologicalComplex.quasiIso C (.up ℤ)
  let F := HomologicalComplex.homologyFunctor C (.up ℤ) a
  letI : Lifting Q W F (Hk k a) := ⟨(DerivedCategory.homologyFunctorFactors C a)⟩
  apply (functor_linear_iff Q W k F (Hk k a)).mp
  let S := HomologicalComplex.shortComplexFunctor (C := C) (.up ℤ) a
  letI : Functor.Linear k S := by
    constructor
    intro X Y f r
    rfl
  change Functor.Linear k (S ⋙ ShortComplex.homologyFunctor C)
  infer_instance

/-- The evaluation pairing identifies maps to the scalar stalk in degree
a with all linear functionals on a-th cohomology. -/
def scalarHomDualEquiv (X : Dk k) (a : ℤ) :
    (X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) ≃ₗ[k]
      Module.Dual k ((Hk k a).obj X) := by
  let F := Hk k a
  letI : F.Linear k := scalarHomology_linear a
  let s := ((Hk k 0).shiftIso (-a) a 0 (neg_add_cancel a)).app
    (scalarStalk (CommRingCat.of k)) ≪≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).app (ModuleCat.of k k)
  exact (LinearEquiv.ofBijective (F.mapLinearMap k)
      ⟨homologyMapToShiftedScalar_injective X a, homologyMapToShiftedScalar_surjective X a⟩).trans
    ((Linear.homCongr k (Iso.refl (F.obj X)) s).trans ModuleCat.homLinearEquiv)

@[simp] theorem scalarHomDualEquiv_apply (X : Dk k) (a : ℤ)
    (f : X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) (x : (Hk k a).obj X) :
    scalarHomDualEquiv X a f x = scalarValue f x := by
  simp only [scalarHomDualEquiv, LinearEquiv.trans_apply, LinearEquiv.ofBijective_apply,
    Functor.mapLinearMap_apply]
  rfl

private theorem scalarHom_zero_of_isGE (X : Dk k) [X.IsGE 0] (a : ℤ) (ha : a < 0)
    (f : X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) : f = 0 := by
  obtain ⟨K, hK, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE 0
  let s := scalarShiftIso (k := k) a
  letI := injectiveVectorSpace (ModuleCat.of k k)
  have h := DerivedCategory.to_singleFunctor_obj_eq_zero_of_injective
    (e.inv ≫ f ≫ s.hom) 0 ha
  apply (cancel_epi e.inv).mp
  apply (cancel_mono s.hom).mp
  simpa only [Category.assoc, zero_comp, comp_zero] using h

private theorem homology_zero_of_scalarHom_zero (X : Dk k) (a : ℤ)
    (h : ∀ f : X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧, f = 0) :
    IsZero ((Hk k a).obj X) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro x
  apply (Module.forall_dual_apply_eq_zero_iff k x).mp
  intro φ
  let e := (Hk k a).mapIso (scalarShiftIso (k := k) a) ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) a).app (ModuleCat.of k k)
  obtain ⟨f, hf⟩ := homologyMapToShiftedScalar_surjective X a (ModuleCat.ofHom φ ≫ e.inv)
  change (Hk k a).map f = _ at hf
  rw [h f, Functor.map_zero] at hf
  have he : (ModuleCat.ofHom φ : (Hk k a).obj X ⟶ ModuleCat.of k k) = 0 := by
    apply (cancel_mono e.inv).mp
    simpa only [zero_comp] using hf.symm
  exact ConcreteCategory.congr_hom he x

/-- Both complementary degrees vanish outside the dimension range. -/
theorem outsideRange {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p}
    (B : Assembly M i d) (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    (a : ℤ) (ha : a < 0 ∨ (d : ℤ) < a) :
    IsZero ((Hk k a).obj ((derivedSheafSections (i ≫ structuralMap M)).obj E)) ∧
      IsZero ((Hk k ((d : ℤ) - a)).obj ((derivedSheafSections (i ≫ structuralMap M)).obj
        (dualCoefficients (ωZ i (structuralMap M) d) E))) := by
  let p := i ≫ structuralMap M
  let W := dualCoefficients (ωZ i (structuralMap M) d) E
  let X := (derivedSheafSections p).obj E
  let Y := (derivedSheafSections p).obj W
  let s := (Hk k (-(a : ℤ))).mapIso (B.inverseDuality E hE).symm ≪≫
    ((Hk k 0).shiftIso (d : ℤ) (-a) ((d : ℤ) - a) (by omega)).app Y
  let c := B.scalarCohomology.equiv X (scalarStalk (CommRingCat.of k)) (-a)
  rcases ha with ha | ha
  · refine ⟨negativeSheafCohomology p E a ha, ?_⟩
    haveI := derivedSheafSections_isGE p E
    haveI : Subsingleton (X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) :=
      subsingleton_of_forall_eq 0 (scalarHom_zero_of_isGE X a ha)
    haveI : Subsingleton ((Hk k (-a)).obj (scalarDual B.scalarModel X)) :=
      c.injective.subsingleton
    exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).of_iso s.symm
  · have hY := negativeSheafCohomology p W ((d : ℤ) - a) (by omega)
    haveI := ModuleCat.isZero_iff_subsingleton.mp (hY.of_iso s)
    haveI : Subsingleton (X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧) :=
      c.symm.injective.subsingleton
    exact ⟨homology_zero_of_scalarHom_zero X a (fun _ => Subsingleton.elim _ _), hY⟩

/-- Evaluation of a shifted scalar morphism on the class of a morphism from
the scalar single object is evaluation of their derived composite. -/
theorem scalarValue_precompose {X : Dk k} (a : ℤ)
    (x : scalarStalk (CommRingCat.of k) ⟶ X⟦a⟧)
    (f : X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧)
    (v : (Hk k 0).obj (scalarStalk (CommRingCat.of k))) :
    scalarValue f
        (((Hk k 0).shiftIso a 0 a (add_zero a)).hom.app X ((Hk k 0).map x v)) =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).hom.app
        (ModuleCat.of k k)
        ((Hk k 0).map (x ≫ (shiftFunctor _ a).map f ≫
          (shiftFunctorCompIsoId (Dk k) (-a) a (neg_add_cancel a)).hom.app _) v) := by
  let F := Hk k 0
  let A := scalarStalk (CommRingCat.of k)
  have h := F.shiftIso_hom_app_comp_shiftMap_of_add_eq_zero f a (add_neg_cancel a)
      a 0 (neg_add_cancel a)
  change ((F.shiftIso a 0 a (add_zero a)).hom.app X) ≫
      (Hk k a).map f ≫ ((F.shiftIso (-a) a 0 (neg_add_cancel a)).hom.app A) =
        F.map ((shiftFunctor _ a).map f ≫
          (shiftFunctorCompIsoId (Dk k) (-a) a (neg_add_cancel a)).hom.app A) at h
  simp only [scalarValue, F, Functor.map_comp, ModuleCat.comp_apply] at h ⊢
  exact congrArg _ (ConcreteCategory.congr_hom h ((Hk k 0).map x v))


end ScalarCohomology

/-- A functor commuting with shifts preserves composition in the degrees
in which the two shifted morphisms are represented. -/
theorem applyShifted_comp {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {X Y Z : C} {a r : ℤ} (f : X ⟶ Y⟦a⟧) (g : Y ⟶ Z⟦r⟧) :
    applyShifted F (r+a) (shiftPrecomp f g) =
      shiftPrecomp (applyShifted F a f) (applyShifted F r g) := by
  simpa only [applyShifted, ShiftedHom.map, ShiftedHom.comp, shiftFunctorAdd',
    eqToIso_refl, Iso.refl_trans, shiftPrecomp] using
    (ShiftedHom.map_comp (C := C) (D := D) (M := ℤ) f g rfl F)

theorem inverseDuality_natural_of_compare {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    {E E' : Z.Modules} (hE : IsFiniteLocallyFree E) (hE' : IsFiniteLocallyFree E') (f : E ⟶ E')
    (hc : (sourceFunctor M B.derived).map (pushedMap M i f).op ≫ (B.compare E hE).hom =
      (B.compare E' hE').hom ≫
        (shiftFunctor _ (d : ℤ)).map ((derivedSheafSections (i ≫ structuralMap M)).map
          (dualCoefficientsMap (ωZ i (structuralMap M) d) f))) :
    (shiftFunctor _ (d : ℤ)).map ((derivedSheafSections (i ≫ structuralMap M)).map
        (dualCoefficientsMap (ωZ i (structuralMap M) d) f)) ≫ (B.inverseDuality E hE).hom =
      (B.inverseDuality E' hE').hom ≫
        (Specs.DerivedFormalization.DerivedHomModels.rHomValue B.scalarModel).map (Prod.mkHom
          ((derivedSheafSections (i ≫ structuralMap M)).map f).op (𝟙 _)) := by
  let F := Specs.DerivedFormalization.DerivedHomModels.rHomValue B.scalarModel
  let s := (pushedMap M i f).op
  let y := (shiftFunctor _ (d : ℤ)).map ((derivedSheafSections (i ≫ structuralMap M)).map
        (dualCoefficientsMap (ωZ i (structuralMap M) d) f))
  let e := B.compare E hE
  let e' := B.compare E' hE'
  let c := (B.closedSections E).symm.op.prod (Iso.refl (scalarStalk (CommRingCat.of k)))
  let c' := (B.closedSections E').symm.op.prod (Iso.refl (scalarStalk (CommRingCat.of k)))
  let u := Prod.mkHom ((RGamma M).map ((boundedToPlus _).map (pushedMap M i f))).op
    (𝟙 (scalarStalk (CommRingCat.of k)))
  let v := Prod.mkHom ((derivedSheafSections (i ≫ structuralMap M)).map f).op
    (𝟙 (scalarStalk (CommRingCat.of k)))
  have hy : y ≫ e.inv = e'.inv ≫ (sourceFunctor M B.derived).map s := by
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [show (sourceFunctor M B.derived).map s ≫ e.hom = e'.hom ≫ y from hc,
      Iso.inv_hom_id_assoc]
  have hnat : (sourceFunctor M B.derived).map s ≫ B.ambient.app (op (pushedInput M i E)) =
    B.ambient.app (op (pushedInput M i E')) ≫ F.map u := B.ambient.naturality s
  have hpush : u ≫ c.hom = c'.hom ≫ v := by
    apply Prod.hom_ext
    · apply Quiver.Hom.unop_inj
      change (B.closedSections E).inv ≫ (RGamma M).map ((boundedToPlus _).map (pushedMap M i f)) =
        (derivedSheafSections (i ≫ structuralMap M)).map f ≫ (B.closedSections E').inv
      apply (cancel_mono (B.closedSections E').hom).mp
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [B.closedSections_natural f, Iso.inv_hom_id_assoc]
    · simp [u, v, c, c']
  change y ≫ e.inv ≫ B.ambient.app (op (pushedInput M i E)) ≫ F.map c.hom =
    (e'.inv ≫ B.ambient.app (op (pushedInput M i E')) ≫ F.map c'.hom) ≫ F.map v
  simp only [Category.assoc]
  rw [reassoc_of% hy, reassoc_of% hnat, ← F.map_comp, hpush, F.map_comp]

/-- Cohomology of the assembled duality followed by scalar evaluation. -/
noncomputable def complementaryFunctionals {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) (a b : ℕ) (hab : a + b = d) :
    HSheaf (i ≫ structuralMap M) (dualCoefficients (ωZ i (structuralMap M) d) E) b ≃ₗ[k]
      Module.Dual k (HSheaf (i ≫ structuralMap M) E a) :=
  let p := i ≫ structuralMap M
  let W := dualCoefficients (ωZ i (structuralMap M) d) E
  let X := (derivedSheafSections p).obj E
  let Y := (derivedSheafSections p).obj W
  let sh := ((Hk k 0).shiftIso (d : ℤ) (-(a : ℤ)) (b : ℤ) (by omega)).app Y
  ((Q.cohomology W b).symm.toLinearEquiv.trans sh.symm.toLinearEquiv).trans <|
    ((Hk k (-(a : ℤ))).mapIso (B.inverseDuality E hE)).toLinearEquiv.trans <|
      (B.scalarCohomology.equiv X (scalarStalk (CommRingCat.of k)) (-(a : ℤ))).trans <|
        (scalarHomDualEquiv X (a : ℤ)).trans (Q.cohomology E a).symm.toLinearEquiv.dualMap

/-- Once the trace is identified with ordered cup evaluation, the two
complementary pairings follow from the scalar evaluation equivalence
and reflexivity of the finite cohomology space. -/
theorem perfectCupPairings_of_compatibility {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (τ : HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d →ₗ[k] k)
    (hCup : CupCompatibility B Q τ)
    (hFinite : ∀ E : Z.Modules, IsFiniteLocallyFree E → ∀ a : ℕ,
      Module.Finite k (HSheaf (i ≫ structuralMap M) E a)) :
    PerfectCupPairings Q τ := by
  letI := Q.order
  intro E hE a b hab
  subst d
  letI := hFinite E hE a
  let e := complementaryFunctionals B Q E hE a b rfl
  refine ⟨(Module.evalEquiv k _).trans e.dualMap, e, fun x y => ?_⟩
  have h : e y x = τ ((Q.evaluation E hE).tensorCup a b x y) := by
    simp only [e, complementaryFunctionals, LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
      Iso.toLinearEquiv_apply, Iso.symm_hom, scalarHomDualEquiv_apply]
    exact hCup E hE a b rfl x y
  simpa only [LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, Module.evalEquiv_apply,
    Module.Dual.eval_apply] using And.intro h (rfl : e y x = e y x)
/-- The shifted derived counit transported along the comparison with
top differential forms on the closed subscheme. -/
def projectiveCounit {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    (pushDerived B.closed).obj (((single Z).obj (ωZ i (structuralMap M) d))⟦(d : ℤ)⟧) ⟶
       DerivedCategory.Plus.ι.obj (shiftedTopForms M) :=
  let q := (DerivedCategory.Plus.ι.commShiftIso (n : ℤ)).app (sheafStalk (TopForms M))
  (B.adjunction.homEquiv _ (n : ℤ)).symm B.regular.shifted.inv ≫
    (shiftFunctor _ (n : ℤ)).map B.augmentationIso.inv ≫ q.inv

/-- The inverse adjunction on every shifted morphism is the exact pushforward
of the morphism followed by the shifted counit. -/
theorem projectiveAdjoint_factor {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) (E : Z.Modules) (r : ℤ)
    (b : (single Z).obj E ⟶ (((single Z).obj (ωZ i (structuralMap M) d))⟦(d : ℤ)⟧)⟦r⟧) :
    letI := B.closed.exactPush
    projectiveAdjoint M B.regular B.augmentationIso E r b =
      ((push i).mapDerivedCategoryFactors.app (shapeSingle Z E)).inv ≫
        applyShifted (pushDerived B.closed) r b ≫
          (shiftFunctor _ r).map (projectiveCounit B) := by
  letI := B.closed.exactPush
  have h := inverseAdjunction_comp B.adjunction B.adjunctionComposition r (n : ℤ)
    b B.regular.shifted.inv
  change (B.adjunction.homEquiv (DerivedCategory.Q.obj (shapeSingle Z E)) ((n : ℤ) + r)).symm
    (shiftPrecomp b B.regular.shifted.inv) = _ at h
  unfold projectiveAdjoint projectiveCounit
  dsimp only
  rw [show b ≫ (shiftFunctor _ r).map B.regular.shifted.inv ≫
    (shiftFunctorAdd _ (n : ℤ) r).inv.app _ = shiftPrecomp b B.regular.shifted.inv from rfl, h]
  simp only [shiftPrecomp, Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]


/-- The projective trace on the shifted pushforward of the canonical sheaf,
obtained by applying derived sections to the annihilator counit. -/
def pushedCanonicalTrace {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    ((RGamma M).obj (sheafStalk ((push i).obj (ωZ i (structuralMap M) d))))⟦(d : ℤ)⟧ ⟶
      scalarStalk (CommRingCat.of k) := by
  letI := B.closed.exactPush
  let W := ωZ i (structuralMap M) d
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let F := pushDerived B.closed
  let e := (shiftFunctor _ (d : ℤ)).mapIso (viaPushSingle B.closed W).symm ≪≫
    ((F.commShiftIso (d : ℤ)).symm.app ((single Z).obj W))
  let ε : (sheafStalk ((push i).obj W))⟦(d : ℤ)⟧ ⟶ shiftedTopForms M :=
    j.preimage (((j.commShiftIso (d : ℤ)).hom.app (sheafStalk ((push i).obj W))) ≫
      e.hom ≫ projectiveCounit B)
  exact ((RGamma M).commShiftIso (d : ℤ)).inv.app _ ≫ (RGamma M).map ε ≫ B.projectiveTrace

/-- Derived sections identify the exact closed pushforward with the source
complex. Transport the counit trace along that identification. -/
def canonicalDerivedTrace {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    ((derivedSheafSections (i ≫ structuralMap M)).obj (ωZ i (structuralMap M) d))⟦(d : ℤ)⟧ ⟶
      scalarStalk (CommRingCat.of k) :=
  let W := ωZ i (structuralMap M) d
  (shiftFunctor _ (d : ℤ)).map
    ((B.closedSections W).inv ≫ (RGamma M).map (pushedInputIso M i B.closed W).hom) ≫
      pushedCanonicalTrace B

/-- The linear trace on top cohomology induced by the projective counit. -/
def canonicalTraceValue {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d →ₗ[k] k :=
  let W := ωZ i (structuralMap M) d
  let p := i ≫ structuralMap M
  let Y := (derivedSheafSections p).obj W
  let b := ((Hk k 0).shiftIso (d : ℤ) 0 (d : ℤ) (add_zero _)).app Y
  let c := (sheafCohomologyComparison p d).app W
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).app
    (ModuleCat.of k k)
  (c.inv ≫ b.inv ≫ (Hk k 0).map (canonicalDerivedTrace B) ≫ e.hom).hom


section ProjectiveFiniteness

open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness (projectiveSpace)
open LinearAlgebraicGroups.Specs.OrderedCechComparison (coefficientPresheaf)
open Specs.SchemeFoundations.AffineCoverCohomology (orderedCechValue)
open private chartSections_isLocalizing chartSectionsCechIso projectiveChartRing_noetherian
  projectiveChartScalar_surjective subschemeChart subschemeChartScalar from
    MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open private coherent_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CoherentModules

private theorem finiteChartSections {q : Z ⟶ Spec (CommRingCat.of k)} [IsLocallyNoetherian Z]
    (j : Over.mk q ⟶ projectiveSpace (CommRingCat.of k) n) (hj : IsClosedImmersion j.left)
    (F : Z.Modules) (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    {s : Finset (Fin (n+1))} (hs : s.Nonempty) :
    Module.Finite (laurentChartRing k s) ((chartSections j F).obj s) := by
  letI := hj
  let U := subschemeChart j s
  let R := Γ(Z, U)
  let φ := subschemeChartScalar j s
  letI : Algebra (laurentChartRing k s) R := φ.toAlgebra
  have hU := standardOpen_isAffine k n hs
  have hφ : Function.Surjective φ :=
    (j.left.app_surjective _ hU).comp (projectiveChartScalar_surjective (A := k) (n := n) hs)
  have hR : Module.Finite (laurentChartRing k s) R := RingHom.Finite.of_surjective _ hφ
  have hM : Module.Finite R Γ(F, U) :=
    ((SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections Z F).mp hF U
      (hU.preimage j.left)).2
  letI : Module (laurentChartRing k s) Γ(F, U) := Module.compHom _ φ
  have hT : IsScalarTower (laurentChartRing k s) R Γ(F, U) :=
    IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  change @Module.Finite (laurentChartRing k s) Γ(F, U) _ _ (Module.compHom _ φ)
  exact @Module.Finite.trans (laurentChartRing k s) R Γ(F, U) _ _ _
    _ (Module.compHom _ φ) _ hT hR hM

/-- The projective chart finiteness argument applies to coherent coefficients
using finiteness of the modules on every standard affine intersection. -/
theorem finiteCohomologyOfClosedProjective
    (hEval : Specs.SchemeFoundations.CechEvaluationComposition.evaluationCompositionType.{u})
    {q : Z ⟶ Spec (CommRingCat.of k)} [IsLocallyNoetherian Z] [IsSeparated q]
    (j : Over.mk q ⟶ projectiveSpace (CommRingCat.of k) n) (hj : IsClosedImmersion j.left)
    (F : Z.Modules) (hF : Specs.SchemeFoundations.CoherentModules.IsCoherent F) (a : ℕ) :
    Module.Finite k (HSheaf q F a) := by
  letI := hj
  let N := chartSections j F
  have hqc : F.IsQuasicoherent := coherent_isQuasicoherent hF
  letI : Module.Finite k ((HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℕ) a).obj (chartSections j F).complex) :=
    ChartModules.finite_homology_of_finite_charts
      (fun s => projectiveChartRing_noetherian (A := k) {s} (Finset.singleton_nonempty s))
      N (chartSections_isLocalizing j hj F hqc) (fun s => finiteChartSections j hj F hF (Finset.singleton_nonempty s)) a
  obtain ⟨e, _, _, _⟩ := hEval q (projectiveCover j) (iSup_projectiveCover j)
    (fun r => (coordinateOpen_isAffine k n r.down).preimage j.left)
  let t := e F hqc a ≪≫
    (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (.up ℕ) a).mapIso
      (chartSectionsCechIso j F).symm
  exact Module.Finite.equiv t.toLinearEquiv.symm


end ProjectiveFiniteness

private theorem canonicalCoefficient_isQuasicoherent
    (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p)
    [IsClosedImmersion i] [Smooth (i ≫ structuralMap M)]
    (hZ : Specs.SchemeFoundations.SmoothEmbeddingAdjunction.PureDimension Z d) :
    (ωZ i (structuralMap M) d).IsQuasicoherent := by
  let q (T : Over (Spec (CommRingCat.of k))) : Prop :=
    ∀ (j : Z ⟶ T.left) [IsClosedImmersion j] [Smooth (j ≫ T.hom)],
      (ωZ j T.hom d).IsQuasicoherent
  have h : q (Specs.SchemeFoundations.SmoothEmbeddingAdjunction.projective k n) :=
    fun j _ _ => SchemeFoundations.SmoothProjectiveCanonicalLine.canonical_isQuasicoherent
      k n d j hZ
  exact (congrArg q
    (Specs.SchemeFoundations.ProjectiveTwistSheaves.model_eq (CommRingCat.of k) n M.p) ▸ h) i

private theorem finiteCohomologyOnModel
    (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p)
    [IsClosedImmersion i] [Smooth (i ≫ structuralMap M)] [IsSeparated (i ≫ structuralMap M)]
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) (a : ℕ) :
    Module.Finite k (HSheaf (i ≫ structuralMap M) E a) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (i ≫ structuralMap M)
  let T := LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness.projectiveSpace
    (CommRingCat.of k) n
  have hBase : M.C.compare.inv ≫ T.hom = structuralMap M := by
    rw [← M.C.over_base, Iso.inv_hom_id_assoc]
  let j : Over.mk (i ≫ structuralMap M) ⟶ T :=
    Over.homMk (i ≫ M.C.compare.inv) (by
      rw [Category.assoc, hBase]
      rfl)
  exact finiteCohomologyOfClosedProjective SchemeFoundations.CechEvaluationComposition.evaluationComposition
    j (inferInstanceAs (IsClosedImmersion (i ≫ M.C.compare.inv))) E
    (coherent_of_finiteLocallyFree hE) a

open Specs.SchemeFoundations.OrderedCechRoofComparison (inDerived)
open Specs.SchemeFoundations.CechDerivedUnitEvaluation (liftClass scalarOne)

variable {X : Scheme.{u}}

private abbrev sectionsAlong (r : k →+* Γ(X, ⊤)) :=
  sections (⊤ : X.Opens) ⋙ ModuleCat.restrictScalars r

private abbrev baseRingMap (p : X ⟶ Spec (CommRingCat.of k)) : k →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ p.appLE ⊤ ⊤ le_top).hom

private abbrev cechRingMap (p : X ⟶ Spec (CommRingCat.of k)) : k →+* Γ(X, ⊤) :=
  LinearAlgebraicGroups.Specs.OrderedCechComparison.groundRingHom (Over.mk p)

private theorem cechRingMap_eq (p : X ⟶ Spec (CommRingCat.of k)) :
    cechRingMap p = baseRingMap p :=
  (LinearAlgebraicGroups.Specs.OrderedCechComparison.groundRingHomOpen_top (Over.mk p)).symm.trans
    (Specs.SchemeFoundations.AffineCoverCohomology.groundRingHomOpen_eq p ⊤)

private def scalarUnitAlong (r : k →+* Γ(X, ⊤)) :
    Specs.SchemeFoundations.CechDerivedUnitEvaluation.scalarStalk (CommRingCat.of k) ⟶
      (DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
        (sectionsAlong r).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj (unit X) :=
  let f : ModuleCat.of k k ⟶ (sectionsAlong r).obj (unit X) :=
    ModuleCat.ofHom (Y := (sectionsAlong r).obj (unit X)) ((LinearMap.id : k →ₗ[k] k).smulRight
      (show (sectionsAlong r).obj (unit X) from (1 : Γ(X, ⊤))))
  (DerivedCategory.singleFunctor _ 0).map f ≫
    DerivedCategory.Plus.ι.map ((unitOnStalk (sectionsAlong r)).app (unit X))

private def sectionClassAlong (r : k →+* Γ(X, ⊤)) {E F : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived E) (inDerived F) a) :
    ShiftedHom
      ((DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
        (sectionsAlong r).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj E)
      ((DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
        (sectionsAlong r).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj F) a :=
  (liftClass x).map ((sectionsAlong r).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι)

private def evaluateAlong (r : k →+* Γ(X, ⊤)) {F : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) a) :
    (Hk k a).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
        (sectionsAlong r).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι).obj F) :=
  ((Hk k 0).shiftMap (sectionClassAlong r x) 0 a (add_zero a))
    ((Hk k 0).map (scalarUnitAlong r) (scalarOne (CommRingCat.of k)))

private theorem evaluation_change_ring_map {r s : k →+* Γ(X, ⊤)} (h : r = s)
    {F : X.Modules} (a : ℕ) (x : ShiftedHom (inDerived (unit X)) (inDerived F) (a : ℤ)) :
    (rightDerivedIso (eqToIso (congrArg sectionsAlong h)) a).hom.app F
      ((natRightDerivedIso (sectionsAlong r) a).hom.app F (evaluateAlong r x)) =
    (natRightDerivedIso (sectionsAlong s) a).hom.app F (evaluateAlong s x) := by
  subst s
  simp only [rightDerivedIso, eqToIso_refl, Iso.refl_hom, NatTrans.rightDerived_id, NatTrans.id_app]
  rfl

/-- The degree-zero unit of the source section complex. -/
def sourceSectionUnit (p : X ⟶ Spec (CommRingCat.of k)) :
    (Hk k 0).obj ((derivedSheafSections p).obj (unit X)) :=
  (Hk k 0).map (scalarUnitAlong (baseRingMap p)) (scalarOne (CommRingCat.of k))

/-- The image of a shifted morphism of sheaves under derived sections. -/
def sectionClassOver (p : X ⟶ Spec (CommRingCat.of k)) {E F : X.Modules} {a : ℤ}
    (x : ShiftedHom (inDerived E) (inDerived F) a) :
    ShiftedHom ((derivedSheafSections p).obj E) ((derivedSheafSections p).obj F) a :=
  sectionClassAlong (baseRingMap p) x

private theorem evaluation_cohomology_eq
    (p : X ⟶ Spec (CommRingCat.of k)) {F : X.Modules} (a : ℕ)
    (x : ShiftedHom (inDerived (unit X)) (inDerived F) (a : ℤ)) :
    (Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.sectionCohomology p a).hom.app F
      (((Hk k 0).shiftMap (sectionClassOver p x) 0 (a : ℤ) (add_zero _)) (sourceSectionUnit p)) =
    (Specs.SchemeFoundations.CechDerivedUnitEvaluation.sheafCohomologyComparison p a).hom.app F
      (Specs.SchemeFoundations.CechDerivedUnitEvaluation.evaluate p x) := by
  let T := baseScalars p (⊤ : X.Opens)
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  let post : ((sections (⊤ : X.Opens) ⋙ T).rightDerived a).obj F ⟶
      (T.obj (((sections (⊤ : X.Opens)).rightDerived a).obj F)) := (rightDerivedPostcompose (sections (⊤ : X.Opens)) T a).hom.app F
  have h := evaluation_change_ring_map (cechRingMap_eq p) a x
  have h' := congrArg (fun z => post z) h
  simp only [Specs.SchemeFoundations.CechDerivedUnitEvaluation.sheafCohomologyComparison,
    Specs.SchemeFoundations.AffineCoverCohomology.sectionCohomologyIso,
    Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.sectionCohomology,
    Iso.trans_hom, NatTrans.comp_app, ModuleCat.comp_apply]
  change post ((natRightDerivedIso (sectionsAlong (baseRingMap p)) a).hom.app F
      (evaluateAlong (baseRingMap p) x)) = _
  change _ = post ((rightDerivedIso (eqToIso (congrArg sectionsAlong (cechRingMap_eq p))) a).hom.app F
    ((natRightDerivedIso (sectionsAlong (cechRingMap p)) a).hom.app F
      (evaluateAlong (cechRingMap p) x)))
  exact h'.symm

open Specs.SchemeFoundations.ClosedPushforwardTraceSections
  (globalSectionClass unitSection globalSections)
open AdvancedHomologicalAlgebra.GrothendieckEdges (degreeZeroUnit stalkToDerived mappedStalkIso)
open private unitOnStalk_map from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CechDerivedUnitEvaluation

theorem sourceSectionUnit_eq (p : X ⟶ Spec (CommRingCat.of k)) :
    sourceSectionUnit p = globalSectionClass p (unit X) (unitSection p) := by
  let S := sectionsAlong (baseRingMap p)
  let f : ModuleCat.of k k ⟶ S.obj (unit X) :=
    ModuleCat.ofHom (Y := S.obj (unit X)) ((LinearMap.id : k →ₗ[k] k).smulRight
      (show S.obj (unit X) from (1 : Γ(X, ⊤))))
  let V := DerivedCategory.singleFunctor (ModuleCat.{u} k) 0
  let j := DerivedCategory.Plus.ι (C := ModuleCat.{u} k)
  let H := Hk k 0
  have hm :
      j.map ((unitOnStalk S).app (unit X)) = j.map ((stalkToDerived S).app (unit X)) := by
    rw [unitOnStalk_map]
    simp only [stalkToDerived, NatTrans.comp_app, Functor.map_comp, whiskerLeft_app]
    congr 1
    let a : S ⋙ V ≅ CochainComplex.singleFunctor X.Modules 0 ⋙
        S.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
      isoWhiskerLeft S (DerivedCategory.singleFunctorIsoCompQ _ 0) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight (HomologicalComplex.singleMapHomologicalComplex S (.up ℤ) 0).symm _ ≪≫
        Functor.associator _ _ _
    change _ = j.map (j.preimage (X := (DerivedCategory.Plus.singleFunctor _ 0).obj (S.obj (unit X)))
      (Y := DerivedCategory.Plus.Q.obj (S.mapCochainComplexPlus.obj
        ((AdvancedHomologicalAlgebra.GrothendieckEdges.stalkComplex X.Modules).obj (unit X))))
      (a.hom.app (unit X)))
    rw [Functor.map_preimage]
    simp only [a, Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom,
      whiskerLeft_app, Functor.associator_inv_app, Functor.associator_hom_app,
      isoWhiskerRight_hom, whiskerRight_app, Iso.symm_hom, Category.id_comp,
      Category.comp_id, DerivedCategory.singleFunctorIsoCompQ_hom_app]
    exact (Category.id_comp _).symm
  let e := DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0
  have hf : f (1 : k) = unitSection p := by
    change (1 : k) • (show S.obj (unit X) from (1 : Γ(X, ⊤))) = unitSection p
    rw [one_smul]
    rfl
  have h₀ : H.map (V.map f) ((e.inv.app (ModuleCat.of k k)) (1 : k)) =
      e.inv.app _ (unitSection p) := by
    rw [← hf]
    change H.map (V.map f) (e.inv.app _ (1 : k)) = e.inv.app (S.obj (unit X)) (f 1)
    have hh := (e.inv.naturality f).symm
    change e.inv.app _ ≫ H.map (V.map f) = f ≫ e.inv.app _ at hh
    exact congrArg (fun g => g (1 : k)) hh
  change H.map (V.map f ≫ j.map ((unitOnStalk S).app _))
      (e.inv.app _ (1 : k)) =
    (degreeZeroUnit S).app (unit X) (unitSection p)
  rw [hm, H.map_comp, ModuleCat.comp_apply, h₀]
  rfl

/-- Both normalized Čech class maps give the canonical cohomology classes on the unit. -/
private theorem evaluatePairingOver {X : Scheme.{u}} {J : Type u} [LinearOrder J]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : J → X.Opens}
    {e : Specs.SchemeFoundations.CechEvaluationComposition.CohomologyComparison p U}
    {E W : X.Modules} {hW : W.IsQuasicoherent}
    (T : Specs.SchemeFoundations.CechEvaluationComposition.EvaluationPairing p U e E W hW)
    (q : ℕ) :
    (∀ x : HSheaf p E q,
      (Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.sectionCohomology p q).hom.app E
        (((Hk k 0).shiftMap (sectionClassOver p (T.alpha q ((e E T.hE q).hom x)))
          0 (q : ℤ) (add_zero _)) (sourceSectionUnit p)) = x) ∧
    (∀ z : HSheaf p W q,
      (Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.sectionCohomology p q).hom.app W
        (((Hk k 0).shiftMap (sectionClassOver p (T.gamma q ((e W hW q).hom z)))
          0 (q : ℤ) (add_zero _)) (sourceSectionUnit p)) = z) := by
  obtain ⟨hα, hγ⟩ := SchemeFoundations.CechDerivedUnitEvaluation.evaluatePairing T q
  refine ⟨fun x => ?_, fun z => ?_⟩
  · exact (evaluation_cohomology_eq p q _).trans (hα x)
  · exact (evaluation_cohomology_eq p q _).trans (hγ z)

open Specs.SchemeFoundations.CechDerivedUnitEvaluation (liftClass)
open Specs.DerivedFormalization.DerivedHomModels (rHomValue)
open Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison
  (classComparisonType HasCanonicalBaseComparison)
open Specs.SchemeFoundations.ClosedPushforwardTraceSections (sectionsPushIsoType OnComplex)

open private onTopFullyFaithful from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality

private theorem scalarCohomology_inverseDuality {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) (r : ℤ)
    (v : (Hk k r).obj (((derivedSheafSections (i ≫ structuralMap M)).obj
        (dualCoefficients (ωZ i (structuralMap M) d) E))⟦(d : ℤ)⟧))
    (b : DerivedCategory.Bounded.ι.obj (pushedInput M i E) ⟶
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧)
    (hb : Represents M B.cohomology (pushedInput M i E) r
      ((Hk k r).map (B.compare E hE).inv v) b) :
    B.scalarCohomology.equiv _ (scalarStalk (CommRingCat.of k)) r
      ((Hk k r).map (B.inverseDuality E hE).hom v) =
        (B.closedSections E).inv ≫ mapShifted M r b ≫ (shiftFunctor _ r).map B.projectiveTrace := by
  let x := (Hk k r).map (B.compare E hE).inv v
  obtain ⟨b', hb', hv⟩ := B.ambientTrace (pushedInput M i E) r x
  have heq : b' = b := by
    apply (onTopFullyFaithful (P M.p)).map_injective
    change (onOpenDerived (⊤ : (P M.p).Opens)).map b' =
      (onOpenDerived (⊤ : (P M.p).Opens)).map b
    apply (cancel_mono (((onOpenDerived (⊤ : (P M.p).Opens)).commShiftIso r).hom.app
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M)))).mp
    exact hb'.trans hb.symm
  subst b'
  let c := B.closedSections E
  let F := rHomValue B.scalarModel
  let s := scalarStalk (CommRingCat.of k)
  let g := B.ambient.app (op (pushedInput M i E))
  have hnat := B.scalarCohomology.natural c.inv (𝟙 s) r ((Hk k r).map g x)
  change B.scalarCohomology.equiv _ s r
      ((Hk k r).map (F.map (Prod.mkHom c.inv.op (𝟙 s))) ((Hk k r).map g x)) =
    c.inv ≫ B.scalarCohomology.equiv _ s r ((Hk k r).map g x) ≫ (shiftFunctor _ r).map (𝟙 s)
    at hnat
  change B.scalarCohomology.equiv _ s r
      ((Hk k r).map ((B.compare E hE).inv ≫ g ≫ F.map (Prod.mkHom c.inv.op (𝟙 s))) v) = _
  rw [Functor.map_comp, Functor.map_comp]
  change B.scalarCohomology.equiv _ s r
      ((Hk k r).map (F.map (Prod.mkHom c.inv.op (𝟙 s))) ((Hk k r).map g x)) = _
  rw [hnat, hv]
  rw [(shiftFunctor (Dk k) r).map_id, Category.comp_id]

private def cupBeta {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p}
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) (b : ℕ)
    (y : HSheaf (i ≫ structuralMap M) (dualCoefficients (ωZ i (structuralMap M) d) E) b) :
    (single Z).obj E ⟶ ((single Z).obj (ωZ i (structuralMap M) d))⟦(b : ℤ)⟧ :=
  letI := Q.order
  let T := Q.evaluation E hE
  T.beta b ((Q.descent _ T.hD b).hom ((baseCohomologyValue (i ≫ structuralMap M) ⊤ b).map
    T.dualTensor.hom y))

private theorem cupBeta_represents {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (hClass : classComparisonType.{u})
    (hBase : HasCanonicalBaseComparison B.cohomology (structuralMap M))
    (hQ : ∀ (F : Z.Modules) (b : ℕ), Q.cohomology F b =
      (sheafCohomologyComparison (i ≫ structuralMap M) b).app F)
    (e : letI := B.closed.exactPush; sectionsPushIsoType i (structuralMap M))
    (he : letI := B.closed.exactPush; OnComplex i (structuralMap M) e)
    (hCompare : ∀ (E : Z.Modules) (hE : IsFiniteLocallyFree E), B.compare E hE =
      Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.comparisonOnSections
        B.regular B.augmentationIso E hE e)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) (r : ℤ) (b : ℕ)
    (hb : (d : ℤ) + r = (b : ℤ))
    (y : HSheaf (i ≫ structuralMap M) (dualCoefficients (ωZ i (structuralMap M) d) E) b) :
    let sh := ((Hk k 0).shiftIso (d : ℤ) r (b : ℤ) hb).app
      ((derivedSheafSections (i ≫ structuralMap M)).obj
        (dualCoefficients (ωZ i (structuralMap M) d) E))
    Represents M B.cohomology (pushedInput M i E) r
      ((Hk k r).map (B.compare E hE).inv (sh.inv ((Q.cohomology _ b).inv y)))
      (projectiveAdjoint M B.regular B.augmentationIso E r
        (cupBeta Q E hE b y ≫ (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _)) := by
  letI := Q.order
  letI := B.augmentationQuasiIso
  letI := B.closed.exactPush
  dsimp only [Represents]
  rw [hCompare, hQ]
  exact (hClass B.regular B.augmentation hBase e he E hE (Q.evaluation E hE) r b hb y).symm
/-- A pair of complementary shifts cancels on the trace after composition. -/
private lemma composeComplementaryShift {C : Type*} [Category* C] [HasShift C ℤ]
    {U X Y S : C} {a b d : ℤ} (h : d + -a = b) (g : b + a = d)
    (α : U ⟶ X⟦a⟧) (β : X ⟶ Y⟦b⟧) (t : Y⟦d⟧ ⟶ S) :
    α ≫ (shiftFunctor C a).map
      (β ≫ (shiftFunctorAdd' C d (-a) b h).hom.app Y ≫ (shiftFunctor C (-a)).map t) ≫
      (shiftFunctorCompIsoId C (-a) a (neg_add_cancel a)).hom.app S =
        ShiftedHom.comp α β g ≫ t := by
  let e := shiftFunctorCompIsoId C (-a) a (neg_add_cancel a)
  have hn : t⟦-a⟧'⟦a⟧' ≫ e.hom.app S = e.hom.app (Y⟦d⟧) ≫ t := e.hom.naturality t
  have hs : ((shiftFunctorAdd' C d (-a) b h).hom.app Y)⟦a⟧' ≫ e.hom.app (Y⟦d⟧) =
      (shiftFunctorAdd' C b a d g).inv.app Y := by
    have hc := shiftFunctorAdd'_assoc_inv_app d (-a) a b 0 d h (neg_add_cancel a)
      (show d + -a + a = d by rw [h, g]) Y
    change ((shiftFunctorAdd' C d (-a) b h).inv.app Y)⟦a⟧' ≫
      (shiftFunctorAdd' C b a d g).inv.app Y = _ at hc
    rw [shiftFunctorAdd'_add_zero_inv_app] at hc
    change _ = e.hom.app (Y⟦d⟧) at hc
    rw [← hc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
    rw [(shiftFunctor C a).map_id, Category.id_comp]
  simp only [Functor.map_comp, Category.assoc, ShiftedHom.comp]
  rw [hn, reassoc_of% hs]

private theorem sectionClassOver_comp {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    {E F G : X.Modules} {a b c : ℤ}
    (α : ShiftedHom ((single X).obj E) ((single X).obj F) a)
    (β : ShiftedHom ((single X).obj F) ((single X).obj G) b) (h : b + a = c) :
    sectionClassOver p (.comp α β h) =
      .comp (sectionClassOver p α)
        (sectionClassOver p β) h := by
  let j := DerivedCategory.Plus.ι (C := X.Modules)
  have hl : liftClass (ShiftedHom.comp α β h) = ShiftedHom.comp (liftClass α) (liftClass β) h := by
    apply j.map_injective
    apply (cancel_mono ((j.commShiftIso c).hom.app _)).mp
    change ShiftedHom.map (liftClass (ShiftedHom.comp α β h)) j =
      ShiftedHom.map (ShiftedHom.comp (liftClass α) (liftClass β) h) j
    rw [ShiftedHom.map_comp, SchemeFoundations.CechDerivedUnitEvaluation.liftClass_map,
      SchemeFoundations.CechDerivedUnitEvaluation.liftClass_map,
      SchemeFoundations.CechDerivedUnitEvaluation.liftClass_map]
  change ShiftedHom.map (liftClass _) _ = _
  rw [hl, ShiftedHom.map_comp]
  rfl

/-- Degree-zero evaluation of a shifted class after applying derived sections. -/
def evaluateOver {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    {F : X.Modules} {a : ℤ}
    (x : ShiftedHom ((single X).obj (unit X)) ((single X).obj F) a)
    (v : (Hk k 0).obj ((derivedSheafSections p).obj (unit X))) :
    (Hk k a).obj ((derivedSheafSections p).obj F) :=
  ((Hk k 0).shiftMap (sectionClassOver p x) 0 a (add_zero a)) v

theorem cupCompatibility_of_shiftedComparison
    {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (hClass : classComparisonType.{u})
    (hBase : HasCanonicalBaseComparison B.cohomology (structuralMap M))
    (hQ : ∀ (F : Z.Modules) (b : ℕ), Q.cohomology F b =
      (sheafCohomologyComparison (i ≫ structuralMap M) b).app F)
    (e : letI := B.closed.exactPush; sectionsPushIsoType i (structuralMap M))
    (he : letI := B.closed.exactPush; OnComplex i (structuralMap M) e)
    (hCompare : ∀ (E : Z.Modules) (hE : IsFiniteLocallyFree E), B.compare E hE =
      Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison.comparisonOnSections
        B.regular B.augmentationIso E hE e)
    (v : (Hk k 0).obj ((derivedSheafSections (i ≫ structuralMap M)).obj (unit Z)))
    (hEval : letI := Q.order
      ∀ (E : Z.Modules) (hE : IsFiniteLocallyFree E) (q : ℕ),
        let T := Q.evaluation E hE
        (∀ x : HSheaf (i ≫ structuralMap M) E q,
          (Q.cohomology E q).hom
            (evaluateOver (i ≫ structuralMap M) (T.alpha q ((Q.descent E T.hE q).hom x)) v) = x) ∧
        (∀ z : HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) q,
          (Q.cohomology _ q).hom
            (evaluateOver (i ≫ structuralMap M)
              (T.gamma q ((Q.descent _ Q.quasicoherent q).hom z)) v) = z))
    (hTraceMap : ∀ (E : Z.Modules) (r : ℤ) (q : ℕ) (hq : (d : ℤ) + r = (q : ℤ))
      (β : ShiftedHom ((single Z).obj E) ((single Z).obj (ωZ i (structuralMap M) d)) (q : ℤ)),
      mapShifted M r (projectiveAdjoint M B.regular B.augmentationIso E r
        (β ≫ (shiftFunctorAdd' _ (d : ℤ) r (q : ℤ) hq).hom.app _)) ≫
          (shiftFunctor _ r).map B.projectiveTrace =
      (B.closedSections E).hom ≫ sectionClassOver (i ≫ structuralMap M) β ≫
        (shiftFunctorAdd' _ (d : ℤ) r (q : ℤ) hq).hom.app _ ≫
          (shiftFunctor _ r).map (canonicalDerivedTrace B)) :
    CupCompatibility B Q (canonicalTraceValue B) := by
  letI := Q.order
  intro E hE a b hab x y
  subst d
  dsimp only
  let d := a + b
  let p := i ≫ structuralMap M
  let W := ωZ i (structuralMap M) d
  let T := Q.evaluation E hE
  let hb : (d : ℤ) + -(a : ℤ) = (b : ℤ) := by dsimp [d]; omega
  let hg : (b : ℤ) + (a : ℤ) = (d : ℤ) := by dsimp [d]; omega
  let α := T.alpha a ((Q.descent E T.hE a).hom x)
  let β := cupBeta Q E hE b y
  let z := T.tensorCup a b x y
  let γ := T.gamma d ((Q.descent W Q.quasicoherent d).hom z)
  let t := canonicalDerivedTrace B
  have hα : (Q.cohomology E a).inv x = evaluateOver p α v := by
    apply (Q.cohomology E a).toLinearEquiv.injective
    change (Q.cohomology E a).hom ((Q.cohomology E a).inv x) =
      (Q.cohomology E a).hom (evaluateOver p α v)
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    exact ((hEval E hE a).1 x).symm
  have hγ : (Q.cohomology W d).inv z = evaluateOver p γ v := by
    apply (Q.cohomology W d).toLinearEquiv.injective
    change (Q.cohomology W d).hom ((Q.cohomology W d).inv z) =
      (Q.cohomology W d).hom (evaluateOver p γ v)
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    exact ((hEval E hE d).2 z).symm
  have hcomp : γ = ShiftedHom.comp α β hg :=
    T.composition a b x ((baseCohomologyValue p ⊤ b).map T.dualTensor.hom y)
  let β' := β ≫ (shiftFunctorAdd' _ (d : ℤ) (-(a : ℤ)) (b : ℤ) hb).hom.app _
  let q := projectiveAdjoint M B.regular B.augmentationIso E (-(a : ℤ)) β'
  have hφ := scalarCohomology_inverseDuality B E hE (-(a : ℤ)) _ q
    (cupBeta_represents B Q hClass hBase hQ e he hCompare E hE _ b hb y)
  rw [hφ, hα]
  rw [hTraceMap E (-(a : ℤ)) b hb β, Iso.inv_hom_id_assoc]
  change scalarValue _ (evaluateOver p α v) = canonicalTraceValue B z
  let Y := (derivedSheafSections p).obj W
  let S := scalarStalk (CommRingCat.of k)
  let F₀ := Hk k 0
  let s := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).hom.app
    (ModuleCat.of k k)
  let c := ((Hk k 0).shiftIso (d : ℤ) 0 (d : ℤ) (add_zero _)).app Y
  let Fα := sectionClassOver p α
  let Fβ := sectionClassOver p β
  let Fγ := sectionClassOver p γ
  let A := (shiftFunctorAdd' (Dk k) (d : ℤ) (-(a : ℤ)) (b : ℤ) hb).hom.app Y
  let B₀ := (shiftFunctorCompIsoId (Dk k) (-(a : ℤ)) (a : ℤ) (neg_add_cancel _)).hom.app S
  let f := Fβ ≫ A ≫ (shiftFunctor _ (-(a : ℤ))).map t
  have h : Fα ≫ (shiftFunctor _ (a : ℤ)).map f ≫ B₀ = Fγ ≫ t := by
    rw [show Fγ = ShiftedHom.comp Fα Fβ hg from
      (congrArg (sectionClassOver p) hcomp).trans (sectionClassOver_comp p α β hg)]
    exact composeComplementaryShift hb hg Fα Fβ t
  have hl := F₀.shiftIso_hom_app_comp_shiftMap_of_add_eq_zero f (a : ℤ) (add_neg_cancel _)
    (a : ℤ) 0 (neg_add_cancel _)
  change ((F₀.shiftIso (a : ℤ) 0 (a : ℤ) (add_zero _)).hom.app _) ≫
    (Hk k (a : ℤ)).map f ≫ ((F₀.shiftIso (-(a : ℤ)) (a : ℤ) 0 (neg_add_cancel _)).hom.app S) =
      F₀.map ((shiftFunctor _ (a : ℤ)).map f ≫ B₀) at hl
  have hL : scalarValue f (evaluateOver p α v) = s (F₀.map (Fγ ≫ t) v) := by
    change s ((F₀.map Fα ≫ (((F₀.shiftIso (a : ℤ) 0 (a : ℤ) (add_zero _)).hom.app _) ≫
      (Hk k (a : ℤ)).map f ≫ ((F₀.shiftIso (-(a : ℤ)) (a : ℤ) 0 (neg_add_cancel _)).hom.app S))) v) =
        s (F₀.map (Fγ ≫ t) v)
    rw [hl, ← F₀.map_comp]
    exact congrArg (fun g => s (F₀.map g v)) h
  rw [hL]
  change s (F₀.map (Fγ ≫ t) v) = s (F₀.map t (c.inv (((sheafCohomologyComparison p d).app W).inv z)))
  rw [← hQ]
  apply Eq.trans _ (congrArg (fun w : (Hk k (d : ℤ)).obj Y => s (F₀.map t (c.inv w))) hγ.symm)
  change s (F₀.map (Fγ ≫ t) v) = s (F₀.map t (c.inv (c.hom (F₀.map Fγ v))))
  have hh : c.inv (c.hom (F₀.map Fγ v)) = F₀.map Fγ v :=
    c.toLinearEquiv.symm_apply_apply _
  rw [hh, F₀.map_comp, ModuleCat.comp_apply]


private theorem hypercohomologyShift_naturality {X : Scheme.{u}} (U : X.Opens)
    {K L : DerivedCategory.Plus X.Modules} (f : K ⟶ L) (s r : ℤ) :
    (hypercohomology U r).map ((shiftFunctor _ s).map f) ≫ (hypercohomologyShift U L s r).hom =
      (hypercohomologyShift U K s r).hom ≫ (hypercohomology U (s + r)).map f := by
  let R := (sections U).rightDerivedFunctorPlus
  let H (j : ℤ) := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) j
  let S := (H 0).shiftIso s r (s + r) rfl
  change (H r).map (R.map ((shiftFunctor _ s).map f)) ≫
      ((H r).map ((R.commShiftIso s).hom.app L) ≫ S.hom.app (R.obj L)) =
    ((H r).map ((R.commShiftIso s).hom.app K) ≫ S.hom.app (R.obj K)) ≫
      (H (s + r)).map (R.map f)
  rw [← (H r).map_comp_assoc, R.commShiftIso_hom_naturality, (H r).map_comp, Category.assoc]
  rw [show (H r).map ((shiftFunctor _ s).map (R.map f)) ≫ S.hom.app (R.obj L) =
      S.hom.app (R.obj K) ≫ (H (s + r)).map (R.map f) from S.hom.naturality (R.map f)]
  rw [Category.assoc]

private theorem sectionShift_first_naturality
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
    (C : SectionsComparison D) {G G' : DerivedCategory.Bounded X.Modules} (f : G ⟶ G')
    (L : DerivedCategory.Plus X.Modules) (s : ℤ) :
    letI : (homInSecond D G).CommShift ℤ := D.secondShift G
    letI : (homInSecond D G').CommShift ℤ := D.secondShift G'
    (baseSections p).map ((D.rHom X).map (X := (op G', L⟦s⟧)) (Y := (op G, L⟦s⟧)) (f.op, 𝟙 (L⟦s⟧)) ≫
      ((homInSecond D G).commShiftIso s).hom.app L) =
    (baseSections p).map (((homInSecond D G').commShiftIso s).hom.app L ≫
      (shiftFunctor _ s).map ((D.rHom X).map (X := (op G', L)) (Y := (op G, L)) (f.op, 𝟙 L))) := by
  let F := homInSecond D G
  let F' := homInSecond D G'
  letI : F.CommShift ℤ := D.secondShift G
  letI : F'.CommShift ℤ := D.secondShift G'
  let U : X.Opens := ⊤
  let u₀ : F'.obj L ⟶ F.obj L := (D.rHom X).map (X := (op G', L)) (Y := (op G, L)) (f.op, 𝟙 L)
  let u₁ : F'.obj (L⟦s⟧) ⟶ F.obj (L⟦s⟧) := (D.rHom X).map (X := (op G', L⟦s⟧)) (Y := (op G, L⟦s⟧)) (f.op, 𝟙 (L⟦s⟧))
  let e : F.obj (L⟦s⟧) ⟶ (F.obj L)⟦s⟧ := (F.commShiftIso s).hom.app L
  let e' : F'.obj (L⟦s⟧) ⟶ (F'.obj L)⟦s⟧ := (F'.commShiftIso s).hom.app L
  let v := u₁ ≫ e
  let w := e' ≫ (shiftFunctor _ s).map u₀
  change (baseSections p).map v = (baseSections p).map w
  apply (SchemeFoundations.AmbientProjectiveTraceDuality.cohomologyMaps_bijective _ _).injective
  funext r
  change (baseHypercohomology p U r).map v = (baseHypercohomology p U r).map w
  have h : (hypercohomology U r).map v = (hypercohomology U r).map w := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((hypercohomology U r).map v) x = ((hypercohomology U r).map w) x
    let A := hypercohomology U r
    let B := hypercohomology U (s + r)
    let I := hypercohomologyShift U (F.obj L) s r
    let I' := hypercohomologyShift U (F'.obj L) s r
    apply (I.toLinearEquiv.trans (C.comparison U G L (s + r))).injective
    have hn := congrArg (fun l : A.obj ((F'.obj L)⟦s⟧) ⟶ B.obj (F.obj L) => l (A.map e' x))
      (hypercohomologyShift_naturality U u₀ s r)
    change I.hom (A.map ((shiftFunctor _ s).map u₀) (A.map e' x)) =
      B.map u₀ (I'.hom (A.map e' x)) at hn
    change C.comparison U G L (s + r) (I.hom (A.map v x)) =
      C.comparison U G L (s + r) (I.hom (A.map w x))
    simp only [v, w, Functor.map_comp, ModuleCat.comp_apply]
    rw [hn]
    have h₁ := C.shiftSecond U G L s r (A.map u₁ x)
    have h₂ := C.shiftSecond U G' L s r x
    have h₃ := C.naturality U f (𝟙 (L⟦s⟧)) r x
    have h₄ := C.naturality U f (𝟙 L) (s + r) (I'.hom (A.map e' x))
    dsimp only at h₁ h₂
    change C.comparison U G L (s + r) (I.hom (A.map e (A.map u₁ x))) = _ at h₁
    change C.comparison U G' L (s + r) (I'.hom (A.map e' x)) = _ at h₂
    change C.comparison U G (L⟦s⟧) r (A.map u₁ x) = _ at h₃
    change C.comparison U G L (s + r) (B.map u₀ (I'.hom (A.map e' x))) = _ at h₄
    rw [h₁, h₄, h₂, h₃]
    simp [Category.assoc]
  apply (cancel_mono ((C.baseIso p U r).hom.app _)).mp
  rw [(C.baseIso p U r).hom.naturality, (C.baseIso p U r).hom.naturality]
  change _ ≫ (baseScalars p U).map ((hypercohomology U r).map v) =
    _ ≫ (baseScalars p U).map ((hypercohomology U r).map w)
  rw [h]


private theorem comparisonOnSections_natural
    (hNatural : comparisonNaturalityType.{u})
    {k : Type u} [Field k] {Z P : Scheme.{u}} {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
    {n d : ℕ} (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (e : letI := A.exactPush; sectionsPushIsoType i p)
    {E E' : Z.Modules} (hE : IsFiniteLocallyFree E) (hE' : IsFiniteLocallyFree E')
    (f : E ⟶ E') :
    let N := (stalk P).obj (ωP p n)⟦(n : ℤ)⟧
    (baseSections p).map ((D.rHom P).map
      (X := (op (pushedSource i E'), N)) (Y := (op (pushedSource i E), N))
      ((pushedSourceMap i f).op, 𝟙 N)) ≫ (comparisonOnSections K ρ E hE e).hom =
      (comparisonOnSections K ρ E' hE' e).hom ≫ (shiftFunctor _ (d : ℤ)).map
        ((baseSections (i ≫ p)).map
          ((stalk Z).map (dualCoefficientMap (W := ωZ i p d) f))) := by
  letI := A.exactPush
  let F₀ := baseSections p
  let F₁ := baseSections (i ≫ p)
  let V := homInSecond D (pushedSource i E)
  let V' := homInSecond D (pushedSource i E')
  letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
  letI : V'.CommShift ℤ := D.secondShift (pushedSource i E')
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let L := (injectiveQ P).obj I
  let a : (stalk P).obj (ωP p n) ≅ L := j.preimageIso (ρ ≪≫ (injectiveQIso I).symm)
  let an := (shiftFunctor _ (n : ℤ)).map a.hom
  let u (M : DerivedCategory.Plus P.Modules) : V'.obj M ⟶ V.obj M :=
    (D.rHom P).map (X := (op (pushedSource i E'), M)) (Y := (op (pushedSource i E), M))
      ((pushedSourceMap i f).op, 𝟙 M)
  let WC := dualCoefficientMap (W := ωZ i p d) f
  let W := tensor (dual E) (ωZ i p d)
  let W' := tensor (dual E') (ωZ i p d)
  let b := (stalk P).map ((push i).map WC)
  let c (Y : Z.Modules) := DerivedCategory.Plus.ι.mapIso (sectionsStalkIso i p e Y)
  let l : (V.obj L)⟦(n : ℤ)⟧ ⟶ ((stalk P).obj ((push i).obj W))⟦(d : ℤ)⟧ :=
    (j.preimageIso (((j.commShiftIso (n : ℤ)).app (V.obj L)) ≪≫ K.compare E hE ≪≫
      ((j.commShiftIso (d : ℤ)).symm.app ((stalk P).obj ((push i).obj W))))).hom
  let l' : (V'.obj L)⟦(n : ℤ)⟧ ⟶ ((stalk P).obj ((push i).obj W'))⟦(d : ℤ)⟧ :=
    (j.preimageIso (((j.commShiftIso (n : ℤ)).app (V'.obj L)) ≪≫ K.compare E' hE' ≪≫
      ((j.commShiftIso (d : ℤ)).symm.app ((stalk P).obj ((push i).obj W'))))).hom
  have ha : u _ ≫ V.map an = V'.map an ≫ u (L⟦(n : ℤ)⟧) := by
    change (D.rHom P).map (_, _) ≫ (D.rHom P).map (_, _) =
      (D.rHom P).map (_, _) ≫ (D.rHom P).map (_, _)
    rw [← (D.rHom P).map_comp, ← (D.rHom P).map_comp]
    congr 1
    apply Prod.hom_ext <;> simp
  have hb : F₀.map (u (L⟦(n : ℤ)⟧) ≫ (V.commShiftIso (n : ℤ)).hom.app L) =
      F₀.map ((V'.commShiftIso (n : ℤ)).hom.app L ≫ (shiftFunctor _ (n : ℤ)).map (u L)) :=
    sectionShift_first_naturality p C (pushedSourceMap i f) L n
  have hl : (shiftFunctor _ (n : ℤ)).map (u L) ≫ l =
      l' ≫ (shiftFunctor _ (d : ℤ)).map b := by
    apply j.map_injective
    simp only [Functor.map_comp, l, l', Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom]
    let jn := j.commShiftIso (n : ℤ)
    let jd := j.commShiftIso (d : ℤ)
    let KE := (K.compare E hE).hom
    let KE' := (K.compare E' hE').hom
    change j.map ((shiftFunctor _ (n : ℤ)).map (u L)) ≫
        jn.hom.app (V.obj L) ≫ KE ≫ jd.inv.app ((stalk P).obj ((push i).obj W)) =
      (jn.hom.app (V'.obj L) ≫ KE' ≫ jd.inv.app ((stalk P).obj ((push i).obj W'))) ≫
        j.map ((shiftFunctor _ (d : ℤ)).map b)
    have h := hNatural K hE hE' f
    change (shiftFunctor _ (n : ℤ)).map (j.map (u L)) ≫ KE =
      KE' ≫ (shiftFunctor _ (d : ℤ)).map (j.map b) at h
    erw [j.commShiftIso_hom_naturality_assoc (u L) (n : ℤ)]
    erw [← Category.assoc ((shiftFunctor _ (n : ℤ)).map (j.map (u L))) KE, h]
    simp only [Category.assoc]
    erw [j.commShiftIso_inv_naturality b (d : ℤ)]
  have hc : F₀.map b ≫ (c W).hom = (c W').hom ≫ F₁.map ((stalk Z).map WC) := by
    change DerivedCategory.Plus.ι.map ((derivedGlobalSections p).map b) ≫
        DerivedCategory.Plus.ι.map (sectionsStalkIso i p e W).hom =
      DerivedCategory.Plus.ι.map (sectionsStalkIso i p e W').hom ≫
        DerivedCategory.Plus.ι.map ((derivedGlobalSections (i ≫ p)).map ((stalk Z).map WC))
    simp only [← Functor.map_comp]
    congr 1
    let x := (exactPushStalkValue i).symm
    have hx := x.hom.naturality WC
    have he := e.hom.naturality ((stalk Z).map WC)
    change (derivedGlobalSections p).map ((exactPush i).map ((stalk Z).map WC)) ≫
        e.hom.app ((stalk Z).obj W) =
      e.hom.app ((stalk Z).obj W') ≫ (derivedGlobalSections (i ≫ p)).map ((stalk Z).map WC) at he
    change b ≫ x.hom.app W =
      x.hom.app W' ≫ (exactPush i).map ((stalk Z).map WC) at hx
    change (derivedGlobalSections p).map b ≫
        ((derivedGlobalSections p).map (x.hom.app W) ≫ e.hom.app ((stalk Z).obj W)) =
      ((derivedGlobalSections p).map (x.hom.app W') ≫ e.hom.app ((stalk Z).obj W')) ≫
        (derivedGlobalSections (i ≫ p)).map ((stalk Z).map WC)
    rw [← (derivedGlobalSections p).map_comp_assoc, hx, (derivedGlobalSections p).map_comp,
      Category.assoc, he, Category.assoc]
  change F₀.map (u _) ≫
      (F₀.map (V.map an ≫ (V.commShiftIso (n : ℤ)).hom.app L ≫ l) ≫
        (F₀.commShiftIso (d : ℤ)).hom.app _ ≫ (shiftFunctor _ (d : ℤ)).map (c W).hom) =
      (F₀.map (V'.map an ≫ (V'.commShiftIso (n : ℤ)).hom.app L ≫ l') ≫
        (F₀.commShiftIso (d : ℤ)).hom.app _ ≫ (shiftFunctor _ (d : ℤ)).map (c W').hom) ≫
          (shiftFunctor _ (d : ℤ)).map (F₁.map ((stalk Z).map WC))
  simp only [F₀.map_comp, Category.assoc]
  erw [← F₀.map_comp_assoc (u _) (V.map an), ha, F₀.map_comp, Category.assoc]
  erw [← F₀.map_comp_assoc (u (L⟦(n : ℤ)⟧)) ((V.commShiftIso (n : ℤ)).hom.app L),
    hb, F₀.map_comp, Category.assoc]
  erw [← F₀.map_comp_assoc ((shiftFunctor _ (n : ℤ)).map (u L)) l, hl, F₀.map_comp,
    Category.assoc, F₀.commShiftIso_hom_naturality_assoc b (d : ℤ)]
  erw [← (shiftFunctor _ (d : ℤ)).map_comp (F₀.map b) (c W).hom, hc,
    (shiftFunctor _ (d : ℤ)).map_comp, Category.assoc]

private theorem map_nested_shift {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {X Y : C} {d r b : ℤ} (hb : d + r = b) (β : ShiftedHom X Y b) :
    (ShiftedHom.map (β ≫ (shiftFunctorAdd' C d r b hb).hom.app Y) F) ≫
        ((F.commShiftIso d).hom.app Y)⟦r⟧' =
      β.map F ≫ (shiftFunctorAdd' D d r b hb).hom.app (F.obj Y) := by
  let β' : ShiftedHom X (Y⟦d⟧) r :=
    β ≫ (shiftFunctorAdd' C d r b hb).hom.app Y
  have h := ShiftedHom.map_comp β' (𝟙 (Y⟦d⟧)) hb F
  have hβ : β'.comp (𝟙 (Y⟦d⟧)) hb = β := by simp [β', ShiftedHom.comp]
  rw [hβ] at h
  apply (cancel_mono ((shiftFunctorAdd' D d r b hb).inv.app (F.obj Y))).mp
  simp only [ShiftedHom.comp, ShiftedHom.map,
    Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h ⊢
  simpa [β'] using h.symm

private theorem map_unshifted_comp {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D) [F.CommShift ℤ]
    {X X' Y Y' : C} {r : ℤ} (u : X' ⟶ X) (b : ShiftedHom X Y r) (v : Y ⟶ Y') :
    ShiftedHom.map (u ≫ b ≫ v⟦r⟧') F =
      F.map u ≫ b.map F ≫ (F.map v)⟦r⟧' := by
  simp only [ShiftedHom.map, Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality]


private theorem transported_trace_shift {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (P : C ⥤ D) (G : D ⥤ E) (S : C ⥤ E) [P.CommShift ℤ] [G.CommShift ℤ] [S.CommShift ℤ]
    (e : P ⋙ G ≅ S) [e.hom.CommShift ℤ] {Y : C} {V T : D}
    (d : ℤ) (v : P.obj Y ⟶ V) (t : V⟦d⟧ ⟶ T) :
    (S.commShiftIso d).inv.app Y ≫ e.inv.app (Y⟦d⟧) ≫
        G.map ((P.commShiftIso d).hom.app Y ≫ v⟦d⟧' ≫ t) =
      (e.inv.app Y ≫ G.map v)⟦d⟧' ≫ (G.commShiftIso d).inv.app V ≫ G.map t := by
  have he := NatTrans.shift_app_comm e.inv d Y
  have hv := (G.commShiftIso d).inv.naturality v
  simp only [Functor.commShiftIso_comp_hom_app] at he
  simp only [Functor.map_comp, Category.assoc]
  have he' :
      (S.commShiftIso d).inv.app Y ≫ e.inv.app (Y⟦d⟧) ≫
          G.map ((P.commShiftIso d).hom.app Y) =
        (e.inv.app Y)⟦d⟧' ≫ (G.commShiftIso d).inv.app (P.obj Y) := by
    apply (cancel_mono ((G.commShiftIso d).hom.app (P.obj Y))).mp
    simp only [Category.assoc, Iso.inv_hom_id_app]
    rw [← he, Iso.inv_hom_id_app_assoc]
    exact (Category.comp_id _).symm
  rw [reassoc_of% he', ← reassoc_of% hv]

private theorem transported_trace_map {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
    (P : C ⥤ D) (G : D ⥤ E) (S : C ⥤ E) [P.CommShift ℤ] [G.CommShift ℤ] [S.CommShift ℤ]
    (e : P ⋙ G ≅ S) [e.hom.CommShift ℤ] {X Y : C} {U V T : D}
    {d r b : ℤ} (hb : d + r = b) (β : ShiftedHom X Y b)
    (u : U ⟶ P.obj X) (v : P.obj Y ⟶ V) (t : V⟦d⟧ ⟶ T) :
    ShiftedHom.map
        (u ≫ ShiftedHom.map (β ≫ (shiftFunctorAdd' C d r b hb).hom.app Y) P ≫
          ((P.commShiftIso d).hom.app Y ≫ v⟦d⟧' ≫ t)⟦r⟧') G =
      (G.map u ≫ e.hom.app X) ≫ β.map S ≫
        (shiftFunctorAdd' E d r b hb).hom.app (S.obj Y) ≫
        ((e.inv.app Y ≫ G.map v)⟦d⟧' ≫ (G.commShiftIso d).inv.app V ≫ G.map t)⟦r⟧' := by
  let a : ShiftedHom X (Y⟦d⟧) r :=
    β ≫ (shiftFunctorAdd' C d r b hb).hom.app Y
  let f := (P.commShiftIso d).hom.app Y ≫ v⟦d⟧' ≫ t
  change ShiftedHom.map (u ≫ a.map P ≫ f⟦r⟧') G = _
  rw [map_unshifted_comp, ← ShiftedHom.comp_map]
  have h := ShiftedHom.map_naturality a e.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at h
  have h' : a.map (P ⋙ G) =
      e.hom.app X ≫ a.map S ≫ (e.inv.app (Y⟦d⟧))⟦r⟧' := by
    rw [← Category.assoc (e.hom.app X), ← h, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, (shiftFunctor E r).map_id, Category.comp_id]
  rw [h', Category.assoc, Category.assoc, ← Functor.map_comp]
  have hT := transported_trace_shift P G S e d v t
  have hT' := congrArg (fun g => (S.commShiftIso d).hom.app Y ≫ g) hT
  simp only [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp] at hT'
  have hT'' : e.inv.app (Y⟦d⟧) ≫ G.map f =
      (S.commShiftIso d).hom.app Y ≫
        ((e.inv.app Y ≫ G.map v)⟦d⟧' ≫ (G.commShiftIso d).inv.app V ≫ G.map t) := by
    simpa only [Category.assoc, f] using hT'
  rw [Category.assoc, hT'']
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (a.map S), show a.map S ≫ ((S.commShiftIso d).hom.app Y)⟦r⟧' = _ from map_nested_shift S hb β]
  simp only [Category.assoc]


private def closedTraceMorphism {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    (sheafStalk ((push i).obj (ωZ i (structuralMap M) d)))⟦(d : ℤ)⟧ ⟶ shiftedTopForms M :=
  let W := ωZ i (structuralMap M) d
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let F := pushDerived B.closed
  let v := (viaPushSingle B.closed W).inv
  j.preimage
    ((j.commShiftIso (d : ℤ)).hom.app (sheafStalk ((push i).obj W)) ≫
      v⟦(d : ℤ)⟧' ≫ (F.commShiftIso (d : ℤ)).inv.app ((single Z).obj W) ≫
        projectiveCounit B)

private def pushedClosedInput {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) (E : Z.Modules) :
    (boundedToPlus _).obj (pushedInput M i E) ⟶
      (letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush; (exactPush i).obj (sheafStalk E)) :=
  letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
  (pushedInputIso M i B.closed E).hom ≫ (exactPushStalkValue i).inv.app E

private theorem closedPush_trace_morphism {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) (E : Z.Modules) {r b : ℤ}
    (hb : (d : ℤ) + r = b)
    (β : ShiftedHom ((single Z).obj E) ((single Z).obj (ωZ i (structuralMap M) d)) b) :
    letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
    let W := ωZ i (structuralMap M) d
    let V := sheafStalk W
    let a := liftClass β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app V
    let f := ((exactPush i).commShiftIso (d : ℤ)).hom.app V ≫
      ((exactPushStalkValue i).hom.app W)⟦(d : ℤ)⟧' ≫ closedTraceMorphism B
    ShiftedHom.map (pushedClosedInput B E ≫ (ShiftedHom.map a (exactPush i)) ≫ f⟦r⟧')
      (DerivedCategory.Plus.ι (C := (P M.p).Modules)) =
      projectiveAdjoint M B.regular B.augmentationIso E r
        (β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app _) := by
  letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
  let W := ωZ i (structuralMap M) d
  let V := sheafStalk W
  let F := pushDerived B.closed
  let R := exactPush i
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let jZ := DerivedCategory.Plus.ι (C := Z.Modules)
  let t := closedTraceMorphism B
  let v := (exactPushStalkValue i).hom.app W
  let a : ShiftedHom (sheafStalk E) (V⟦(d : ℤ)⟧) r :=
    liftClass β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app V
  let f := (R.commShiftIso (d : ℤ)).hom.app V ≫ v⟦(d : ℤ)⟧' ≫ t
  change ShiftedHom.map (pushedClosedInput B E ≫ a.map R ≫ f⟦r⟧') j = _
  rw [map_unshifted_comp, projectiveAdjoint_factor]
  have hu : j.map (pushedClosedInput B E) =
      ((push i).mapDerivedCategoryFactors.app (shapeSingle Z E)).inv := by
    simp only [pushedClosedInput, pushedInputIso, Functor.map_comp, Functor.preimageIso_hom,
      Iso.trans_hom, Iso.symm_hom]
    dsimp only [j]
    rw [Functor.map_preimage]
    simp only [Category.assoc]
    have hvE : DerivedCategory.Plus.ι.map ((exactPushStalkValue i).inv.app E) =
        (viaPushSingle B.closed E).inv := by
      simp only [exactPushStalkValue, FullyFaithful.preimageIso_inv,
        FullyFaithful.whiskeringRight_preimage_app, FullyFaithful.map_preimage]
      rfl
    rw [hvE]
    change _ ≫ (viaPushSingle B.closed E).hom ≫ (viaPushSingle B.closed E).inv = _
    rw [Iso.hom_inv_id, Category.comp_id]
  let eR : R ⋙ j ≅ jZ ⋙ F := ObjectProperty.liftCompιIso _ _ _
  haveI : eR.hom.CommShift ℤ := by
    dsimp only [eR, R, exactPush]
    infer_instance
  have hj : (a.map R).map j = (a.map jZ).map F := by
    rw [← ShiftedHom.comp_map, ← ShiftedHom.comp_map]
    have h := ShiftedHom.map_naturality a eR.hom
    rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at h
    change _ ≫ (shiftFunctor _ r).map (𝟙 _) = 𝟙 _ ≫ _ at h
    simpa only [(shiftFunctor _ r).map_id, Category.comp_id, Category.id_comp] using h
  have ha : a.map jZ = β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app (jZ.obj V) ≫
      ((jZ.commShiftIso (d : ℤ)).inv.app V)⟦r⟧' := by
    have h := map_nested_shift jZ hb (liftClass β)
    rw [SchemeFoundations.CechDerivedUnitEvaluation.liftClass_map] at h
    apply (cancel_mono (((jZ.commShiftIso (d : ℤ)).hom.app V)⟦r⟧')).mp
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
    refine h.trans ?_
    erw [(shiftFunctor (DC Z) r).map_id, Category.comp_id]
  have hf : j.map f =
      F.map ((jZ.commShiftIso (d : ℤ)).hom.app V) ≫ projectiveCounit B := by
    have hv : j.map v = (viaPushSingle B.closed W).hom := by
      simp only [j, v, exactPushStalkValue, FullyFaithful.preimageIso_hom,
        FullyFaithful.whiskeringRight_preimage_app, FullyFaithful.map_preimage]
      rfl
    have hR : j.map ((R.commShiftIso (d : ℤ)).hom.app V) ≫
        (j.commShiftIso (d : ℤ)).hom.app (R.obj V) =
        F.map ((jZ.commShiftIso (d : ℤ)).hom.app V) ≫
          (F.commShiftIso (d : ℤ)).hom.app (jZ.obj V) := by
      -- Exact pushforward in the bounded-below category is the lifted exact functor.
      have heR := NatTrans.shift_app_comm eR.hom (d : ℤ) V
      have hid (L : DerivedCategory.Plus Z.Modules) : eR.hom.app L = 𝟙 _ := rfl
      simp only [hid, Functor.commShiftIso_comp_hom_app, (shiftFunctor _ (d : ℤ)).map_id,
        Category.id_comp] at heR
      exact (Category.comp_id _).symm.trans heR
    have hnat := (j.commShiftIso (d : ℤ)).hom.naturality v
    change j.map (v⟦(d : ℤ)⟧') ≫ (j.commShiftIso (d : ℤ)).hom.app _ =
      (j.commShiftIso (d : ℤ)).hom.app _ ≫ (j.map v)⟦(d : ℤ)⟧' at hnat
    have ht : j.map t =
        (j.commShiftIso (d : ℤ)).hom.app (sheafStalk ((push i).obj W)) ≫
          ((viaPushSingle B.closed W).inv)⟦(d : ℤ)⟧' ≫
          (F.commShiftIso (d : ℤ)).inv.app ((single Z).obj W) ≫ projectiveCounit B := by
      dsimp only [t, j, closedTraceMorphism]
      rw [Functor.map_preimage]
    simp only [f, Functor.map_comp, ht]
    rw [reassoc_of% hnat, reassoc_of% hR, hv, ← Functor.map_comp_assoc, Iso.hom_inv_id]
    erw [(shiftFunctor _ (d : ℤ)).map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  rw [hu, hj, ha, hf]
  simp only [ShiftedHom.map, applyShifted, Functor.map_comp, Category.assoc]
  rw [← Functor.commShiftIso_hom_naturality_assoc, ← F.map_comp_assoc]
  have hcan : ((jZ.commShiftIso (d : ℤ)).inv.app V)⟦r⟧' ≫
      ((jZ.commShiftIso (d : ℤ)).hom.app V)⟦r⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app]
    exact (shiftFunctor _ r).map_id _
  have hcanF :
      F.map (((jZ.commShiftIso (d : ℤ)).inv.app V)⟦r⟧') ≫
      F.map (((jZ.commShiftIso (d : ℤ)).hom.app V)⟦r⟧') = 𝟙 _ := by
    rw [← F.map_comp, hcan]
    exact F.map_id _
  rw [reassoc_of% hcanF]
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- Applying derived sections and the projective trace to a shifted annihilator
adjoint agrees with applying sections to the source morphism and composing
with the same counit trace on the canonical sheaf. -/
theorem adjointTrace_eq_sectionClass {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
    letI : (derivedGlobalSections (structuralMap M)).CommShift ℤ := by
      unfold derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
      infer_instance
    letI : (derivedGlobalSections (i ≫ structuralMap M)).CommShift ℤ := by
      unfold derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
      infer_instance
    ∀ (e : sectionsPushIsoType i (structuralMap M)) [e.hom.CommShift ℤ],
    (∀ E : Z.Modules, (B.closedSections E).hom =
      (RGamma M).map (pushedClosedInput B E) ≫
        DerivedCategory.Plus.ι.map (e.hom.app (sheafStalk E))) →
    ∀ (E : Z.Modules) {r b : ℤ} (hb : (d : ℤ) + r = b)
      (β : ShiftedHom ((single Z).obj E) ((single Z).obj (ωZ i (structuralMap M) d)) b),
    let W := ωZ i (structuralMap M) d
    let p := i ≫ structuralMap M
    mapShifted M r (projectiveAdjoint M B.regular B.augmentationIso E r
        (β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app _)) ≫
        (shiftFunctor _ r).map B.projectiveTrace =
      (B.closedSections E).hom ≫
        (ShiftedHom.map (liftClass β) (sectionsOver p)) ≫
        (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app ((derivedSheafSections p).obj W) ≫
        (shiftFunctor _ r).map (canonicalDerivedTrace B) := by
  letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
  intro e hEShift he E r b hb β
  letI shiftG₀ : (derivedGlobalSections (structuralMap M)).CommShift ℤ := by
    unfold derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
    infer_instance
  letI : (derivedGlobalSections (i ≫ structuralMap M)).CommShift ℤ := by
    unfold derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
    infer_instance
  let W := ωZ i (structuralMap M) d
  let V := sheafStalk W
  let p := i ≫ structuralMap M
  let R := exactPush i
  let G := RGamma M
  let S := sectionsOver p
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let jK := DerivedCategory.Plus.ι (C := ModuleCat.{u} k)
  let G₀ := derivedGlobalSections (structuralMap M)
  letI : G₀.CommShift ℤ := shiftG₀
  let vA := Functor.associator R G₀ jK
  let e' : R ⋙ G ≅ S := vA.symm ≪≫ isoWhiskerRight e jK
  haveI : vA.hom.CommShift ℤ := NatTrans.CommShift.associator (F₁ := R) G₀ jK ℤ
  haveI : vA.inv.CommShift ℤ := NatTrans.CommShift.of_iso_inv vA ℤ
  haveI : (whiskerRight e.hom jK).CommShift ℤ :=
    NatTrans.CommShift.whiskerRight e.hom jK ℤ
  haveI : e'.hom.CommShift ℤ := by
    change (vA.inv ≫ whiskerRight e.hom jK).CommShift ℤ
    exact NatTrans.CommShift.comp vA.inv (whiskerRight e.hom jK) ℤ
  let t := closedTraceMorphism B
  let v := (exactPushStalkValue i).hom.app W
  let a : ShiftedHom (sheafStalk E) (V⟦(d : ℤ)⟧) r :=
    liftClass β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app V
  let f := (R.commShiftIso (d : ℤ)).hom.app V ≫ v⟦(d : ℤ)⟧' ≫ t
  let u := pushedClosedInput B E
  let α : ShiftedHom ((boundedToPlus _).obj (pushedInput M i E)) (shiftedTopForms M) r :=
    u ≫ a.map R ≫ f⟦r⟧'
  have hα : α.map j = projectiveAdjoint M B.regular B.augmentationIso E r
      (β ≫ (shiftFunctorAdd' _ (d : ℤ) r b hb).hom.app _) :=
    closedPush_trace_morphism B E hb β
  have hmap : mapShifted M r (G := pushedInput M i E) (α.map j) = α.map G := by
    dsimp only [j]
    simp only [mapShifted, ShiftedHom.map, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id, Functor.preimage_map]
  dsimp only
  rw [← hα, hmap]
  have hL := transported_trace_map R G S e' hb (liftClass β) u v t
  change α.map G = _ at hL
  rw [hL]
  have he' (F : Z.Modules) :
      (B.closedSections F).hom = G.map (pushedClosedInput B F) ≫ e'.hom.app (sheafStalk F) := by
    rw [he]
    simp only [e', vA, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Functor.associator_inv_app, isoWhiskerRight_hom, Functor.whiskerRight_app]
    erw [Category.id_comp]
  have hsection : (B.closedSections W).inv ≫ G.map (pushedInputIso M i B.closed W).hom =
      e'.inv.app V ≫ G.map v := by
    apply (cancel_epi (B.closedSections W).hom).mp
    rw [Iso.hom_inv_id_assoc, he', Category.assoc, Iso.hom_inv_id_app_assoc]
    change G.map (pushedInputIso M i B.closed W).hom =
      G.map ((pushedInputIso M i B.closed W).hom ≫ (exactPushStalkValue i).inv.app W) ≫ G.map v
    rw [← Functor.map_comp, Category.assoc]
    simp [v]
  have htrace : canonicalDerivedTrace B =
      (e'.inv.app V ≫ G.map v)⟦(d : ℤ)⟧' ≫
        (G.commShiftIso (d : ℤ)).inv.app _ ≫ G.map t ≫ B.projectiveTrace := by
    change (shiftFunctor (Dk k) (d : ℤ)).map
      ((B.closedSections W).inv ≫ G.map (pushedInputIso M i B.closed W).hom) ≫
        pushedCanonicalTrace B = _
    rw [hsection]
    simp only [pushedCanonicalTrace, closedTraceMorphism, Iso.trans_hom, Iso.app_hom,
      Iso.symm_hom, Functor.mapIso_hom, Category.assoc, t] <;> rfl
  rw [he', htrace]
  simp only [Functor.map_comp, Category.assoc]
  rfl


section PushedUnitNormalization

open AdvancedHomologicalAlgebra.CechToCohomology
  (natComputationIso intComputationIso intComputationDerivedIso mapExtendIso mapExtendXIso)
open private mapExtend mapExtendComponent from MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveTraceDuality
private lemma mapExtend_eq {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : CochainComplex C ℕ)
    (b : (ComplexShape.up ℕ).Embedding (.up ℤ)) : mapExtend F K b = mapExtendIso F K b := by
  ext i
  change (mapExtendComponent F K (b.r i)).hom = (mapExtendXIso F K (b.r i)).hom
  cases b.r i <;> rfl

private theorem ambientCohomology_eq {M : ProjectiveComparison (CommRingCat.of k) n}
    (q : ℕ) (F : (P M.p).Modules) :
    letI : (baseScalars (structuralMap M) ⊤).Additive := by unfold baseScalars; infer_instance
    letI : PreservesFiniteLimits (baseScalars (structuralMap M) ⊤) := by unfold baseScalars; infer_instance
    letI : PreservesFiniteColimits (baseScalars (structuralMap M) ⊤) := by unfold baseScalars; infer_instance
    sectionCohomology M q F = (natRightDerivedIso (globalSections (structuralMap M)) q).app F ≪≫
      (rightDerivedPostcompose (sections (⊤ : (P M.p).Opens)) (baseScalars (structuralMap M) ⊤) q).app F := by
  simp only [sectionCohomology, natRightDerivedIso, natComputationIso,
    intComputationIso, intComputationDerivedIso, mapExtend_eq, Iso.trans_assoc]
  rfl


open HomologicalComplex
open AdvancedHomologicalAlgebra.GrothendieckEdges (mappedStalkIso stalkComplex)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso_computation natResolutionPlus natResolutionPlusι)
open Specs.SchemeFoundations.DerivedSchemeSections (homotopyHomologyComparison)
open private mappedStalkIso_hom_app from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre
private lemma natRightDerivedIso_degreeZeroUnit {A B : Type u} [Category A] [Category B]
    [Abelian A] [Abelian B] [EnoughInjectives A]
    (F : A ⥤ B) [F.Additive] (X : A) :
    (degreeZeroUnit F).app X ≫ (natRightDerivedIso F 0).hom.app X =
      F.toRightDerivedZero.app X := by
  let I := injectiveResolution X
  let M := (stalkComplex B).obj (F.obj X)
  let L := (stalkComplex A).obj X
  let K := natResolutionPlus I
  let a := natResolutionPlusι I
  let R := F.rightDerivedFunctorPlus
  let U := F.rightDerivedFunctorPlusUnit
  let H := DerivedCategory.Plus.homologyFunctor B 0
  let J := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let e := mapExtendIso F I.cocomplex ComplexShape.embeddingUpNat
  let α : M ⟶ F.mapCochainComplexPlus.obj L :=
    (CochainComplex.plus B).homMk
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app X)
  let b := F.mapCochainComplexPlus.map a
  let hI : ∀ n : ℤ, Injective (K.obj.X n) := fun n => inferInstanceAs (Injective (I.cochainComplex.X n))
  letI := AdvancedHomologicalAlgebra.CechToCohomology.intUnit_isIso F K hI
  apply (cancel_mono (I.isoRightDerivedObj F 0).hom).mp
  rw [Category.assoc, natRightDerivedIso_computation F X I 0, I.toRightDerivedZero_eq F]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let ε := (DerivedCategory.singleFunctorCompHomologyFunctorIso B 0).inv.app (F.obj X)
  have ha : U.app L ≫ R.map (DerivedCategory.Plus.Q.map a) ≫ inv (U.app K) =
      DerivedCategory.Plus.Q.map b := by
    have h := U.naturality a
    change DerivedCategory.Plus.Q.map b ≫ U.app K =
      U.app L ≫ R.map (DerivedCategory.Plus.Q.map a) at h
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have hε : ε = (singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).inv ≫
      ((DerivedCategory.homologyFunctorFactors B 0).inv.app M.obj) := by
    simp [ε, DerivedCategory.singleFunctorCompHomologyFunctorIso]
    rfl
  change (ε ≫ H.map ((stalkToDerived F).app X)) ≫ (natComputationIso F X I 0).hom =
    I.toRightDerivedZero' F ≫ (CochainComplex.isoHomologyπ₀ J).hom
  have hs : (stalkToDerived F).app X = DerivedCategory.Plus.Q.map α ≫ U.app L := by
    simp only [stalkToDerived, NatTrans.comp_app, whiskerLeft_app,
      mappedStalkIso_hom_app]
    rfl
  rw [hs]
  change (ε ≫ H.map (DerivedCategory.Plus.Q.map α ≫ U.app L)) ≫
    ((H.map (R.map (DerivedCategory.Plus.Q.map a) ≫ inv (U.app K)) ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app _) ≫
      HomologicalComplex.homologyMap e.hom 0 ≫ (J.extendHomologyIso ComplexShape.embeddingUpNat rfl).hom) = _
  simp only [H.map_comp, Category.assoc]
  rw [← H.map_comp_assoc (U.app L) (R.map (DerivedCategory.Plus.Q.map a))]
  rw [← H.map_comp_assoc (U.app L ≫ R.map (DerivedCategory.Plus.Q.map a))]
  rw [Category.assoc (U.app L), ha]
  erw [← H.map_comp_assoc (DerivedCategory.Plus.Q.map α) (DerivedCategory.Plus.Q.map b),
    ← DerivedCategory.Plus.Q.map_comp]
  let m : M.obj ⟶ (F.mapCochainComplexPlus.obj K).obj := (α ≫ b).hom
  have hm := (DerivedCategory.homologyFunctorFactors B 0).hom.naturality m
  change H.map (DerivedCategory.Plus.Q.map (α ≫ b)) ≫
      (DerivedCategory.homologyFunctorFactors B 0).hom.app _ =
    (DerivedCategory.homologyFunctorFactors B 0).hom.app M.obj ≫
      HomologicalComplex.homologyMap m 0 at hm
  rw [reassoc_of% hm, hε]
  simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp_assoc]
  erw [Iso.inv_hom_id_app_assoc (DerivedCategory.homologyFunctorFactors B 0) M.obj]
  let c := ComplexShape.embeddingUpNat
  let C := (singleObjCyclesSelfIso (.up ℤ) 0 (F.obj X)).hom
  apply (cancel_epi C).mp
  have hC : C ≫ (singleObjHomologySelfIso (.up ℤ) 0 (F.obj X)).inv = M.obj.homologyπ 0 :=
    singleObjHomologySelfIso_hom_singleObjHomologySelfIso_inv (.up ℤ) 0 (F.obj X)
  rw [← Category.assoc C, hC, homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom]
  have hπ : (CochainComplex.isoHomologyπ₀ J).hom = J.homologyπ 0 := rfl
  rw [hπ, ← Category.assoc C, ← Category.assoc]
  congr 1
  apply (cancel_epi (singleObjCyclesSelfIso (.up ℤ) 0 (F.obj X)).inv).mp
  rw [← Category.assoc, ← Category.assoc, show
    (singleObjCyclesSelfIso (.up ℤ) 0 (F.obj X)).inv ≫ C = 𝟙 _ from Iso.inv_hom_id _, Category.id_comp]
  apply (cancel_mono (J.iCycles 0)).mp
  erw [Category.assoc, extendCyclesIso_hom_iCycles, Category.assoc, cyclesMap_i_assoc,
    Category.assoc, I.toRightDerivedZero'_comp_iCycles]
  dsimp only [M, stalkComplex, ObjectProperty.FullSubcategory.obj]
  erw [iCyclesIso_inv_hom_id_assoc, Category.id_comp]
  change
      ((((singleMapHomologicalComplex F (.up ℤ) 0).inv.app X) ≫
        (F.mapHomologicalComplex (.up ℤ)).map I.ι') ≫ e.hom).f 0 ≫
      (J.extendXIso c rfl).hom = F.map (I.ι.f 0)
  simp only [HomologicalComplex.comp_f, singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, I.ι'_f_zero, F.map_comp, Category.assoc]
  have he := AdvancedHomologicalAlgebra.CechToCohomology.mapExtendIso_hom_f F I.cocomplex c
    (i := 0) (i' := (0 : ℤ)) rfl
  change e.hom.f 0 ≫ (J.extendXIso c rfl).hom =
    F.map (I.cochainComplexXIso 0 0 rfl).hom at he
  erw [he, ← F.map_comp_assoc (singleObjXSelf (.up ℤ) 0 X).inv
    (singleObjXSelf (.up ℤ) 0 X).hom, Iso.inv_hom_id, F.map_id, Category.id_comp,
    ← F.map_comp (I.cochainComplexXIso 0 0 rfl).inv (I.cochainComplexXIso 0 0 rfl).hom,
    Iso.inv_hom_id, F.map_id, Category.comp_id]
  exact Category.id_comp _

private lemma rightDerivedPostcompose_degreeZero {A B C : Type u} [Category A] [Category B] [Category C]
    [Abelian A] [Abelian B] [Abelian C] [HasInjectiveResolutions A]
    (F : A ⥤ B) [F.Additive] (T : B ⥤ C) [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T] (X : A) :
    (F ⋙ T).toRightDerivedZero.app X ≫ (rightDerivedPostcompose F T 0).hom.app X =
      T.map (F.toRightDerivedZero.app X) := by
  let I := injectiveResolution X
  let J := (F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let L := (T.mapHomologicalComplex (.up ℕ)).obj J
  let c := ComplexShape.up ℕ
  let EF := (HomotopyCategory.homologyFunctorFactors B c 0).app J
  let EG := (HomotopyCategory.homologyFunctorFactors C c 0).app L
  have h : (rightDerivedPostcompose F T 0).hom.app X =
      EG.hom ≫ ((J.sc 0).mapHomologyIso T).hom ≫ T.map EF.inv := by
    unfold rightDerivedPostcompose homotopyHomologyComparison
    simp only [NatTrans.comp_app, Iso.trans_hom, associator_hom_app, associator_inv_app,
      isoWhiskerLeft_hom, isoWhiskerRight_hom, whiskerLeft_app, whiskerRight_app,
      Iso.symm_hom, Category.id_comp, Category.comp_id]
    erw [Category.id_comp]
    change (HomotopyCategory.homologyFunctor C c 0).map
        ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ T)) c).inv.app
          ((HomotopyCategory.quotient _ c).obj I.cocomplex)) ≫ _ = _
    have hid : (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ T)) c).inv.app
          ((HomotopyCategory.quotient _ c).obj I.cocomplex) = 𝟙 _ := by
      unfold mapHomotopyCategoryCompIso
      rfl
    rw [hid]
    erw [(HomotopyCategory.homologyFunctor C c 0).map_id, Category.id_comp]
    change (homotopyHomologyComparison T 0).hom.app
        ((HomotopyCategory.quotient B c).obj J) = _
    dsimp [homotopyHomologyComparison, Quotient.natIsoLift, Quotient.natTransLift,
      HomotopyCategory.quotient, Quotient.functor]
    have ht : (T.mapHomotopyCategoryFactors c).inv.app J =
        𝟙 ((T.mapHomotopyCategory c).obj ((HomotopyCategory.quotient B c).obj J)) := rfl
    erw [ht, (HomotopyCategory.homologyFunctor C c 0).map_id]
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
    exact Category.id_comp _
  rw [h]
  change (I.toRightDerivedZero' (F ⋙ T) ≫ L.homologyπ 0 ≫ EG.inv) ≫
      EG.hom ≫ ((J.sc 0).mapHomologyIso T).hom ≫ T.map EF.inv =
    T.map (I.toRightDerivedZero' F ≫ J.homologyπ 0 ≫ EF.inv)
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [T.map_comp, T.map_comp]
  erw [← Category.assoc (L.homologyπ 0) ((J.sc 0).mapHomologyIso T).hom,
    ← Category.assoc (I.toRightDerivedZero' (F ⋙ T)), ← Category.assoc (T.map (I.toRightDerivedZero' F))]
  apply congrArg (fun f : T.obj (F.obj X) ⟶ T.obj (J.homology 0) => f ≫ T.map EF.inv)
  let hcyc := (J.sc 0).mapCyclesIso T
  have hπ : L.homologyπ 0 ≫ ((J.sc 0).mapHomologyIso T).hom =
      hcyc.hom ≫ T.map (J.homologyπ 0) := by
    let S := J.sc 0
    let Ld := S.homologyData.left
    change (S.map T).homologyπ ≫ (S.mapHomologyIso T).hom =
      (S.mapCyclesIso T).hom ≫ T.map S.homologyπ
    rw [Ld.mapHomologyIso_eq T, Ld.mapCyclesIso_eq T]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
      ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
    change (Ld.map T).cyclesIso.hom ≫ T.map Ld.π ≫ T.map Ld.homologyIso.inv = _
    rw [← T.map_comp Ld.π Ld.homologyIso.inv, Ld.π_comp_homologyIso_inv, T.map_comp]
  erw [hπ, ← Category.assoc]
  apply congrArg (fun f : T.obj (F.obj X) ⟶ T.obj (J.cycles 0) => f ≫ T.map (J.homologyπ 0))
  apply (cancel_mono (T.map (J.iCycles 0))).mp
  have hi := (J.sc 0).mapCyclesIso_hom_iCycles T
  change hcyc.hom ≫ T.map (J.iCycles 0) = L.iCycles 0 at hi
  erw [Category.assoc, hi, I.toRightDerivedZero'_comp_iCycles,
    ← T.map_comp, I.toRightDerivedZero'_comp_iCycles]
  rfl


/-- The ambient section comparison sends the derived unit to the ordinary
unit section of the pushed-forward structure sheaf. -/
theorem pushedUnit_eq_globalSectionClass {M : ProjectiveComparison (CommRingCat.of k) n}
    (i : Z ⟶ P M.p) :
    pushedUnit M i =
      globalSectionClass (structuralMap M) _
        (Specs.SchemeFoundations.ClosedPushforwardTraceSections.pushedUnitSection i (structuralMap M)) := by
  let p := structuralMap M
  let F := sections (⊤ : (P M.p).Opens)
  let T := baseScalars p (⊤ : (P M.p).Opens)
  let E := (push i).obj (unit Z)
  let x := Specs.SchemeFoundations.ClosedPushforwardTraceSections.pushedUnitSection i p
  letI : T.Additive := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
  letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
  let a := sectionCohomology M 0 E
  have ha : (degreeZeroUnit (F ⋙ T)).app E ≫ a.hom =
      T.map (F.toRightDerivedZero.app E) := by
    change _ ≫ (sectionCohomology M 0 E).hom = _
    rw [ambientCohomology_eq]
    simp only [Iso.trans_hom]
    change _ ≫
      (natRightDerivedIso (F ⋙ T) 0).hom.app E ≫ (rightDerivedPostcompose F T 0).hom.app E = _
    rw [← Category.assoc, natRightDerivedIso_degreeZeroUnit, rightDerivedPostcompose_degreeZero]
  apply a.toLinearEquiv.injective
  change a.hom (a.inv ((T.mapIso (F.rightDerivedZeroIsoSelf.app E)).inv x)) =
    a.hom ((degreeZeroUnit (F ⋙ T)).app E x)
  have h₁ (y : (baseCohomologyValue p ⊤ 0).obj E) : a.hom (a.inv y) = y :=
    congrArg (fun f => f y) a.inv_hom_id
  rw [h₁]
  exact (congrArg (fun f => f x) ha).symm


end PushedUnitNormalization

private theorem scalarValue_trace_zero {X U Y : Dk k} (c : X ⟶ U) (r : ℤ)
    (β : ShiftedHom U Y r) (t : Y⟦r⟧ ⟶ scalarStalk (CommRingCat.of k)) (x : (Hk k 0).obj X) :
    scalarValue (a := 0)
        (c ≫ β ≫ (shiftFunctorAdd' _ r 0 r (add_zero r)).hom.app Y ≫ t⟦(0 : ℤ)⟧') x =
      (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).hom.app
        (ModuleCat.of k k)
        ((Hk k 0).map t
          (((Hk k 0).shiftIso r 0 r (add_zero r)).inv.app Y
            (((Hk k 0).shiftMap β 0 r (add_zero r)) ((Hk k 0).map c x)))) := by
  let H := Hk k 0
  let zz := shiftFunctorZero (Dk k) ℤ
  have ht : t⟦(0 : ℤ)⟧' ≫ zz.hom.app _ = zz.hom.app _ ≫ t :=
    zz.hom.naturality t
  have hc :
      c ≫ β ≫ (shiftFunctorAdd' _ r 0 r (add_zero r)).hom.app Y ≫ t⟦(0 : ℤ)⟧' ≫
          zz.hom.app _ = c ≫ β ≫ t := by
    rw [ht, shiftFunctorAdd'_add_zero_hom_app, Iso.inv_hom_id_app_assoc]
  change _ = _
  unfold scalarValue
  have hz :
      ((H.shiftIso (-(0 : ℤ)) 0 0 (neg_add_cancel (0 : ℤ))).hom.app
        (scalarStalk (CommRingCat.of k))) = H.map (zz.hom.app _) :=
    H.shiftIso_zero_hom_app 0 _
  rw [hz]
  let e := (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).hom.app
    (ModuleCat.of k k)
  let h := (H.shiftIso r 0 r (add_zero r)).app Y
  let b := c ≫ β ≫ (shiftFunctorAdd' _ r 0 r (add_zero r)).hom.app Y ≫ t⟦(0 : ℤ)⟧'
  change e (H.map (zz.hom.app _) (H.map b x)) =
    e (H.map t (h.inv (h.hom (H.map β (H.map c x)))))
  change (H.map b ≫ H.map (zz.hom.app _) ≫ e) x =
    (H.map c ≫ H.map β ≫ h.hom ≫ h.inv ≫ H.map t ≫ e) x
  apply congrArg (fun f : _ ⟶ ModuleCat.of k k => f x)
  rw [← H.map_comp_assoc, show b ≫ zz.hom.app _ = c ≫ β ≫ t by simpa only [b, Category.assoc] using hc]
  simp only [Category.assoc, Functor.map_comp, Iso.hom_inv_id_assoc]

/-- The top-degree trace evaluates the projective trace of the annihilator
adjoint of the top class on the pushed-forward unit. -/
theorem canonicalTraceValue_isSchemeTrace {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d)
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d)) :
    letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
    letI : (derivedGlobalSections (structuralMap M)).CommShift ℤ := by
      unfold derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
      infer_instance
    letI : (derivedGlobalSections (i ≫ structuralMap M)).CommShift ℤ := by
      unfold derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
      infer_instance
    ∀ (e : sectionsPushIsoType i (structuralMap M)) [e.hom.CommShift ℤ],
    (∀ E : Z.Modules, (B.closedSections E).hom =
      (RGamma M).map (pushedClosedInput B E) ≫
        DerivedCategory.Plus.ι.map (e.hom.app (sheafStalk E))) →
    ((Hk k 0).map (B.closedSections (unit Z)).hom
        ((Hk k 0).map ((RGamma M).map (pushedInputIso M i B.closed (unit Z)).inv) (pushedUnit M i)) =
      sourceSectionUnit (i ≫ structuralMap M)) →
    IsSchemeTrace B Q (canonicalTraceValue B) := by
  letI : PreservesFiniteColimits (Scheme.Modules.pushforward i) := B.closed.exactPush
  intro e _ he hU
  letI := Q.order
  intro z
  let p := i ≫ structuralMap M
  let W := ωZ i (structuralMap M) d
  let β := Q.unitEvaluation.gamma d ((Q.descent W Q.quasicoherent d).hom z)
  let U := (Hk k 0).map ((RGamma M).map (pushedInputIso M i B.closed (unit Z)).inv)
    (pushedUnit M i)
  let g := sectionClassOver p β
  have hh := adjointTrace_eq_sectionClass B e he (unit Z) (add_zero (d : ℤ)) β
  dsimp only at hh
  conv at hh =>
    lhs
    simp only [shiftFunctorAdd'_add_zero_hom_app]
  change canonicalTraceValue B z = scalarValue (a := 0)
    (mapShifted M 0 (projectiveAdjoint M B.regular B.augmentationIso (unit Z) 0
      (β ≫ (shiftFunctorZero (DC Z) ℤ).inv.app _)) ≫
      (shiftFunctor _ (0 : ℤ)).map B.projectiveTrace) U
  refine Eq.trans ?_ (congrArg (fun f => scalarValue (a := 0) f U) hh).symm
  change _ = scalarValue (a := 0)
    ((B.closedSections (unit Z)).hom ≫ g ≫
      (shiftFunctorAdd' _ (d : ℤ) 0 (d : ℤ) (add_zero _)).hom.app _ ≫
        (canonicalDerivedTrace B)⟦(0 : ℤ)⟧') U
  rw [scalarValue_trace_zero]
  have hU' : (Hk k 0).map (B.closedSections (unit Z)).hom U = sourceSectionUnit p := hU
  rw [hU']
  have hzA := (SchemeFoundations.CechDerivedUnitEvaluation.evaluatePairing Q.unitEvaluation d).2 z
  have hz := (evaluation_cohomology_eq p d β).trans hzA
  have hc : (((Hk k 0).shiftMap g 0 (d : ℤ) (add_zero _)) (sourceSectionUnit p)) =
      (sheafCohomologyComparison p d).inv.app W z := by
    apply ((sheafCohomologyComparison p d).app W).toLinearEquiv.injective
    exact hz.trans (congrArg (fun f => f z) (Iso.inv_hom_id_app (sheafCohomologyComparison p d) W)).symm
  rw [hc]
  rfl

/-- The unit in ambient degree-zero cohomology transports to the unit on the source. -/
theorem pushedSectionsUnit_eq {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} [IsClosedImmersion i] [IsLocallyNoetherian (P M.p)]
    (B : Assembly M i d)
    (hSections :
      letI := B.closed.exactPush
      (B.closedSections (unit Z)).hom =
        (RGamma M).map (pushedInputIso M i B.closed (unit Z)).hom ≫
          DerivedCategory.Plus.ι.map ((sectionsStalkIso i (structuralMap M)
            (SchemeFoundations.ClosedPushforwardTraceSections.sectionsPushIso i (structuralMap M))
            (unit Z)).hom))
    (hAmbient : pushedUnit M i =
      globalSectionClass (structuralMap M) _
        (Specs.SchemeFoundations.ClosedPushforwardTraceSections.pushedUnitSection i (structuralMap M))) :
    (Hk k 0).map (B.closedSections (unit Z)).hom
        ((Hk k 0).map ((RGamma M).map (pushedInputIso M i B.closed (unit Z)).inv) (pushedUnit M i)) =
      sourceSectionUnit (i ≫ structuralMap M) := by
  letI := B.closed.exactPush
  let a := pushedInputIso M i B.closed (unit Z)
  let e := SchemeFoundations.ClosedPushforwardTraceSections.sectionsPushIso i (structuralMap M)
  let s := sectionsStalkIso i (structuralMap M) e (unit Z)
  have hCancel : (RGamma M).map a.inv ≫ (B.closedSections (unit Z)).hom =
      DerivedCategory.Plus.ι.map s.hom := by
    rw [hSections]
    change (RGamma M).map a.inv ≫ (RGamma M).map a.hom ≫ _ = _
    rw [← (RGamma M).map_comp_assoc, Iso.inv_hom_id, (RGamma M).map_id, Category.id_comp]
  change _ = _
  rw [← ModuleCat.comp_apply, ← Functor.map_comp, hCancel, hAmbient, sourceSectionUnit_eq]
  exact SchemeFoundations.ClosedPushforwardTraceSections.sectionsPushIso_unit i (structuralMap M)

/-- Assemble the projective-trace comparison from the frozen regular-embedding
interfaces. -/
theorem smoothProjectiveDuality_conditional
    (hClass : classComparisonType.{u}) (hNaturality : comparisonNaturalityType.{u})
    (hClosed : closedAdjunctionType.{u}) (hRegular : dualizingComparisonType.{u})
    (hHom : homAdjunctionType.{u}) (hInjectives : injectiveAdjunctionType.{u}) :
    SmoothProjectiveDualityStatement.{u} := by
  intro k _ n
  obtain ⟨M⟩ := SchemeFoundations.ProjectiveTwistCohomology.projectiveComparison
    (CommRingCat.of k) n
  refine ⟨M, ?_⟩
  intro d Z i _ _ hZ
  obtain ⟨⟨H, S, D, C⟩⟩ := SchemeFoundations.DerivedSheafHom.construction.{u}
  let C₀ := canonicalSectionsComparison C
  obtain ⟨B, hNormalized, hBase, hP, hSections⟩ := assembleWithDerivedModel
    SchemeFoundations.AmbientProjectiveTraceDuality.canonicalForms
    SchemeFoundations.AmbientProjectiveTraceDuality.coefficientTrace
    SchemeFoundations.AmbientProjectiveTraceDuality.traceDuality
    hClosed hInjectives hHom hRegular D C₀ M i hZ
    (canonicalSectionsComparison_spec C (structuralMap M))
  letI := hP
  letI := B.closed.exactPush
  let p := i ≫ structuralMap M
  let W := ωZ i (structuralMap M) d
  let U := fun j : ULift.{u} (Fin (n + 1)) =>
    i ⁻¹ᵁ Specs.SchemeFoundations.ProjectiveTwistSheaves.chart M.G {j.down}
  obtain ⟨hSep, hCover, hAffine⟩ := embeddingAffineCover M i
  letI := hSep
  obtain ⟨Q, hQ⟩ := cupModelForCover SchemeFoundations.CechEvaluationComposition.evaluationComposition
    p U hCover hAffine W (canonicalCoefficient_isQuasicoherent M i hZ)
  letI := Q.order
  let e := sectionsPushIso i (structuralMap M)
  letI : (derivedGlobalSections (structuralMap M)).CommShift ℤ := by
    unfold derivedGlobalSections derivedBaseSectionsValue
    infer_instance
  letI : (derivedGlobalSections (i ≫ structuralMap M)).CommShift ℤ := by
    unfold derivedGlobalSections derivedBaseSectionsValue
    infer_instance
  letI : e.hom.CommShift ℤ :=
    SchemeFoundations.ClosedPushforwardTraceSections.instCommShiftPlusModulesModuleCatCarrierHomFunctorSectionsPushIsoInt
      i (structuralMap M)
  have hCompare (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
      B.compare E hE = comparisonOnSections B.regular B.augmentationIso E hE e :=
    comparisonOnSections_eq B e hSections E hE
  have hSectionsHom (E : Z.Modules) :
      (B.closedSections E).hom =
        (RGamma M).map (pushedClosedInput B E) ≫
          DerivedCategory.Plus.ι.map (e.hom.app (sheafStalk E)) := by
    rw [hSections E]
    simp only [pushedClosedInput, sectionsStalkIso, Iso.trans_hom, Functor.mapIso_hom,
      Iso.app_hom, Iso.symm_hom, Functor.map_comp, Category.assoc] <;> rfl
  have hTraceMap (E : Z.Modules) (r : ℤ) (b : ℕ) (hb : (d : ℤ) + r = (b : ℤ))
      (β : ShiftedHom ((single Z).obj E) ((single Z).obj W) (b : ℤ)) :
      mapShifted M r (projectiveAdjoint M B.regular B.augmentationIso E r
        (β ≫ (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _)) ≫
          (shiftFunctor _ r).map B.projectiveTrace =
      (B.closedSections E).hom ≫ sectionClassOver p β ≫
        (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _ ≫
          (shiftFunctor _ r).map (canonicalDerivedTrace B) :=
    adjointTrace_eq_sectionClass B e hSectionsHom E hb β
  have hCup : CupCompatibility B Q (canonicalTraceValue B) :=
    cupCompatibility_of_shiftedComparison B Q hClass hBase hQ e
      (sectionsPushIso_onComplex i (structuralMap M)) hCompare (sourceSectionUnit p)
      (fun E hE b => by
        simp only [hQ, evaluateOver]
        exact evaluatePairingOver (Q.evaluation E hE) b)
      hTraceMap
  refine ⟨B, Q, canonicalTraceValue B, hNormalized, ?_, hCup,
    perfectCupPairings_of_compatibility B Q _ hCup (finiteCohomologyOnModel M i),
    ?_, outsideRange B, emptyDuality B⟩
  · apply canonicalTraceValue_isSchemeTrace B Q e hSectionsHom
    apply pushedSectionsUnit_eq B
    · rw [hSections (unit Z)]
      rfl
    · exact pushedUnit_eq_globalSectionClass i
  · intro E E' hE hE' f
    apply inverseDuality_natural_of_compare B hE hE' f
    rw [hCompare E hE, hCompare E' hE']
    exact comparisonOnSections_natural hNaturality B.regular B.augmentationIso e hE hE' f

end SchemeFoundations.SmoothProjectiveDuality

universe v8_closure_12e40a2e3633debb_u0
theorem _root_.«SchemeFoundations».«SmoothProjectiveDuality».«smoothProjectiveDuality» : _root_.«Specs».«SchemeFoundations».«SmoothProjectiveDuality».«SmoothProjectiveDualityStatement».{v8_closure_12e40a2e3633debb_u0} :=
  @_root_.«SchemeFoundations».«SmoothProjectiveDuality».«smoothProjectiveDuality_conditional».{v8_closure_12e40a2e3633debb_u0} (@_root_.«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«classComparison».{v8_closure_12e40a2e3633debb_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingDerivedClassComparison».«comparisonNaturality».{v8_closure_12e40a2e3633debb_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingDualizingSheaf».«closedAdjunction».{v8_closure_12e40a2e3633debb_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingDualizingSheaf».«dualizingComparison».{v8_closure_12e40a2e3633debb_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingDualizingSheaf».«homAdjunction».{v8_closure_12e40a2e3633debb_u0}) (@_root_.«SchemeFoundations».«RegularEmbeddingDualizingSheaf».«injectiveAdjunction».{v8_closure_12e40a2e3633debb_u0})
