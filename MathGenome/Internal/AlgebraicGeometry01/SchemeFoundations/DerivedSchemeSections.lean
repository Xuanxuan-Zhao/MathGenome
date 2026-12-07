import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedSectionsComposition
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomology
import Batteries.Tactic.OpenPrivate

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
  Opposite TopologicalSpace
open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors
open Specs.SchemeFoundations.DerivedSchemeSections

universe u

namespace SchemeFoundations.DerivedSchemeSections

attribute [local instance] HasDerivedCategory.standard

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

def cohomology : cohomologyType.{u} := cohomologyValue
def baseCohomology : baseCohomologyType.{u} := baseCohomologyValue
def higherDirectImage : higherDirectImageType.{u} := higherDirectImageValue
def derivedSections : derivedSectionsType.{u} := derivedSectionsValue
def derivedPushforward : derivedPushforwardType.{u} := derivedPushforwardValue
def derivedBaseSections : derivedBaseSectionsType.{u} := derivedBaseSectionsValue
def restriction : restrictionType.{u} := restrictionValue
def baseRestriction : baseRestrictionType.{u} := baseRestrictionValue
def pullbackComparison : pullbackComparisonType.{u} := pullbackComparisonValue

open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)

/-- Canonical comparisons with homology of the bounded-below derived functors. -/
def cohomologyModelIso {X : Scheme.{u}} (U : X.Opens) (q : ℕ) :
    rightValue (sections U) q ≅ cohomology U q :=
  natRightDerivedIso (sections U) q

def higherDirectImageModelIso {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) :
    rightValue (Scheme.Modules.pushforward f) q ≅ higherDirectImage f q :=
  natRightDerivedIso (Scheme.Modules.pushforward f) q

def baseCohomologyModelIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (U : X.Opens) (q : ℕ) :
    rightValue (sections U ⋙ baseScalars p U) q ≅ baseCohomology p U q :=
  natRightDerivedIso _ q ≪≫ rightDerivedPostcompose (sections U) (baseScalars p U) q

theorem comparison : comparisonType.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro X U q
    exact ⟨natRightDerivedIso (sections U) q⟩
  · intro X Y f q
    exact ⟨natRightDerivedIso (Scheme.Modules.pushforward f) q⟩
  · intro A X p U q
    exact ⟨natRightDerivedIso _ q ≪≫ rightDerivedPostcompose (sections U) (baseScalars p U) q⟩

open AdvancedHomologicalAlgebra.CechToCohomology (intComputationIso intComputationIso_naturality)

section Resolution

variable {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]

/-- The canonical comparison with any injective cochain resolution. -/
def resolutionCohomologyIso (M : C) (I : CochainComplex C ℤ) [I.IsStrictlyGE 0]
    (ι : (CochainComplex.singleFunctor C 0).obj M ⟶ I)
    (hι : QuasiIso ι) (hI : ∀ k, Injective (I.X k)) (q : ℕ) :
    (F.rightDerived q).obj M ≅ ((F.mapHomologicalComplex (.up ℤ)).obj I).homology (q : ℤ) :=
  ((natRightDerivedIso F q).app M).symm ≪≫
    intComputationIso F M ⟨I, 0, inferInstance⟩ (ObjectProperty.homMk ι) hι hI q

theorem resolutionComputation : resolutionComputationType := by
  intro C D _ _ _ _ _ F _ M I _ ι hι hI q
  exact ⟨resolutionCohomologyIso F M I ι hι hI q⟩

end Resolution

theorem degreeZero : degreeZeroType.{u} := by
  constructor
  · intro X U
    exact ⟨(sections U).rightDerivedZeroIsoSelf, rfl⟩
  · intro X Y f
    exact ⟨(Scheme.Modules.pushforward f).rightDerivedZeroIsoSelf, rfl⟩

theorem longExact : longExactType.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro X U
    exact AdvancedHomologicalAlgebra.UniversalDeltaFunctors.rightDelta _ _ (sections U)
  · intro X Y f
    exact AdvancedHomologicalAlgebra.UniversalDeltaFunctors.rightDelta _ _
      (Scheme.Modules.pushforward f)
  · intro A X p U
    exact AdvancedHomologicalAlgebra.UniversalDeltaFunctors.rightDelta _ _
      (sections U ⋙ baseScalars p U)

section Boundaries

private theorem exactPairOfIso {D : Type*} [Category* D] [Abelian D]
    {A B C A' B' C' : D} {f : A ⟶ B} {g : B ⟶ C} {f' : A' ⟶ B'} {g' : B' ⟶ C'}
    (h : ExactPair f g) (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = b.hom ≫ g') : ExactPair f' g' := by
  have hz : f' ≫ g' = 0 := by
    apply (cancel_epi a.hom).1
    rw [← Category.assoc, ← hf, Category.assoc, ← hg, ← Category.assoc, h.zero]
    simp
  exact ⟨hz, ShortComplex.exact_of_iso (ShortComplex.isoMk a b c hf.symm hg.symm) h.exact⟩

private theorem transportIsCohomological {C D : Type*} [Category* C] [Abelian C]
    [Category* D] [Abelian D] (S : CohomologicalSystem C D) (hS : IsCohomological S)
    (V : ℕ → C ⥤ D) (e : ∀ q, S.value q ≅ V q) :
    IsCohomological (transportSystem S V e) := by
  have hδ {K : ShortComplex C} (hK : K.ShortExact) (q : ℕ) :
      S.δ hK q ≫ (e (q + 1)).hom.app K.X₁ =
        (e q).hom.app K.X₃ ≫ (transportSystem S V e).δ hK q := by
    simp [transportSystem]
  constructor
  · intro q
    letI := hS.additive q
    exact Functor.additive_of_iso (e q)
  · intro K L hK hL f q
    change (V q).map f.τ₃ ≫ ((e q).inv.app L.X₃ ≫ S.δ hL q ≫ (e (q + 1)).hom.app L.X₁) =
      ((e q).inv.app K.X₃ ≫ S.δ hK q ≫ (e (q + 1)).hom.app K.X₁) ≫
        (V (q + 1)).map f.τ₁
    rw [← Category.assoc, (e q).inv.naturality, Category.assoc,
      ← Category.assoc ((S.value q).map f.τ₃), hS.naturality hK hL f q]
    simp only [Category.assoc]
    rw [(e (q + 1)).hom.naturality]
  · intro K hK q
    exact exactPairOfIso (hS.exact₁ hK q) ((e q).app _) ((e (q + 1)).app _)
      ((e (q + 1)).app _) (hδ hK q) ((e (q + 1)).hom.naturality _)
  · intro K hK q
    exact exactPairOfIso (hS.exact₂ hK q) ((e q).app _) ((e q).app _) ((e q).app _)
      ((e q).hom.naturality _) ((e q).hom.naturality _)
  · intro K hK q
    exact exactPairOfIso (hS.exact₃ hK q) ((e q).app _) ((e q).app _) ((e (q + 1)).app _)
      ((e q).hom.naturality _) (hδ hK q)
  · intro K hK
    haveI := hS.mono_zero hK
    change Mono ((V 0).map K.f)
    exact mono_of_mono_fac ((e 0).inv.naturality K.f)

/-- The long exact sequence of sections with its connecting morphisms. -/
def cohomologySystem {X : Scheme.{u}} (U : X.Opens) :
    CohomologicalSystem X.Modules (ModuleCat.{u} Γ(X, U)) :=
  transportSystem (rightSystem (sections U)) (cohomology U) (cohomologyModelIso U)

/-- The long exact sequence of higher direct images. -/
def higherDirectImageSystem {X Y : Scheme.{u}} (f : X ⟶ Y) :
    CohomologicalSystem X.Modules Y.Modules :=
  transportSystem (rightSystem (Scheme.Modules.pushforward f))
    (higherDirectImage f) (higherDirectImageModelIso f)

/-- The long exact section sequence retaining the affine-base action. -/
def baseCohomologySystem {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U : X.Opens) : CohomologicalSystem X.Modules (ModuleCat.{u} A) :=
  transportSystem (rightSystem (sections U ⋙ baseScalars p U))
    (baseCohomology p U) (baseCohomologyModelIso p U)

theorem cohomologyLongExact : cohomologyLongExactType.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro X U
    exact ⟨cohomologyModelIso U, transportIsCohomological _ (longExact.1 U) _ _⟩
  · intro X Y f
    exact ⟨higherDirectImageModelIso f, transportIsCohomological _ (longExact.2.1 f) _ _⟩
  · intro A X p U
    exact ⟨baseCohomologyModelIso p U, transportIsCohomological _ (longExact.2.2 p U) _ _⟩

end Boundaries

theorem flasqueAcyclic : flasqueAcyclicType.{u} := by
  intro X M hM U n
  have h := AdvancedHomologicalAlgebra.SheafCohomology.flasque
    X.ringCatSheaf U M hM n
  exact h.of_iso ((natRightDerivedIso (sections U) (n + 1)).app M).symm

theorem forgetCoefficients : forgetCoefficientsType.{u} := by
  intro X U q
  let Γab := AdvancedHomologicalAlgebra.SheafTheory.abelianSections X.toTopCat U
  obtain ⟨e, _⟩ := AdvancedHomologicalAlgebra.SheafCohomology.forget X.ringCatSheaf U
  exact ⟨isoWhiskerRight (natRightDerivedIso (sections U) q).symm _ ≪≫ e q ≪≫
    isoWhiskerLeft _ (natRightDerivedIso Γab q)⟩

theorem pushforwardAcyclic : pushforwardAcyclicType.{u} := by
  intro X Y f I hI U n
  have h := AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription.injectivePushforwardAcyclic
    X.ringCatSheaf Y.ringCatSheaf f.base f.toRingCatSheafHom I hI U n
  exact h.of_iso ((natRightDerivedIso (sections U) (n + 1)).app _).symm

theorem localDescription : localDescriptionType.{u} := by
  intro X Y f M I hb ι hι hI q
  obtain ⟨hlocal, hglobal⟩ :=
    AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription.localDescriptionOnResolution
      X.ringCatSheaf Y.ringCatSheaf f.base f.toRingCatSheafHom M I ι hι hI q
  constructor
  · intro U
    obtain ⟨e⟩ := hlocal U
    exact ⟨e ≪≫ (inverseImageScalars f U).mapIso
      ((natRightDerivedIso (sections (f ⁻¹ᵁ U)) q).app M)⟩
  · obtain ⟨e⟩ := hglobal
    exact ⟨((natRightDerivedIso (Scheme.Modules.pushforward f) q).app M).symm ≪≫ e⟩

def localCohomology : localCohomologyType.{u} := localCohomologyValue

/-- Evaluation at an inverse-image open, with its action by the target section ring. -/
def localEvaluationIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) (q : ℕ) :
    localCohomology f q ⋙ PresheafOfModules.evaluation Y.ringCatSheaf.obj (op U) ≅
      cohomology (f ⁻¹ᵁ U) q ⋙ inverseImageScalars f U := by
  let P := Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y
  let E := PresheafOfModules.evaluation.{u} Y.ringCatSheaf.obj (op U)
  let F := sections (f ⁻¹ᵁ U)
  let T := inverseImageScalars f U
  letI : F.Additive := inferInstanceAs ((sections (f ⁻¹ᵁ U)).Additive)
  letI : T.Additive := inferInstanceAs ((inverseImageScalars f U).Additive)
  let e : P ⋙ E ≅ F ⋙ T := Iso.refl _
  exact (rightDerivedPostcompose P E q).symm ≪≫ rightDerivedIso e q ≪≫
    rightDerivedPostcompose F T q

theorem localEvaluation : localEvaluationType.{u} :=
  fun f U q => ⟨localEvaluationIso f U q⟩

/-- The natural sheafification comparison on the coefficient category. -/
def localSheafificationIso {X Y : Scheme.{u}} (f : X ⟶ Y) (q : ℕ) :
    localCohomology f q ⋙ sheafify Y ≅ higherDirectImage f q := by
  let T := sheafify Y
  change localCohomology f q ⋙ T ≅ higherDirectImage f q
  let P := Scheme.Modules.pushforward f ⋙ Scheme.Modules.toPresheafOfModules Y
  letI : PreservesFiniteLimits T := inferInstanceAs (PreservesFiniteLimits
    (PresheafOfModules.sheafification.{u} (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)))
  letI : PreservesFiniteColimits T := inferInstanceAs (PreservesFiniteColimits
    (PresheafOfModules.sheafification.{u} (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)))
  letI : T.Additive := by
    letI := preservesBinaryBiproducts_of_preservesBinaryProducts T
    exact Functor.additive_of_preservesBinaryBiproducts _
  let e : P ⋙ T ≅ Scheme.Modules.pushforward f :=
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _
      (AdvancedHomologicalAlgebra.HigherDirectImageLocalDescription.forgetAssociateIso Y.ringCatSheaf)
      ≪≫ (Scheme.Modules.pushforward f).rightUnitor
  exact (rightDerivedPostcompose P T q).symm ≪≫ rightDerivedIso e q

theorem localSheafification : localSheafificationType.{u} :=
  fun f q => ⟨localSheafificationIso f q⟩

open private sectionsData from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedSectionsComposition

/-- The canonical comparison on bounded-below complexes. -/
def compositionData {X Y : Scheme.{u}} (f : X ⟶ Y) :
    AdvancedHomologicalAlgebra.DerivedSectionsTheory.SectionsDerivedData
      X.ringCatSheaf Y.ringCatSheaf f.base f.toRingCatSheafHom :=
  sectionsData X.ringCatSheaf Y.ringCatSheaf f.base f.toRingCatSheafHom

theorem composition : compositionType.{u} :=
  fun f => ⟨compositionData f⟩

/-- Global derived sections commute with derived pushforward, with restriction
of scalars along the map on global functions. -/
def derivedCompositionIso {X Y : Scheme.{u}} (f : X ⟶ Y) :
    derivedSections (⊤ : X.Opens) ⋙ (inverseImageScalars f (⊤ : Y.Opens)).rightDerivedFunctorPlus ≅
      derivedPushforward f ⋙ derivedSections (⊤ : Y.Opens) :=
  (compositionData f).iteratedIso

/-- The adjunction comparison with target the derived sections of the
ordinary pullback, viewed over the original section ring. -/
def derivedPullbackSections {X Y : Scheme.{u}} (f : X ⟶ Y) :
    DerivedCategory.Plus.singleFunctor Y.Modules 0 ⋙ derivedSections (⊤ : Y.Opens) ⟶
      (Scheme.Modules.pullback f ⋙ DerivedCategory.Plus.singleFunctor X.Modules 0) ⋙
        derivedSections (⊤ : X.Opens) ⋙
          (inverseImageScalars f (⊤ : Y.Opens)).rightDerivedFunctorPlus :=
  pullbackComparison f ≫ (Functor.associator _ _ _).hom ≫
    whiskerLeft _ (derivedCompositionIso f).inv

section DerivedCompositionOnOpens

open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition
open AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonIsoIff)
open AdvancedHomologicalAlgebra.DerivedSectionsComposition (exactUnitIso exactDerivedIdentification)
open AdvancedHomologicalAlgebra.AcyclicTermComparison (rightVanishing)

private def derivedIso {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive]
    (e : F ≅ G) : F.rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus where
  hom := e.hom.rightDerivedFunctorPlus
  inv := e.inv.rightDerivedFunctorPlus
  hom_inv_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, Iso.hom_inv_id, NatTrans.rightDerivedFunctorPlus_id]
  inv_hom_id := by
    rw [← NatTrans.rightDerivedFunctorPlus_comp, Iso.inv_hom_id, NatTrans.rightDerivedFunctorPlus_id]

private def exactPostcomposePlus {C D E : Type*} [Category* C] [Abelian C]
    [EnoughInjectives C] [Category* D] [Abelian D] [EnoughInjectives D]
    [Category* E] [Abelian E] (F : C ⥤ D) (T : D ⥤ E) [F.Additive] [T.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteLimits T] [PreservesFiniteColimits T] :
    (F ⋙ T).rightDerivedFunctorPlus ≅ F.rightDerivedFunctorPlus ⋙ T.rightDerivedFunctorPlus := by
  letI := (comparisonIsoIff C D E F T).mpr fun I _ => exactUnitIso T _
  letI : IsIso (comparisonValue F T) := NatIso.isIso_of_isIso_app _
  exact asIso (comparisonValue F T)

/-- The canonical composition of right derived functors with sections on
an arbitrary target open, using the actual scalar restriction on its preimage. -/
def derivedCompositionOnOpenIso {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    derivedPushforward f ⋙ derivedSections U ≅
      derivedSections (f ⁻¹ᵁ U) ⋙ (inverseImageScalars f U).rightDerivedFunctorPlus := by
  let P := Scheme.Modules.pushforward f
  let G := sections U
  let H := sections (f ⁻¹ᵁ U)
  let T := inverseImageScalars f U
  letI : H.Additive := inferInstanceAs ((sections (f ⁻¹ᵁ U)).Additive)
  letI : T.Additive := inferInstanceAs ((inverseImageScalars f U).Additive)
  letI := (comparisonIsoIff X.Modules Y.Modules (ModuleCat.{u} Γ(Y, U)) P G).mpr fun I hI =>
    (rightVanishing _ _ G _).mpr (fun n =>
      (pushforwardAcyclic f I hI U n).of_iso ((cohomologyModelIso U (n + 1)).app _))
  letI : IsIso (comparisonValue P G) := NatIso.isIso_of_isIso_app _
  let e : P ⋙ G ≅ H ⋙ T := Iso.refl _
  exact (asIso (comparisonValue P G)).symm ≪≫ derivedIso e ≪≫ exactPostcomposePlus H T

theorem compositionOnOpen : compositionOnOpenType.{u} :=
  fun f U => ⟨derivedCompositionOnOpenIso f U⟩

/-- Pullback on derived sections of any open, with the section-ring action
restricted along the map on that open. -/
def derivedPullbackOnOpen {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    DerivedCategory.Plus.singleFunctor Y.Modules 0 ⋙ derivedSections U ⟶
      (Scheme.Modules.pullback f ⋙ DerivedCategory.Plus.singleFunctor X.Modules 0) ⋙
        derivedSections (f ⁻¹ᵁ U) ⋙ (inverseImageScalars f U).rightDerivedFunctorPlus :=
  whiskerRight
      (whiskerRight (Scheme.Modules.pullbackPushforwardAdjunction f).unit _ ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft _ (unitOnStalk (Scheme.Modules.pushforward f)) ≫
        (Functor.associator _ _ _).inv) _ ≫
    (Functor.associator _ _ _).hom ≫ whiskerLeft _ (derivedCompositionOnOpenIso f U).hom

/-- The affine-base action on the bounded-below section complex is the
termwise action induced by the structure map. -/
def derivedBaseSectionsIso {A : CommRingCat.{u}} {X : Scheme.{u}}
    (p : X ⟶ Spec A) (U : X.Opens) :
    derivedBaseSections p U ≅ derivedSections U ⋙
      AdvancedHomologicalAlgebra.ExactFunctorLocalization.plusFunctor (baseScalars p U) :=
  exactPostcomposePlus (sections U) (baseScalars p U) ≪≫
    isoWhiskerLeft _ (exactDerivedIdentification (baseScalars p U))

end DerivedCompositionOnOpens

section Opens

open private restrictionValueIso from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.SheafCohomology

private def transportSections {X : Scheme.{u}} {U V : X.Opens} (h : U = V) :
    sections U ⋙ ModuleCat.restrictScalars (X.presheaf.map (eqToHom h).op).hom ≅
      sections V := by
  subst V
  have he : (X.presheaf.map (eqToHom (rfl : U = U)).op).hom = RingHom.id Γ(X, U) := by
    simp
  exact isoWhiskerLeft (sections U) (ModuleCat.restrictScalarsId' _ he) ≪≫
    (sections U).rightUnitor

/-- Evaluation after restriction to the actual open subscheme. -/
def openSectionsIso {X : Scheme.{u}} (U : X.Opens) :
    Scheme.Modules.restrictFunctor U.ι ⋙ openSections U ≅ sections U :=
  by
    let V : X.Opens := U.ι ''ᵁ (⊤ : U.toScheme.Opens)
    let T := ModuleCat.restrictScalars (U.ι.appIso (⊤ : U.toScheme.Opens)).inv.hom
    let K := ModuleCat.restrictScalars U.topIso.inv.hom
    let e : Scheme.Modules.restrictFunctor U.ι ⋙ sections (⊤ : U.toScheme.Opens) ≅
        sections V ⋙ T := Iso.refl _
    have eT : T ≅ 𝟭 (ModuleCat.{u} Γ(X, V)) :=
      ModuleCat.restrictScalarsId' _ (by rw [Scheme.Opens.ι_appIso]; rfl)
    exact (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e K ≪≫
      isoWhiskerRight (isoWhiskerLeft (sections V) eT ≪≫ (sections V).rightUnitor) K ≪≫
      transportSections U.ι_image_top

private def openRestrictionIso {X : Scheme.{u}} (U : X.Opens) :
    AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U ≅
      Scheme.Modules.restrictFunctor U.ι :=
  Scheme.Modules.overFunctorEquiv U

theorem openRestrictionPreservesFiniteLimits {X : Scheme.{u}} (U : X.Opens) :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor U.ι) := by
  letI := (AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction.Expected.restriction_exact
    X.ringCatSheaf U).1
  exact preservesFiniteLimits_of_natIso (openRestrictionIso U)

/-- Restricting to an open preserves injective structure-sheaf modules. -/
theorem openRestrictionInjective {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
    (hM : Injective M) : Injective ((Scheme.Modules.restrictFunctor U.ι).obj M) :=
  Injective.of_iso ((openRestrictionIso U).app M)
    (AdvancedHomologicalAlgebra.SheafInjectivesAndRestriction.Expected.restriction_preserves_injectives
      X.ringCatSheaf U M hM)

/-- The right derived functor of ambient evaluation agrees naturally with
derived sections of the restricted coefficient on the open subscheme. -/
def openCohomologyIso {X : Scheme.{u}} (U : X.Opens) (q : ℕ) :
    cohomology U q ≅ Scheme.Modules.restrictFunctor U.ι ⋙ (openSections U).rightDerived q := by
  let J := Scheme.Modules.restrictFunctor U.ι
  letI : PreservesFiniteLimits J := openRestrictionPreservesFiniteLimits U
  letI : PreservesFiniteColimits J :=
    inferInstanceAs (PreservesFiniteColimits (Scheme.Modules.restrictFunctor U.ι))
  letI : J.Additive := by
    letI := preservesBinaryBiproducts_of_preservesBinaryProducts J
    exact Functor.additive_of_preservesBinaryBiproducts _
  exact (cohomologyModelIso U q).symm ≪≫
    restrictionValueIso J (openSections U) (sections U) (openSectionsIso U)
      (openRestrictionInjective U) q ≪≫
    isoWhiskerLeft J (natRightDerivedIso (openSections U) q)

theorem openComparison : openComparisonType.{u} := by
  intro X U
  exact ⟨openRestrictionPreservesFiniteLimits U, inferInstance, openRestrictionInjective U,
    ⟨openSectionsIso U⟩, fun q => ⟨openCohomologyIso U q⟩⟩

end Opens

end SchemeFoundations.DerivedSchemeSections
