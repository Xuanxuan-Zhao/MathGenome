import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeFibers
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.HigherDirectImagesIndependentCoefficients
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.RightDerivedComposition
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology

/-! The ordinary cohomology comparison for base change, including nonflat base change. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Category CategoryTheory.Functor CategoryTheory.Limits Opposite
open Specs.AdvancedHomologicalAlgebra.ClassicalDerivedValues
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)

universe u

namespace Specs.SchemeFoundations.HigherImageBaseChangeMap

attribute [local instance] HasDerivedCategory.standard

section HomologyComparison

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
  (P : C ⥤ D) [P.Additive] [PreservesFiniteLimits P]

/-- The cycles map for a left exact functor. No preservation of boundaries as
subobjects is required. -/
def compareCycles (S : ShortComplex C) : (S.map P).cycles ⟶ P.obj S.cycles :=
  (KernelFork.mapIsLimit _ S.cyclesIsKernel P).lift
    (KernelFork.ofι (S.map P).iCycles (S.map P).iCycles_g)

@[reassoc (attr := simp)]
lemma compareCycles_i (S : ShortComplex C) :
    compareCycles P S ≫ P.map S.iCycles = (S.map P).iCycles :=
  (KernelFork.mapIsLimit _ S.cyclesIsKernel P).fac _ WalkingParallelPair.zero

/-- The canonical map on homology for a left exact functor. -/
def compareHomology (S : ShortComplex C) : (S.map P).homology ⟶ P.obj S.homology :=
  (S.map P).descHomology (compareCycles P S ≫ P.map S.homologyπ) (by
    have h : (S.map P).toCycles ≫ compareCycles P S = P.map S.toCycles := by
      rw [← cancel_mono (P.map S.iCycles), assoc, compareCycles_i, ← P.map_comp]
      simp
    rw [← assoc, h, ← P.map_comp, S.toCycles_comp_homologyπ, P.map_zero])

@[reassoc (attr := simp)]
lemma compareHomology_π (S : ShortComplex C) :
    (S.map P).homologyπ ≫ compareHomology P S = compareCycles P S ≫ P.map S.homologyπ :=
  (S.map P).π_descHomology _ _

@[reassoc]
lemma compareCycles_naturality {S T : ShortComplex C} (v : S ⟶ T) :
    ShortComplex.cyclesMap (P.mapShortComplex.map v) ≫ compareCycles P T =
      compareCycles P S ≫ P.map (ShortComplex.cyclesMap v) := by
  rw [← cancel_mono (P.map T.iCycles), assoc, compareCycles_i, assoc, ← P.map_comp,
    ShortComplex.cyclesMap_i, P.map_comp, compareCycles_i_assoc]
  exact ShortComplex.cyclesMap_i (P.mapShortComplex.map v)

@[reassoc]
lemma compareHomology_naturality {S T : ShortComplex C} (v : S ⟶ T) :
    ShortComplex.homologyMap (P.mapShortComplex.map v) ≫ compareHomology P T =
      compareHomology P S ≫ P.map (ShortComplex.homologyMap v) := by
  rw [← cancel_epi (S.map P).homologyπ, ShortComplex.homologyπ_naturality_assoc]
  change _ ≫ (T.map P).homologyπ ≫ _ = _
  rw [compareHomology_π, compareHomology_π_assoc, compareCycles_naturality_assoc,
    ← P.map_comp, ← P.map_comp, ShortComplex.homologyπ_naturality]

/-- Homology of termwise direct image maps to direct image of homology. -/
def termwiseHomology (n : ℤ) :
    P.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ⟶
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ P :=
  { app K := compareHomology P (K.sc n)
    naturality _ _ v :=
      (compareHomology_naturality P ((HomologicalComplex.shortComplexFunctor C (.up ℤ) n).map v)) }

variable [EnoughInjectives C]

/-- Identify homology of the localized cochain model with its ordinary cohomology. -/
def localizedHomology (A : Type*) [Category* A] [Abelian A] (n : ℤ) :
    DerivedCategory.Plus.Q ⋙ DerivedCategory.Plus.homologyFunctor A n ≅
      CochainComplex.Plus.ι A ⋙ HomologicalComplex.homologyFunctor A (.up ℤ) n :=
  (associator _ _ _).symm ≪≫ isoWhiskerRight (DerivedCategory.Plus.QCompιIso A) _ ≪≫
    (associator _ _ _) ≪≫ isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors A n)

/-- The comparison to direct image of homology, before localization. -/
def termwiseEdge (n : ℤ) :
    (P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙
      DerivedCategory.Plus.homologyFunctor D n ⟶
    DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.homologyFunctor C n ⋙ P) :=
  (associator _ _ _).hom ≫ whiskerLeft _ (localizedHomology D n).hom ≫
    (associator _ _ _).inv ≫ whiskerRight P.mapCochainComplexPlusCompι.hom _ ≫
    (associator _ _ _).hom ≫ whiskerLeft (CochainComplex.Plus.ι C) (termwiseHomology P n) ≫
    (associator _ _ _).inv ≫ whiskerRight (localizedHomology C n).inv _ ≫
    (associator _ _ _).hom

/-- The comparison on derived direct image agrees with the termwise map
on every bounded-below injective model. -/
def edge (n : ℤ) :
    P.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n ⟶
      DerivedCategory.Plus.homologyFunctor C n ⋙ P := by
  let H := DerivedCategory.Plus.homologyFunctor D n
  let η := whiskerRight P.rightDerivedFunctorPlusUnit H ≫ (associator _ _ _).hom
  have h : (CochainComplex.Plus.localizerMorphism C).Derives
      ((P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) ⋙ H) := by
    intro K L v hv
    change IsIso (H.map (((CochainComplex.Plus.localizerMorphism C).functor ⋙
      P.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q).map v))
    have := CochainComplex.Plus.localizerMorphism_derives_mapCochainComplexPlus P v hv
    infer_instance
  letI := h.isRightDerivedFunctor_of_isIso η (fun K => by
    dsimp [η, H]
    infer_instance)
  exact (P.rightDerivedFunctorPlus ⋙ H).rightDerivedDesc η
    (CochainComplex.Plus.quasiIso C) _ (termwiseEdge P n)

end HomologyComparison

section Schemes

open _root_.AdvancedHomologicalAlgebra.HigherDirectImagesIndependentCoefficients (relativeUnitIso)
open _root_.AdvancedHomologicalAlgebra.HigherDirectImagesOriginalTheory (RingedMap)
open _root_.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonIsoIff)
open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedSchemeSections

variable {X Y Z : Scheme.{u}}

/-- The actual morphism of ringed spaces underlying a morphism of schemes. -/
def ringedMap (f : X ⟶ Y) : RingedMap X.ringCatSheaf Y.ringCatSheaf :=
  ⟨f.base.hom, fun V => (f.app V.unop).hom, fun i =>
    congrArg RingCat.Hom.hom (f.toRingCatSheafHom.hom.naturality i).symm⟩

/-- Pushforward of an injective is acyclic for the next scheme pushforward. -/
lemma compositionIsIso (a : X ⟶ Y) (b : Y ⟶ Z) (K : DerivedCategory.Plus X.Modules) :
    IsIso ((comparisonValue (Scheme.Modules.pushforward a) (Scheme.Modules.pushforward b)).app K) := by
  apply (comparisonIsoIff X.Modules Y.Modules Z.Modules
    (Scheme.Modules.pushforward a) (Scheme.Modules.pushforward b)).mpr _ K
  intro I hI
  exact relativeUnitIso.{u,u,u,u,u,u,u} (ringedMap a) (ringedMap b) I hI

/-- Derived composition for scheme pushforward with its canonical normalization. -/
def composePushforward (a : X ⟶ Y) (b : Y ⟶ Z) :
    (Scheme.Modules.pushforward a ⋙ Scheme.Modules.pushforward b).rightDerivedFunctorPlus ≅
      derivedPushforwardValue a ⋙ derivedPushforwardValue b := by
  let c := comparisonValue (Scheme.Modules.pushforward a) (Scheme.Modules.pushforward b)
  have hc : IsIso c := (NatTrans.isIso_iff_isIso_app c).mpr (compositionIsIso a b)
  exact @asIso _ _ _ _ c hc

variable {X' S T : Scheme.{u}}

/-- Direct image around the commutative square, with the canonical identification
of inverse images of opens. -/
def pushforwardSquare {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : a ≫ f = b ≫ g) :
    Scheme.Modules.pushforward a ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward b ⋙ Scheme.Modules.pushforward g :=
  Scheme.Modules.pushforwardComp a f ≪≫ Scheme.Modules.pushforwardCongr h ≪≫
    (Scheme.Modules.pushforwardComp b g).symm

/-- The unit for ordinary pullback followed by the map into derived direct
image. This construction starts with the ordinary pullback of the coefficient. -/
def pullbackUnit (a : X' ⟶ X) (M : X.Modules) :
    (DerivedCategory.Plus.singleFunctor X.Modules 0).obj M ⟶
      (derivedPushforwardValue a).obj
        ((DerivedCategory.Plus.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback a).obj M)) :=
  (DerivedCategory.Plus.singleFunctor X.Modules 0).map
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M) ≫
    (unitOnStalk (Scheme.Modules.pushforward a)).app _

/-- The morphism on derived pushforwards before taking cohomology and adjunction. -/
def derivedComparison {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : a ≫ f = b ≫ g) (M : X.Modules) :
    (derivedPushforwardValue f).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj M) ⟶
      (derivedPushforwardValue g).obj ((derivedPushforwardValue b).obj
        ((DerivedCategory.Plus.singleFunctor X'.Modules 0).obj ((Scheme.Modules.pullback a).obj M))) :=
  (derivedPushforwardValue f).map (pullbackUnit a M) ≫
    (composePushforward a f).inv.app _ ≫
    (pushforwardSquare h).hom.rightDerivedFunctorPlus.app _ ≫
    (composePushforward b g).hom.app _

/-- The unadjointed map, formed by taking cohomology and applying the
canonical map from cohomology of derived pushforward to pushforward of
cohomology. -/
def unadjointed {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : a ≫ f = b ≫ g) (q : ℕ) (M : X.Modules) :
    (higherDirectImageValue f q).obj M ⟶
      (Scheme.Modules.pushforward g).obj
        ((higherDirectImageValue b q).obj ((Scheme.Modules.pullback a).obj M)) :=
  ((natRightDerivedIso (Scheme.Modules.pushforward f) q).inv.app M) ≫
    (DerivedCategory.Plus.homologyFunctor S.Modules (q : ℤ)).map (derivedComparison h M) ≫
    (edge (Scheme.Modules.pushforward g) (q : ℤ)).app _ ≫
    (Scheme.Modules.pushforward g).map ((natRightDerivedIso (Scheme.Modules.pushforward b) q).hom.app _)

def comparisonType := ∀ {X X' S T : Scheme.{u}}
    {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S},
    IsPullback a b f g → ∀ (q : ℕ) (M : X.Modules),
      (Scheme.Modules.pullback g).obj ((higherDirectImageValue f q).obj M) ⟶
        (higherDirectImageValue b q).obj ((Scheme.Modules.pullback a).obj M)

def comparisonValueOnSquare : comparisonType.{u} :=
  fun {_ _ _ _ _ _ _ g} h q M =>
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm
      (unadjointed h.w q M)

/-- The adjoints for two successive squares give the adjoint for their
outer rectangle, using composition of ordinary pullback and pushforward. -/
def transitivityType : Prop :=
  ∀ {X X' S T X₂ T₂ : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    {a₂ : X₂ ⟶ X'} {b₂ : X₂ ⟶ T₂} {g₂ : T₂ ⟶ T}
    (h : IsPullback a b f g) (h₂ : IsPullback a₂ b₂ b g₂) (q : ℕ) (M : X.Modules),
    let N := (Scheme.Modules.pullback a).obj M
    let w : (a₂ ≫ a) ≫ f = b₂ ≫ (g₂ ≫ g) := (h₂.paste_horiz h).w
    unadjointed h.w q M ≫
      (Scheme.Modules.pushforward g).map (unadjointed h₂.w q N) ≫
      (Scheme.Modules.pushforwardComp g₂ g).hom.app _ ≫
      (Scheme.Modules.pushforward (g₂ ≫ g)).map
        ((higherDirectImageValue b₂ q).map ((Scheme.Modules.pullbackComp a₂ a).hom.app M)) =
    unadjointed w q M

/-- Restriction to a base open identifies the restricted higher direct image
with the higher direct image on the inverse-image open. -/
def openRestrictionType : Prop :=
  ∀ {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) [IsOpenImmersion g] (q : ℕ) (M : X.Modules),
    IsIso (comparisonValueOnSquare h q M)

end Schemes

section CochainModels

open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedSchemeSections
open _root_.AdvancedHomologicalAlgebra.CechToCohomology (intComputationIso)

variable {X X' S T : Scheme.{u}} {a : X' ⟶ X}

/-- An injective cochain model for a module in degree zero. -/
structure Model {C : Type*} [Category* C] [Abelian C] (M : C) where
  complex : CochainComplex.Plus C
  augmentation : (stalkComplex C).obj M ⟶ complex
  quasiIso : QuasiIso augmentation.hom
  injective : ∀ i, Injective (complex.obj.X i)

/-- The right derived object computed on the indicated model. -/
def modelIso {C D : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
    [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] {M : C} (I : Model M) (q : ℕ) :
    (F.rightDerived q).obj M ≅
      ((F.mapHomologicalComplex (.up ℤ)).obj I.complex.obj).homology (q : ℤ) :=
  (natRightDerivedIso F q).symm.app M ≪≫
    intComputationIso F M I.complex I.augmentation I.quasiIso I.injective q

/-- The cochain roof for the pullback unit. The leg into the replacement
of the pushed-forward model is a quasi-isomorphism. -/
structure UnitModel (a : X' ⟶ X) (M : X.Modules)
    (I : Model M) (J : Model ((Scheme.Modules.pullback a).obj M)) where
  replacement : CochainComplex.Plus X.Modules
  injective : ∀ i, Injective (replacement.obj.X i)
  resolution : (Scheme.Modules.pushforward a).mapCochainComplexPlus.obj J.complex ⟶ replacement
  quasiIso : QuasiIso resolution.hom
  lift : I.complex ⟶ replacement
  commutes :
    DerivedCategory.Plus.Q.map (I.augmentation ≫ lift) =
      DerivedCategory.Plus.Q.map
        ((stalkComplex X.Modules).map ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M) ≫
          (mappedStalk (Scheme.Modules.pushforward a)).hom.app _ ≫
          (Scheme.Modules.pushforward a).mapCochainComplexPlus.map J.augmentation ≫ resolution)

/-- Termwise cohomology of a functor applied to a cochain model. -/
def modelCohomology {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]
    (F : C ⥤ D) [F.Additive] (q : ℕ) : CochainComplex C ℤ ⥤ D :=
  F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) (q : ℤ)

/-- The section of sheaf cohomology associated to a cohomology class of
sections. This is induced by the quotient of the cycles in the sheaf
complex and is the canonical sheafification map on each open. -/
def sectionClassMap {S : Scheme.{u}} (U : S.Opens) (K : CochainComplex S.Modules ℤ)
    (q : ℕ) :
    (modelCohomology (sections U) q).obj K ⟶ (sections U).obj (K.homology (q : ℤ)) :=
  (termwiseHomology (sections U) (q : ℤ)).app K

/-- Compatibility is asserted for the same unit roof on every open. At
the terminal open of affine bases, whenever the canonical section-class
maps are isomorphisms, this square identifies the adjoint comparison with
extension of scalars of the map computed on section complexes. -/
def onCochainModelsType : Prop :=
  ∀ {X X' S T : Scheme.{u}} {a : X' ⟶ X} {f : X ⟶ S} {b : X' ⟶ T} {g : T ⟶ S}
    (h : IsPullback a b f g) (q : ℕ) (M : X.Modules)
    (I : Model M) (J : Model ((Scheme.Modules.pullback a).obj M))
    (L : UnitModel a M I J),
    let P := Scheme.Modules.pushforward f
    let Q := Scheme.Modules.pushforward b
    let G := Scheme.Modules.pushforward g
    let c := (mapHomologicalComplexCompIso (pushforwardSquare h.w) (.up ℤ)).hom.app J.complex.obj
    ∀ U : S.Opens,
      let E := sections U
      let C := modelCohomology (P ⋙ E) q
      let D := modelCohomology ((Q ⋙ G) ⋙ E) q
      ∃ (_ : IsIso (C.map L.resolution.hom)),
        ∃ r : C.obj I.complex.obj ⟶ D.obj J.complex.obj,
          r = C.map L.lift.hom ≫ inv (C.map L.resolution.hom) ≫
            (modelCohomology E q).map c ∧
          r ≫ sectionClassMap U ((G.mapHomologicalComplex (.up ℤ)).obj
              ((Q.mapHomologicalComplex (.up ℤ)).obj J.complex.obj)) q ≫
              E.map ((termwiseHomology G (q : ℤ)).app
                ((Q.mapHomologicalComplex (.up ℤ)).obj J.complex.obj)) =
            sectionClassMap U ((P.mapHomologicalComplex (.up ℤ)).obj I.complex.obj) q ≫
              E.map ((modelIso P I q).inv ≫ unadjointed h.w q M ≫
                G.map (modelIso Q J q).hom)

end CochainModels

section ResidueField

open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedSchemeSections
variable {S X : Scheme.{u}}

/-- The module stalk with its action by the actual commutative local ring. -/
def moduleAtPoint (s : S) (R : S.Modules) : ModuleCat.{u} (S.presheaf.stalk s) := by
  let F : S.toTopCat.Presheaf CommRingCat.{u} := S.presheaf
  let P : PresheafOfModules.{u} (F ⋙ forget₂ CommRingCat RingCat) := R.val
  haveI : Module (F.stalk s) ↑(TopCat.Presheaf.stalk P.presheaf s) := inferInstance
  exact ModuleCat.of (F.stalk s) ↑(TopCat.Presheaf.stalk P.presheaf s)

/-- Evaluation on the terminal open of a spectrum with the action of its
coordinate ring. -/
def spectrumSections (k : CommRingCat.{u}) : (Spec k).Modules ⥤ ModuleCat.{u} k :=
  sections ⊤ ⋙ ModuleCat.restrictScalars (Scheme.ΓSpecIso k).inv.hom

/-- The terms of the residue comparison are the extension of scalars of
the stalk and the cohomology of the actual scheme-theoretic fibre. -/
def residueFieldComparisonType := ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S)
    (q : ℕ) (M : X.Modules),
  let R := (higherDirectImageValue f q).obj M
  let N := (Scheme.Modules.pullback (f.fiberι s)).obj M
  let K := ModuleCat.extendScalars.{u,u,u} (S.residue s).hom
  K.obj (moduleAtPoint s R) ⟶ (baseCohomologyValue (f.fiberToSpecResidueField s) ⊤ q).obj N

lemma top_le_residue_preimage (s : S) (U : S.Opens) (hs : s ∈ U) :
    ⊤ ≤ (S.fromSpecResidueField s) ⁻¹ᵁ U := by
  intro x _
  change (S.fromSpecResidueField s) x ∈ U
  simpa only [Scheme.fromSpecResidueField_apply] using hs

set_option maxHeartbeats 1000000 in
/-- Both identifications with the residue-field fibre are normalized:
the source by the pullback unit on germs, the target by the class map on
the same injective model. -/
def residueFieldNormalizationType : Prop :=
  ∃ φ : residueFieldComparisonType.{u},
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) (s : S) (q : ℕ) (M : X.Modules),
    let k := S.residueField s
    let g := S.fromSpecResidueField s
    let a := f.fiberι s
    let b := f.fiberToSpecResidueField s
    let E := spectrumSections k
    let R := (higherDirectImageValue f q).obj M
    let N := (Scheme.Modules.pullback a).obj M
    let K := ModuleCat.extendScalars.{u,u,u} (S.residue s).hom
    let adj := ModuleCat.extendRestrictScalarsAdj (S.residue s).hom
    let h : IsPullback a b f g := IsPullback.of_hasPullback f g
    ∃ e : K.obj (moduleAtPoint s R) ≅ E.obj ((Scheme.Modules.pullback g).obj R),
      (∀ (U : S.Opens) (hs : s ∈ U) (x : R.val.obj (op U)),
        (adj.homEquiv _ _ e.hom) (TopCat.Presheaf.germ R.val.presheaf U s hs x) =
          ((Scheme.Modules.pullback g).obj R).val.map
            (homOfLE (top_le_residue_preimage s U hs)).op
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app R).app U x)) ∧
      ∀ J : Model N,
        let P := Scheme.Modules.pushforward b
        let H := (P.mapHomologicalComplex (.up ℤ)).obj J.complex.obj
        let JΓ := ((sections (⊤ : (f.fiber s).Opens)).mapHomologicalComplex (.up ℤ)).obj J.complex.obj
        let e₀ := modelIso (sections (⊤ : (f.fiber s).Opens)) J q
        let V := ModuleCat.restrictScalars (Scheme.ΓSpecIso k).inv.hom
        let W := ModuleCat.restrictScalars b.appTop.hom
        let e₁ := ModuleCat.restrictScalarsComp' (Scheme.ΓSpecIso k).inv.hom b.appTop.hom
          ((Scheme.ΓSpecIso k).inv ≫ b.appLE ⊤ ⊤ le_top).hom (by
            have hh : b.appLE ⊤ ⊤ le_top = b.appTop := (b.app_eq_appLE (U := ⊤)).symm
            rw [← CommRingCat.hom_comp, hh])
        ∃ d : (baseCohomologyValue b ⊤ q).obj N ≅ E.obj ((higherDirectImageValue b q).obj N),
          d.hom = (baseScalars b ⊤).map e₀.hom ≫ e₁.hom.app _ ≫
            V.map (((JΓ.sc (q : ℤ)).mapHomologyIso W).inv ≫
              sectionClassMap ⊤ H q ≫ (sections ⊤).map (modelIso P J q).inv) ∧
          φ f s q M ≫ d.hom = e.hom ≫ E.map (comparisonValueOnSquare h q M)

end ResidueField


end Specs.SchemeFoundations.HigherImageBaseChangeMap
