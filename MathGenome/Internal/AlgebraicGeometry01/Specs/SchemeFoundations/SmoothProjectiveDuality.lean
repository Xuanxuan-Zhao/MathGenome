import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveTraceDuality
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CechEvaluationComposition

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.SmoothProjectiveDuality

open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.FiniteLocallyFreeDualTensorSpecs (mapInternalHom mapTensor)
open ProjectiveTwistCohomology (ProjectiveComparison)
open ProjectiveTwistSheaves (P)
open AmbientProjectiveTraceDuality (structuralMap TopForms CanonicalTwist RGamma
  boundedToPlus sheafStalk shiftedTopForms scalarStalk sourceFunctor targetFunctor)
open RegularEmbeddingDualizingSheaf
open DerivedSheafHom
open DerivedSchemeSections (derivedBaseSectionsValue)
open Specs.DerivedFormalization.DerivedHomModels (Models rHomValue)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k : Type u} [Field k] {n d : ℕ} {Z : Scheme.{u}}

abbrev Dk (k : Type u) [Field k] := DerivedCategory (ModuleCat.{u} k)

abbrev sectionsOver {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) :
    DerivedCategory.Plus X.Modules ⥤ Dk k :=
  derivedBaseSectionsValue p ⊤ ⋙ DerivedCategory.Plus.ι

instance {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) :
    (sectionsOver p).CommShift ℤ := by
  unfold sectionsOver derivedBaseSectionsValue
  infer_instance

abbrev Hk (k : Type u) [Field k] (a : ℤ) :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} k) a

abbrev derivedSheafSections {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) :=
  DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙ sectionsOver p

abbrev dualCoefficients {X : Scheme.{u}} (W E : X.Modules) := tensor (dual E) W

def dualCoefficientsMap {X : Scheme.{u}} (W : X.Modules) {E E' : X.Modules} (f : E ⟶ E') :
    dualCoefficients W E' ⟶ dualCoefficients W E :=
  mapTensor (mapInternalHom f (𝟙 (unit X))) (𝟙 W)

/-- Apply a shift-compatible functor to a morphism into a shift. -/
def applyShifted {C B : Type*} [Category* C] [Category* B] [HasShift C ℤ] [HasShift B ℤ]
    (F : C ⥤ B) [F.CommShift ℤ] {X Y : C} (a : ℤ) (f : X ⟶ Y⟦a⟧) :
    F.obj X ⟶ (F.obj Y)⟦a⟧ :=
  F.map f ≫ (F.commShiftIso a).hom.app Y

/-- A scalar-valued derived map in complementary degree, applied to cohomology. -/
def scalarValue {X : Dk k} {a : ℤ} (f : X ⟶ (scalarStalk (CommRingCat.of k))⟦-a⟧)
    (x : (Hk k a).obj X) : k :=
  (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).hom.app
    (ModuleCat.of k k)
      ((((Hk k 0).shiftIso (-a) a 0 (neg_add_cancel a)).hom.app _)
        ((Hk k a).map f x))

abbrev pushedInput (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p)
    (E : Z.Modules) : DerivedCategory.Bounded (P M.p).Modules :=
  (boundedQ _).obj (pushBounded i ((singleBounded Z 0).obj E))

abbrev HSheaf {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (F : X.Modules) (a : ℕ) :=
  (DerivedSchemeSections.baseCohomologyValue p ⊤ a).obj F

abbrev scalarDual (L : Models.{u,u} k) (B : Dk k) :=
  (rHomValue L).obj (op B, scalarStalk (CommRingCat.of k))

/-- Realization of the annihilator adjoint of a shifted map into the canonical sheaf. -/
def projectiveAdjoint (M : ProjectiveComparison (CommRingCat.of k) n) {i : Z ⟶ P M.p}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex (P M.p)} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
    (K : DualizingComparison (p := structuralMap M) F G n d)
    (ρ : (single (P M.p)).obj (TopForms M) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (r : ℤ)
    (b : (single Z).obj E ⟶ (((single Z).obj (ωZ i (structuralMap M) d))⟦(d : ℤ)⟧)⟦r⟧) :
    DerivedCategory.Bounded.ι.obj (pushedInput M i E) ⟶
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ :=
  letI := A.exactPush
  let e := (push i).mapDerivedCategoryFactors.app (shapeSingle Z E)
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let q := (j.commShiftIso (n : ℤ)).app (sheafStalk (TopForms M))
  e.inv ≫ (L.homEquiv _ ((n : ℤ) + r)).symm
      (b ≫ (shiftFunctor _ r).map K.shifted.inv ≫
        (shiftFunctorAdd _ (n : ℤ) r).inv.app _) ≫
    (shiftFunctorAdd _ (n : ℤ) r).hom.app _ ≫
    (shiftFunctor _ r).map ((shiftFunctor _ (n : ℤ)).map ρ.inv ≫ q.inv)

/-- The shifted annihilator comparison induces the ordered Koszul and conormal
identification on the sole cohomology sheaf of the annihilator complex. -/
def IsNormalizedRegularComparison {X Y T : Scheme.{u}} {i : X ⟶ Y}
    [IsClosedImmersion i] {p : Y ⟶ T}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex Y} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
    (ρ : shapeSingle Y (ωP p n) ⟶ I.obj) (K : DualizingComparison (p := p) F G n d) : Prop :=
  ∀ (_ : Nonempty X), ∃ R : RegularPurity (p := p) F G n d ρ,
    ∃ e : DerivedCategory.Q.obj (asInjective L).obj ≅
        (singleIn (X := X) ((n-d : ℕ) : ℤ)).obj (ωZ i p d),
      RealizesHomology (R.quotientIso ≪≫ R.topForm) e ∧
        K.shifted = (shiftFunctor _ (n : ℤ)).mapIso e ≪≫ concentratedShift R.dim_le (ωZ i p d)

def pushedMap (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p)
    {E E' : Z.Modules} (f : E ⟶ E') : pushedInput M i E ⟶ pushedInput M i E' :=
  (boundedQ _).map ((bounded _).homMk
    ((pushComplex i).map ((HomologicalComplex.single _ (.up ℤ) 0).map f)))

/-- The two comparisons have the same source, the derived global sections
of the shared ambient derived sheaf Hom into the shifted top forms. -/
structure Assembly (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p)
    (d : ℕ) where
  canonicalForms : TopForms M ≅ CanonicalTwist M
  frames : AmbientProjectiveTraceDuality.PreservesFrames M canonicalForms
  projectiveTrace : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k)
  traceCoefficient : AmbientProjectiveTraceDuality.IsCoefficientTrace M canonicalForms projectiveTrace
  internalMaps : InternalMaps.{u}
  signed : SignedModel internalMaps
  derived : DerivedModel internalMaps signed
  cohomology : SectionsComparison derived
  scalarModel : Models.{u,u} k
  scalarCohomology : Cohomology scalarModel
  ambient : sourceFunctor M derived ⟶ targetFunctor M scalarModel
  ambientTrace : AmbientProjectiveTraceDuality.RealizesTrace M derived cohomology
    scalarModel scalarCohomology projectiveTrace ambient
  closed : ClosedAdjunction i
  closedHom : ClosedHom closed internalMaps
  injectives : InjectiveComplex (P M.p)
  augmentation : shapeSingle (P M.p) (TopForms M) ⟶ injectives.obj
  augmentationQuasiIso : QuasiIso augmentation
  adjunction : InjectiveAdjunction closed injectives
  adjunctionComposition : ShiftedComposition adjunction
  homAdjunction : HomAdjunction closedHom cohomology adjunction
  regular : DualizingComparison (p := structuralMap M) closedHom homAdjunction n d
  closedSections (E : Z.Modules) :
    (RGamma M).obj ((boundedToPlus _).obj (pushedInput M i E)) ≅
      (derivedSheafSections (i ≫ structuralMap M)).obj E
  closedSections_natural {E E' : Z.Modules} (f : E ⟶ E') :
    (RGamma M).map ((boundedToPlus _).map (pushedMap M i f)) ≫ (closedSections E').hom =
      (closedSections E).hom ≫ (derivedSheafSections (i ≫ structuralMap M)).map f
  ambientIso (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    IsIso (ambient.app (op (pushedInput M i E)))

abbrev Assembly.augmentationIso {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) :
    (single (P M.p)).obj (TopForms M) ≅ DerivedCategory.Q.obj B.injectives.obj :=
  letI := B.augmentationQuasiIso
  asIso (DerivedCategory.Q.map B.augmentation)

/-- Identification of the derived pushforward of a single cochain complex
with the single cochain complex of the pushforward sheaf. -/
def pushedInputIso (M : ProjectiveComparison (CommRingCat.of k) n)
    (i : Z ⟶ P M.p) (A : ClosedAdjunction i) (E : Z.Modules) :
    (boundedToPlus _).obj (pushedInput M i E) ≅ sheafStalk ((push i).obj E) :=
  letI := A.exactPush
  DerivedCategory.Plus.ι.preimageIso
    (((push i).mapDerivedCategoryFactors.app (shapeSingle Z E)).symm ≪≫ viaPushSingle A E)

/-- The regular-embedding comparison after applying the original derived
sections functor and using the closed-pushforward sections comparison. -/
def Assembly.compare {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    (sourceFunctor M B.derived).obj (op (pushedInput M i E)) ≅
      ((derivedSheafSections (i ≫ structuralMap M)).obj
        (dualCoefficients (ωZ i (structuralMap M) d) E))⟦(d : ℤ)⟧ := by
  let V := CategoryTheory.Prod.sectR (op (pushedInput M i E)) _ ⋙ B.derived.rHom (P M.p)
  letI : V.CommShift ℤ := B.derived.secondShift (pushedInput M i E)
  let ρ : sheafStalk (TopForms M) ≅ (injectiveQ (P M.p)).obj B.injectives :=
    DerivedCategory.Plus.ι.preimageIso (B.augmentationIso ≪≫ (injectiveQIso B.injectives).symm)
  let e₁ := V.mapIso ((shiftFunctor _ (n : ℤ)).mapIso ρ) ≪≫
    (V.commShiftIso (n : ℤ)).app ((injectiveQ (P M.p)).obj B.injectives)
  let W := dualCoefficients (ωZ i (structuralMap M) d) E
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let e₂ : (V.obj ((injectiveQ (P M.p)).obj B.injectives))⟦(n : ℤ)⟧ ≅
      (sheafStalk ((push i).obj W))⟦(d : ℤ)⟧ :=
    j.preimageIso
      (((j.commShiftIso (n : ℤ)).app (V.obj ((injectiveQ (P M.p)).obj B.injectives))) ≪≫
        B.regular.compare E hE ≪≫
        ((j.commShiftIso (d : ℤ)).symm.app (sheafStalk ((push i).obj W))))
  exact (RGamma M).mapIso (e₁ ≪≫ e₂) ≪≫
    ((RGamma M).commShiftIso (d : ℤ)).app _ ≪≫
    (shiftFunctor _ (d : ℤ)).mapIso
      ((RGamma M).mapIso (pushedInputIso M i B.closed W).symm ≪≫ B.closedSections W)

/-- Inverse duality, from the dual-sheaf complex to scalar derived Hom. -/
def Assembly.inverseDuality {M : ProjectiveComparison (CommRingCat.of k) n}
    {i : Z ⟶ P M.p} (B : Assembly M i d) (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    ((derivedSheafSections (i ≫ structuralMap M)).obj
      (dualCoefficients (ωZ i (structuralMap M) d) E))⟦(d : ℤ)⟧ ≅
    scalarDual B.scalarModel ((derivedSheafSections (i ≫ structuralMap M)).obj E) :=
  letI := B.ambientIso E hE
  (B.compare E hE).symm ≪≫ asIso (B.ambient.app (op (pushedInput M i E))) ≪≫
    (rHomValue B.scalarModel).mapIso ((B.closedSections E).symm.op.prod (Iso.refl _))

/-- A fixed affine Čech model and the comparisons on cohomology. -/
structure CupModel {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (W : X.Modules) where
  index : Type u
  order : LinearOrder index
  finite : Fintype index
  opens : index → X.Opens
  covers : (⨆ j, opens j) = ⊤
  affine (j : index) : IsAffineOpen (opens j)
  descent : letI := order; CechEvaluationComposition.CohomologyComparison p opens
  quasicoherent : W.IsQuasicoherent
  evaluation (E : X.Modules) (hE : IsFiniteLocallyFree E) :
    letI := order
    CechEvaluationComposition.EvaluationPairing p opens descent E W quasicoherent
  unitEvaluation :
    letI := order
    CechEvaluationComposition.EvaluationPairing p opens descent (unit X) W quasicoherent
  cohomology (F : X.Modules) (a : ℕ) :
    (Hk k a).obj ((derivedSheafSections p).obj F) ≅ HSheaf p F a
  cohomology_natural (a : ℕ) {F G : X.Modules} (f : F ⟶ G) :
    (Hk k a).map ((derivedSheafSections p).map f) ≫ (cohomology G a).hom =
      (cohomology F a).hom ≫ (DerivedSchemeSections.baseCohomologyValue p ⊤ a).map f

/-- Degree zero of the ambient sections comparison sends this class to the
section 1 of the pushforward structure sheaf. -/
def pushedUnit (M : ProjectiveComparison (CommRingCat.of k) n) (i : Z ⟶ P M.p) :
    (Hk k 0).obj ((RGamma M).obj (sheafStalk ((push i).obj (unit Z)))) :=
  let S := _root_.SchemeFoundations.DerivedSchemeSections.sections (⊤ : (P M.p).Opens)
  let T := _root_.SchemeFoundations.DerivedSchemeSections.baseScalars (structuralMap M) ⊤
  (AmbientProjectiveTraceDuality.sectionCohomology M 0 ((push i).obj (unit Z))).inv
    ((T.mapIso (S.rightDerivedZeroIsoSelf.app _)).inv (1 : Γ(Z, i ⁻¹ᵁ (⊤ : (P M.p).Opens))))

/-- The trace of a top-degree class is the scalar value at the global unit
of the derived composite of its annihilator adjoint and the ambient trace. -/
def IsSchemeTrace {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p}
    (B : Assembly M i d) (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (τ : HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d →ₗ[k] k) : Prop :=
  letI := Q.order
  ∀ z,
    let b := Q.unitEvaluation.gamma d ((Q.descent _ Q.quasicoherent d).hom z)
    let b' := b ≫ (shiftFunctorZero (DC Z) ℤ).inv.app _
    let t := AmbientProjectiveTraceDuality.mapShifted M 0
      (projectiveAdjoint M B.regular B.augmentationIso (unit Z) 0 b') ≫
        (shiftFunctor _ (0 : ℤ)).map B.projectiveTrace
    τ z = scalarValue (a := 0) t
      ((Hk k 0).map ((RGamma M).map (pushedInputIso M i B.closed (unit Z)).inv)
        (pushedUnit M i))

/-- The map in cohomology is the functional given by the trace of the
ordered Čech cup followed by evaluation. -/
def CupCompatibility {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p}
    (B : Assembly M i d) (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (τ : HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d →ₗ[k] k) : Prop :=
  letI := Q.order
  let p := i ≫ structuralMap M
  let W := ωZ i (structuralMap M) d
  ∀ (E : Z.Modules) (hE : IsFiniteLocallyFree E) (a b : ℕ) (hab : a + b = d),
    ∀ (x : HSheaf p E a) (y : HSheaf p (dualCoefficients W E) b),
      let sh := ((Hk k 0).shiftIso (d : ℤ) (-(a : ℤ)) (b : ℤ) (by omega)).app
        ((derivedSheafSections p).obj (dualCoefficients W E))
      let y' := sh.inv ((Q.cohomology _ b).inv y)
      let φ := B.scalarCohomology.equiv _ (scalarStalk (CommRingCat.of k)) (-(a : ℤ))
        ((Hk k (-(a : ℤ))).map (B.inverseDuality E hE).hom y')
      scalarValue φ ((Q.cohomology E a).inv x) =
        τ (show HSheaf p W d from hab ▸ (Q.evaluation E hE).tensorCup a b x y)

/-- Each complementary cup pairing identifies both cohomology spaces with
the linear dual of the other. -/
def PerfectCupPairings {M : ProjectiveComparison (CommRingCat.of k) n} {i : Z ⟶ P M.p}
    (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
    (τ : HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d →ₗ[k] k) : Prop :=
  letI := Q.order
  let p := i ≫ structuralMap M
  let W := ωZ i (structuralMap M) d
  ∀ (E : Z.Modules) (hE : IsFiniteLocallyFree E) (a b : ℕ) (hab : a + b = d),
    ∃ (left : HSheaf p E a ≃ₗ[k] Module.Dual k (HSheaf p (dualCoefficients W E) b))
      (right : HSheaf p (dualCoefficients W E) b ≃ₗ[k] Module.Dual k (HSheaf p E a)),
    ∀ x y, left x y = τ (show HSheaf p W d from hab ▸ (Q.evaluation E hE).tensorCup a b x y) ∧
      right y x = left x y

/-- The chart model is the original projective space by ProjectiveTwistSheaves.model_eq. -/
def SmoothProjectiveDualityStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ), ∃ M : ProjectiveComparison (CommRingCat.of k) n,
    ∀ (d : ℕ) {Z : Scheme.{u}} (i : Z ⟶ P M.p) [IsClosedImmersion i]
      [Smooth (i ≫ structuralMap M)], SmoothEmbeddingAdjunction.PureDimension Z d →
      ∃ (B : Assembly M i d) (Q : CupModel (i ≫ structuralMap M) (ωZ i (structuralMap M) d))
        (τ : HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d →ₗ[k] k),
        IsNormalizedRegularComparison B.augmentation B.regular ∧
        IsSchemeTrace B Q τ ∧ CupCompatibility B Q τ ∧ PerfectCupPairings Q τ ∧
        (∀ (E E' : Z.Modules) (hE : IsFiniteLocallyFree E) (hE' : IsFiniteLocallyFree E')
          (f : E ⟶ E'),
          (shiftFunctor _ (d : ℤ)).map
              ((derivedSheafSections (i ≫ structuralMap M)).map
                (dualCoefficientsMap (ωZ i (structuralMap M) d) f)) ≫ (B.inverseDuality E hE).hom =
            (B.inverseDuality E' hE').hom ≫
              (rHomValue B.scalarModel).map (Prod.mkHom
                ((derivedSheafSections (i ≫ structuralMap M)).map f).op (𝟙 _))) ∧
        (∀ (E : Z.Modules) (_hE : IsFiniteLocallyFree E) (a : ℤ), a < 0 ∨ (d : ℤ) < a →
          IsZero ((Hk k a).obj ((derivedSheafSections (i ≫ structuralMap M)).obj E)) ∧
          IsZero ((Hk k ((d : ℤ) - a)).obj ((derivedSheafSections (i ≫ structuralMap M)).obj
            (dualCoefficients (ωZ i (structuralMap M) d) E)))) ∧
        (IsEmpty Z → IsZero (HSheaf (i ≫ structuralMap M) (ωZ i (structuralMap M) d) d) ∧
          ∀ (E : Z.Modules) (_hE : IsFiniteLocallyFree E),
            IsZero (scalarDual B.scalarModel ((derivedSheafSections (i ≫ structuralMap M)).obj E)) ∧
            IsZero (((derivedSheafSections (i ≫ structuralMap M)).obj
              (dualCoefficients (ωZ i (structuralMap M) d) E))⟦(d : ℤ)⟧))

end Specs.SchemeFoundations.SmoothProjectiveDuality
