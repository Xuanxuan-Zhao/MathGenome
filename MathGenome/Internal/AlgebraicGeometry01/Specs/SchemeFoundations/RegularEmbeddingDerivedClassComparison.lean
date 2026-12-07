import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClosedPushforwardTraceSections
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CechDerivedUnitEvaluation
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.DerivedSectionsComposition

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison

open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.FiniteLocallyFreeDualTensorSpecs (mapTensor mapInternalHom)
open _root_.SchemeFoundations.DerivedSchemeSections (baseScalars sections)
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue rightDerivedPostcompose)
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.ClosedPushforwardTraceSections
open Specs.SchemeFoundations.CechEvaluationComposition (EvaluationPairing CohomologyComparison)
open Specs.SchemeFoundations.CechDerivedUnitEvaluation (HScalar)
open Specs.SchemeFoundations.OrderedCechRoofComparison (inDerived)
open _root_.AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open _root_.AdvancedHomologicalAlgebra.DerivedSectionsComposition (exactDerivedIdentification)
open _root_.AdvancedHomologicalAlgebra.ExactFunctorLocalization
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition (comparisonValue)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {Z P : Scheme.{u}}
variable {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
variable {n d : ℕ}

/-- The scalar comparison on the terminal open uses derived postcomposition
by the actual exact restriction of scalars. -/
def HasCanonicalBaseComparison (C : SectionsComparison D)
    {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∀ (a : ℤ) (M : DerivedCategory.Plus X.Modules),
    let T := baseScalars q (⊤ : X.Opens)
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    let F₀ := sections (⊤ : X.Opens)
    letI : F₀.Additive := inferInstanceAs ((sections (⊤ : X.Opens)).Additive)
    let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} k) a
    ((C.baseIso q ⊤ a).hom.app M) =
      B.map ((comparisonValue F₀ T).app M ≫
        (exactDerivedIdentification T).hom.app (F₀.rightDerivedFunctorPlus.obj M)) ≫
      (cohomologyIso T a).hom.app (DerivedCategory.Plus.ι.obj (F₀.rightDerivedFunctorPlus.obj M))

abbrev pushedSource (i : Z ⟶ P) (E : Z.Modules) :=
  (boundedQ P).obj (pushBounded i ((singleBounded Z 0).obj E))

abbrev pushedSourceMap (i : Z ⟶ P) {E E' : Z.Modules} (f : E ⟶ E') :
    pushedSource i E ⟶ pushedSource i E' :=
  (boundedQ P).map ((bounded P).homMk
    ((pushComplex i).map ((HomologicalComplex.single Z.Modules (.up ℤ) 0).map f)))

abbrev stalk (X : Scheme.{u}) := DerivedCategory.Plus.singleFunctor X.Modules 0

abbrev homInSecond (D : DerivedModel H S) {X : Scheme.{u}}
    (B : DerivedCategory.Bounded X.Modules) :=
  CategoryTheory.Prod.sectR (op B) _ ⋙ D.rHom X

abbrev baseSections {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :=
  derivedGlobalSections q ⋙ DerivedCategory.Plus.ι

instance {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :
    (baseSections q).CommShift ℤ := by
  unfold baseSections derivedGlobalSections Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
  infer_instance

def sectionCohomology {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) (b : ℕ) :
    stalk X ⋙ baseSections q ⋙ HScalar (CommRingCat.of k) (b : ℤ) ≅
      baseCohomologyValue q ⊤ b :=
  by
    let T := baseScalars q (⊤ : X.Opens)
    letI : T.Additive := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteLimits T := by unfold T baseScalars; infer_instance
    letI : PreservesFiniteColimits T := by unfold T baseScalars; infer_instance
    exact natRightDerivedIso (sections (⊤ : X.Opens) ⋙ T) b ≪≫
      rightDerivedPostcompose (sections (⊤ : X.Opens)) T b

abbrev dualCoefficientMap {E E' W : Z.Modules} (f : E ⟶ E') :
    tensor (dual E') W ⟶ tensor (dual E) W :=
  mapTensor (mapInternalHom f (𝟙 (unit Z))) (𝟙 W)

/-- The morphism obtained by inserting the augmentations, shifting, and applying
the inverse of the annihilator adjunction to a morphism into the canonical sheaf. -/
def projectiveAdjoint (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (r : ℤ)
    (b : (single Z).obj E ⟶ (((single Z).obj (ωZ i p d))⟦(d : ℤ)⟧)⟦r⟧) :
    DerivedCategory.Bounded.ι.obj (pushedSource i E) ⟶
      (DerivedCategory.Plus.ι.obj ((stalk P).obj (ωP p n)⟦(n : ℤ)⟧))⟦r⟧ :=
  letI := A.exactPush
  let e := (push i).mapDerivedCategoryFactors.app (shapeSingle Z E)
  let Q := DerivedCategory.Plus.ι (C := P.Modules)
  let q := (Q.commShiftIso (n : ℤ)).app ((stalk P).obj (ωP p n))
  e.inv ≫ (L.homEquiv _ ((n : ℤ) + r)).symm
      (b ≫ (shiftFunctor _ r).map K.shifted.inv ≫
        (shiftFunctorAdd _ (n : ℤ) r).inv.app _) ≫
    (shiftFunctorAdd _ (n : ℤ) r).hom.app _ ≫
    (shiftFunctor _ r).map ((shiftFunctor _ (n : ℤ)).map ρ.inv ≫ q.inv)

/-- The actual regular-embedding comparison on bounded-below models. -/
def comparisonOnPlus (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    (homInSecond D (pushedSource i E)).obj ((stalk P).obj (ωP p n)⟦(n : ℤ)⟧) ≅
      (stalk P).obj ((push i).obj (tensor (dual E) (ωZ i p d)))⟦(d : ℤ)⟧ := by
  let V := homInSecond D (pushedSource i E)
  letI : V.CommShift ℤ := D.secondShift (pushedSource i E)
  let j := DerivedCategory.Plus.ι (C := P.Modules)
  let e : (stalk P).obj (ωP p n) ≅ (injectiveQ P).obj I :=
    j.preimageIso (ρ ≪≫ (injectiveQIso I).symm)
  exact V.mapIso ((shiftFunctor _ (n : ℤ)).mapIso e) ≪≫
    (V.commShiftIso (n : ℤ)).app ((injectiveQ P).obj I) ≪≫
    j.preimageIso (((j.commShiftIso (n : ℤ)).app (V.obj ((injectiveQ P).obj I))) ≪≫
      K.compare E hE ≪≫
      ((j.commShiftIso (d : ℤ)).symm.app
        ((stalk P).obj ((push i).obj (tensor (dual E) (ωZ i p d))))))

/-- Apply global sections, commute with the shift, and use the closed-sections
comparison on the pushforward of the dual coefficients. -/
def comparisonOnSections (K : DualizingComparison (p := p) F G n d)
    (ρ : (single P).obj (ωP p n) ≅ DerivedCategory.Q.obj I.obj)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    (e : letI := A.exactPush; sectionsPushIsoType i p) :
    (baseSections p).obj
      ((homInSecond D (pushedSource i E)).obj ((stalk P).obj (ωP p n)⟦(n : ℤ)⟧)) ≅
      ((baseSections (i ≫ p)).obj
        ((stalk Z).obj (tensor (dual E) (ωZ i p d))))⟦(d : ℤ)⟧ := by
  letI := A.exactPush
  exact (baseSections p).mapIso (comparisonOnPlus K ρ E hE) ≪≫
    ((baseSections p).commShiftIso (d : ℤ)).app _ ≪≫
    (shiftFunctor _ (d : ℤ)).mapIso
      (DerivedCategory.Plus.ι.mapIso (sectionsStalkIso i p e _))

/-- The normalized β class after commuting the degree-d shift and undoing the
regular-embedding comparison. -/
def classComparisonType : Prop :=
  ∀ {k : Type u} [Field k] {Z P : Scheme.{u}} {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
    {n d : ℕ} (K : DualizingComparison (p := p) F G n d)
    (ρ : shapeSingle P (ωP p n) ⟶ I.obj) [QuasiIso ρ],
    HasCanonicalBaseComparison C p →
    letI := A.exactPush
    ∀ (e : sectionsPushIsoType i p), OnComplex i p e →
      ∀ (E : Z.Modules) (hE : IsFiniteLocallyFree E)
        {J : Type u} [LinearOrder J] {U : J → Z.Opens}
        {eČ : CohomologyComparison (i ≫ p) U} {hW : (ωZ i p d).IsQuasicoherent}
        (T : EvaluationPairing (i ≫ p) U eČ E (ωZ i p d) hW)
        (r : ℤ) (b : ℕ) (hb : (d : ℤ) + r = (b : ℤ))
        (y : (baseCohomologyValue (i ≫ p) ⊤ b).obj (tensor (dual E) (ωZ i p d))),
        let ρ₀ := asIso (DerivedCategory.Q.map ρ)
        let V := (stalk P).obj (ωP p n)⟦(n : ℤ)⟧
        let β := T.beta b ((eČ _ T.hD b).hom
          ((baseCohomologyValue (i ≫ p) ⊤ b).map T.dualTensor.hom y))
        let y₀ := (sectionCohomology (i ≫ p) b).inv.app
          (tensor (dual E) (ωZ i p d)) y
        let y₁ := (((HScalar (CommRingCat.of k) 0).shiftIso (d : ℤ) r (b : ℤ) hb).inv.app
          ((baseSections (i ≫ p)).obj ((stalk Z).obj (tensor (dual E) (ωZ i p d))))) y₀
        let x := (HScalar (CommRingCat.of k) r).map (comparisonOnSections K ρ₀ E hE e).inv y₁
        baseComparison C p ⊤ (pushedSource i E) V r x =
          restrictMorph ⊤ r (projectiveAdjoint K ρ₀ E r
            (β ≫ (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _))

/-- Naturality of the actual regular comparison for pullback by a morphism of
finite locally free sheaves. -/
def comparisonNaturalityType : Prop :=
  ∀ {k : Type u} [Field k] {Z P : Scheme.{u}} {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
    {n d : ℕ} (K : DualizingComparison (p := p) F G n d)
    {E E' : Z.Modules} (hE : IsFiniteLocallyFree E) (hE' : IsFiniteLocallyFree E')
    (f : E ⟶ E'),
    let M := (injectiveQ P).obj I
    (shiftFunctor _ (n : ℤ)).map (DerivedCategory.Plus.ι.map
      ((D.rHom P).map ((pushedSourceMap i f).op, 𝟙 M))) ≫ (K.compare E hE).hom =
      (K.compare E' hE').hom ≫ (shiftFunctor _ (d : ℤ)).map
        ((single P).map ((push i).map (dualCoefficientMap (W := ωZ i p d) f)))

end Specs.SchemeFoundations.RegularEmbeddingDerivedClassComparison
