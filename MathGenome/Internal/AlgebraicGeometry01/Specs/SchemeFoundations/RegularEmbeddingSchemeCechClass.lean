import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CechEvaluationComposition
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.CechToCohomology

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass

open _root_.SchemeFoundations.LineBundleSpecs
open _root_.SchemeFoundations.DerivedSchemeSections (baseScalars sections)
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.DerivedSchemeSections
  (baseCohomologyValue derivedBaseSectionsValue rightDerivedPostcompose)
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open Specs.SchemeFoundations.CechEvaluationComposition (EvaluationPairing CohomologyComparison)
open _root_.AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {Z P : Scheme.{u}}
variable {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
variable {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
variable {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
variable {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
variable {n d : ℕ}

abbrev stalk (X : Scheme.{u}) := DerivedCategory.Plus.singleFunctor X.Modules 0

abbrev HScalar (R : CommRingCat.{u}) (r : ℤ) :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} R) r

abbrev globalSections {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :=
  sections (⊤ : X.Opens) ⋙ baseScalars q ⊤

instance {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :
    (globalSections q).Additive := by
  unfold globalSections
  letI : (baseScalars q (⊤ : X.Opens)).Additive := by unfold baseScalars; infer_instance
  letI : (sections (⊤ : X.Opens)).Additive :=
    inferInstanceAs ((sections (⊤ : X.Opens)).Additive)
  infer_instance

abbrev baseSections {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :=
  derivedBaseSectionsValue q ⊤ ⋙ DerivedCategory.Plus.ι

instance {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k)) :
    (baseSections q).CommShift ℤ := by
  unfold baseSections derivedBaseSectionsValue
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

private def shiftedCoefficientIso {J : DC Z} {W : Z.Modules} {n d : ℕ}
    (s : J⟦(n : ℤ)⟧ ≅ ((single Z).obj W)⟦(d : ℤ)⟧)
    {E : Z.Modules} (O : DualTensor H E) :
    letI := O.additive
    letI := O.exactLimits
    letI := O.exactColimits
    (O.homFunctor.mapDerivedCategory.obj J)⟦(n : ℤ)⟧ ≅
      ((single Z).obj (tensor (dual E) W))⟦(d : ℤ)⟧ := by
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  let O₁ := O.homFunctor.mapDerivedCategory
  exact ((O₁.commShiftIso (n : ℤ)).symm.app J) ≪≫ O₁.mapIso s ≪≫
    (O₁.commShiftIso (d : ℤ)).app _ ≪≫
      (shiftFunctor _ (d : ℤ)).mapIso ((O.homFunctor.mapDerivedCategorySingleFunctor 0).app W ≪≫
        (single Z).mapIso (O.objIso W ≪≫ (O.iso W).symm))


/-- The regular comparison on the scheme, before applying exact pushforward. -/
def schemeComparison (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E) :
    (rHomModel D ((singleBounded Z 0).obj E) (asInjective L))⟦(n : ℤ)⟧ ≅
      (stalk Z).obj (tensor (dual E) (ωZ i p d))⟦(d : ℤ)⟧ := by
  let B := (singleBounded Z 0).obj E
  let O := K.dualTensor E hE
  let J := asInjective L
  letI := O.additive
  letI := O.exactLimits
  letI := O.exactColimits
  let j := DerivedCategory.Plus.ι (C := Z.Modules)
  let m := rHomModel D B J
  let z := (stalk Z).obj (tensor (dual E) (ωZ i p d))
  let e := j.mapIso ((D.model Z).app (op B, J)) ≪≫
    (DerivedCategory.Plus.QCompιIso Z.Modules).app (homModel S B J) ≪≫
    DerivedCategory.Q.mapIso (K.tensorModel E hE) ≪≫
    (O.homFunctor.mapDerivedCategoryFactors.app J.obj).symm
  exact j.preimageIso ((j.commShiftIso (n : ℤ)).app m ≪≫
    (shiftFunctor _ (n : ℤ)).mapIso e ≪≫ shiftedCoefficientIso K.shifted O ≪≫
      (j.commShiftIso (d : ℤ)).symm.app z)


/-- Unit from cohomology of an ordinary section complex into derived sections. -/
def sectionHomologyUnit {V W : Type*} [Category* V] [Abelian V] [EnoughInjectives V]
    [Category* W] [Abelian W] (F : V ⥤ W) [F.Additive] (K : CochainComplex.Plus V) (r : ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology r ⟶
      (DerivedCategory.Plus.homologyFunctor W r).obj (F.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj K)) :=
  (DerivedCategory.homologyFunctorFactors W r).inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K.obj) ≫
    (DerivedCategory.Plus.homologyFunctor W r).map (F.rightDerivedFunctorPlusUnit.app K)


/-- The scalar cohomology class obtained from the actual signed section model. -/
def schemeClass {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of k))
    (D : DerivedModel H S) (B : BoundedComplex X) (J : InjectiveComplex X) (s : ℤ) :
    (baseScalars q ⊤).obj (((moduleSections (⊤ : X.Opens)).obj (homModel S B J).obj).homology s) ⟶
      (HScalar (CommRingCat.of k) s).obj ((baseSections q).obj (rHomModel D B J)) :=
  let K := homModel S B J
  let R := baseScalars q (⊤ : X.Opens)
  letI : R.Additive := by unfold R baseScalars; infer_instance
  letI : PreservesFiniteLimits R := by unfold R baseScalars; infer_instance
  letI : PreservesFiniteColimits R := by unfold R baseScalars; infer_instance
  let V := (moduleSections (⊤ : X.Opens)).obj K.obj
  (V.sc s).mapHomologyIso R |>.inv ≫
    sectionHomologyUnit (globalSections q) K s ≫
    (HScalar (CommRingCat.of k) s).map ((baseSections q).map ((D.model X).inv.app (op B, J)))

/-- On the scheme, the class carried by the regular comparison is the
normalized Čech morphism into the canonical coefficient. -/
def schemeCechComparisonType : Prop :=
  ∀ {k : Type u} [Field k] {Z P : Scheme.{u}} {i : Z ⟶ P} {p : P ⟶ Spec (CommRingCat.of k)}
    {A : ClosedAdjunction i} {H : InternalMaps.{u}} {F : ClosedHom A H}
    {S : SignedModel H} {D : DerivedModel H S} {C : SectionsComparison D}
    {I : InjectiveComplex P} {L : InjectiveAdjunction A I} {G : HomAdjunction F C L}
    {n d : ℕ} (K : DualizingComparison (p := p) F G n d)
    (E : Z.Modules) (hE : IsFiniteLocallyFree E)
    {J₀ : Type u} [LinearOrder J₀] {U : J₀ → Z.Opens}
    {eČ : CohomologyComparison (i ≫ p) U} {hW : (ωZ i p d).IsQuasicoherent}
    (T : EvaluationPairing (i ≫ p) U eČ E (ωZ i p d) hW)
    (r : ℤ) (b : ℕ) (hb : (d : ℤ) + r = (b : ℤ))
    (y : (baseCohomologyValue (i ≫ p) ⊤ b).obj (tensor (dual E) (ωZ i p d))),
    let W := ωZ i p d
    let N := tensor (dual E) W
    let J := asInjective L
    let B := (singleBounded Z 0).obj E
    let m := rHomModel D B J
    let s := (n : ℤ) + r
    let Z₁ := baseSections (i ≫ p)
    let H₀ := HScalar (CommRingCat.of k) 0
    let σ := schemeComparison K E hE
    let β := T.beta b ((eČ _ T.hD b).hom
      ((baseCohomologyValue (i ≫ p) ⊤ b).map T.dualTensor.hom y))
    ∀ t : ((moduleSections (⊤ : Z.Opens)).obj (homModel S B J).obj).homology s,
      H₀.shiftMap (show ShiftedHom ((Z₁.obj m)⟦(n : ℤ)⟧) (Z₁.obj ((stalk Z).obj N)) (d : ℤ) from
        (Z₁.commShiftIso (n : ℤ)).inv.app m ≫
          (show ShiftedHom (m⟦(n : ℤ)⟧) ((stalk Z).obj N) (d : ℤ) from σ.hom).map Z₁)
        r (b : ℤ) hb
        ((H₀.shiftIso (n : ℤ) r s rfl).inv.app (Z₁.obj m)
          (schemeClass (i ≫ p) D B J s t)) =
        (sectionCohomology (i ≫ p) b).inv.app N y →
      C.comparison ⊤ ((boundedQ Z).obj B) ((injectiveQ Z).obj J) s
        (modelSectionMap D ⊤ B J s t) =
        restrictMorph ⊤ s (β ≫ (shiftFunctorAdd' _ (d : ℤ) r (b : ℤ) hb).hom.app _ ≫
          (shiftFunctor _ r).map K.shifted.inv ≫ (shiftFunctorAdd _ (n : ℤ) r).inv.app _ ≫
          (shiftFunctor _ s).map (injectiveQIso J).inv)

end Specs.SchemeFoundations.RegularEmbeddingSchemeCechClass
