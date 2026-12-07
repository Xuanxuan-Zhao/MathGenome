import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The normalized affine section comparison on the injective unit roof. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open SchemeFoundations.DerivedSchemeSections (sections)
open Specs.SchemeFoundations.DerivedSchemeSections (higherDirectImageValue)
open Specs.SchemeFoundations.HigherImageBaseChangeMap

universe u

namespace Specs.SchemeFoundations.PointwiseAffineUnitRoof

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

variable {A B : CommRingCat.{u}} {X Y : Scheme.{u}}

instance (A : CommRingCat.{u}) : (spectrumSections A).Additive := by
  unfold spectrumSections
  infer_instance

instance (A : CommRingCat.{u}) : PreservesFiniteLimits (spectrumSections A) := by
  unfold spectrumSections
  infer_instance

/-- Sections in structural coordinates are sections of the structural direct image.
The component is the identity on terminal sections with the two scalar actions identified. -/
def structuralSectionsIso (p : X ⟶ Spec A) :
    sectionsFunctor (Over.mk p) ≅ Scheme.Modules.pushforward p ⋙ spectrumSections A := by
  let a := (Scheme.ΓSpecIso A).inv.hom
  let b := p.appTop.hom
  refine NatIso.ofComponents (fun M => ?_) (fun v => ?_)
  · exact ModuleCat.restrictScalarsComp'App a b (b.comp a) rfl
      ((sections (⊤ : X.Opens)).obj M)
  · ext x
    rfl

/-- The affine direct image identifies terminal sections by restriction along the
given ring map. The component acts as the identity on the underlying sections. -/
def spectrumPushforwardSectionsValue (φ : A ⟶ B) :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars.{u} φ.hom := by
  let a := (Scheme.ΓSpecIso A).inv.hom
  let b := (Scheme.ΓSpecIso B).inv.hom
  let f := (Spec.map φ).appTop.hom
  have hn := congrArg (fun v : A ⟶ Γ(Spec B, ⊤) => v.hom)
    (Scheme.ΓSpecIso_inv_naturality φ).symm
  have h : f.comp a = b.comp φ.hom := by
    simpa only [CommRingCat.hom_comp, a, b, f] using hn
  refine NatIso.ofComponents (fun M => ?_) (fun v => ?_)
  · let V := (sections (⊤ : (Spec B).Opens)).obj M
    exact (ModuleCat.restrictScalarsComp a f).symm.app V ≪≫
      ModuleCat.restrictScalarsComp'App φ.hom b (f.comp a) h V
  · ext x
    rfl

/-- The canonical section-class arrow computed on the chosen injective model. -/
def normalizedSectionMap (p : X ⟶ Spec A) {F : X.Modules} (I : Model F) (i : ℕ) :
    (modelCohomology (sectionsFunctor (Over.mk p)) i).obj I.complex.obj ⟶
      (spectrumSections A).obj ((higherDirectImageValue p i).obj F) :=
  let P := Scheme.Modules.pushforward p
  let R := ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom
  let K := (P.mapCochainComplexPlus.obj I.complex).obj
  (homologyFunctor _ (.up ℤ) (i : ℤ)).map
      (((structuralSectionsIso p).hom.mapHomologicalComplex (.up ℤ)).app I.complex.obj) ≫
    ((((sections (⊤ : (Spec A).Opens)).mapHomologicalComplex (.up ℤ)).obj K).sc
      (i : ℤ) |>.mapHomologyIso R).hom ≫
    R.map (sectionClassMap ⊤ K i) ≫ (spectrumSections A).map (modelIso P I i).inv

def normalizedSectionMapIsIsoType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) [IsProper p]
    (F : X.Modules), F.IsQuasicoherent → ∀ (I : Model F) (i : ℕ),
      IsIso (normalizedSectionMap p I i)

def resolutionOnSectionsType : Prop :=
  ∀ {A : CommRingCat.{u}} {X Y : Scheme.{u}} (p : X ⟶ Spec A) (a : Y ⟶ X)
    {F : X.Modules} {I : Model F} {J : Model ((Scheme.Modules.pullback a).obj F)}
    (W : UnitModel a F I J) (i : ℕ),
      IsIso ((modelCohomology (sectionsFunctor (Over.mk p)) i).map W.resolution.hom)

/-- In structural coordinates, the sections of the actual unadjointed map are
computed by the lift and the inverse resolution leg of the same unit roof. -/
def affineUnitRoofType : Prop :=
  ∀ {A B : CommRingCat.{u}} {X Y : Scheme.{u}} (φ : A ⟶ B) {a : Y ⟶ X}
    {p : X ⟶ Spec A} {q : Y ⟶ Spec B} [IsProper p] [IsProper q]
    (h : IsPullback a q p (Spec.map φ)) (F : X.Modules),
    F.IsQuasicoherent → ((Scheme.Modules.pullback a).obj F).IsQuasicoherent →
    ∀ (I : Model F) (J : Model ((Scheme.Modules.pullback a).obj F))
    (W : UnitModel a F I J) (i : ℕ),
    let E := sectionsFunctor (Over.mk p)
    let H := sectionsFunctor (Over.mk q)
    let R := ModuleCat.restrictScalars.{u} φ.hom
    let V := modelCohomology E i
    let D := (H.mapHomologicalComplex (.up ℤ)).obj J.complex.obj
    let e := pushforwardSectionsIso (X := Over.mk p) (Y := Over.mk q) φ.hom a h.w
    let u := (spectrumSections A).map (unadjointed h.w i F) ≫
      (spectrumPushforwardSectionsValue φ).hom.app _
    ∃ (_ : IsIso (V.map W.resolution.hom)),
      ∃ (sI : V.obj I.complex.obj ≅ _) (sJ : D.homology (i : ℤ) ≅ _),
        sI.hom = normalizedSectionMap p I i ∧
        sJ.hom = normalizedSectionMap q J i ∧
        sI.hom ≫ u = V.map W.lift.hom ≫ inv (V.map W.resolution.hom) ≫
          (homologyFunctor _ (.up ℤ) (i : ℤ)).map
            ((e.hom.mapHomologicalComplex (.up ℤ)).app J.complex.obj) ≫
          ((D.sc (i : ℤ)).mapHomologyIso R).hom ≫ R.map sJ.hom

end Specs.SchemeFoundations.PointwiseAffineUnitRoof
