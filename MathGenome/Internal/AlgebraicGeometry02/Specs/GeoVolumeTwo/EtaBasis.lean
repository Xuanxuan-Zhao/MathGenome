import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSite
import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

open AlgebraicGeometry CategoryTheory Limits Opposite
universe v u
noncomputable section

namespace GeoVolumeTwo.Etale
def qcqs (X : Scheme.{u}) : ObjectProperty X.Etale :=
  fun U => CompactSpace U.left ∧ QuasiSeparatedSpace U.left

abbrev qcTopology (X : Scheme.{u}) :=
  (qcqs X).ι.inducedTopology X.smallEtaleTopology

abbrev freeAb {X : Scheme.{u}} (U : X.Etale) : AbSheaf X :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free)
end GeoVolumeTwo.Etale

namespace Specs.GeoVolumeTwo.EtaBasis
open _root_.GeoVolumeTwo.Etale

def points : Prop := ∀ (X : Scheme.{u}) (Y : Over X),
  Presheaf.IsSheaf X.smallEtaleTopology ((Scheme.Etale.forget X).op ⋙ yoneda.obj Y)

def affineSmall : Prop := ∀ X : Scheme.{u}, EssentiallySmall.{u} X.AffineEtale

def affineComparison : Prop := ∀ (X : Scheme.{u}) (A : Type v) [Category.{u} A]
    [HasLimitsOfSize.{u,u} A],
  ((Scheme.AffineEtale.Spec X).sheafPushforwardContinuous A
    (Scheme.AffineEtale.topology X) X.smallEtaleTopology).IsEquivalence

def qcComparison : Prop := ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X],
  ∃ _h : (qcqs X).ι.IsCoverDense X.smallEtaleTopology,
    ∀ (A : Type v) [Category.{u} A] [HasLimitsOfSize.{u,u} A],
    ((qcqs X).ι.sheafPushforwardContinuous A (qcTopology X) X.smallEtaleTopology).IsEquivalence

def finiteCovers : Prop := ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (U : (qcqs X).FullSubcategory) (S : Sieve U),
  S ∈ qcTopology X U ↔ ∃ (n : ℕ) (V : Fin n → (qcqs X).FullSubcategory)
    (f : ∀ i, V i ⟶ U), (∀ i, S (f i)) ∧
      ⋃ i, Set.range (f i).hom.left = Set.univ

def qcPullbacks : Prop := ∀ (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X]
    (U V W : (qcqs X).FullSubcategory) (f : U ⟶ W) (g : V ⟶ W),
  qcqs X (pullback f.hom g.hom)

def sheafification : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R],
  HasSheafify X.smallEtaleTopology (Type u) ∧
  HasSheafify X.smallEtaleTopology AddCommGrpCat.{u} ∧
  HasSheafify X.smallEtaleTopology (ModuleCat.{u} R)

def abelianStructure : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R],
  IsGrothendieckAbelian.{u} (AbSheaf X) ∧ EnoughInjectives (AbSheaf X) ∧
  IsGrothendieckAbelian.{u} (ModSheaf X R) ∧ EnoughInjectives (ModSheaf X R)

def evaluationMod : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R] (U : X.Etale),
  Nonempty (coyoneda.obj (op (free R U)) ≅
    (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op U) ⋙ forget (ModuleCat.{u} R) ⋙ uliftFunctor.{u+1})

def evaluationAb : Prop := ∀ (X : Scheme.{u}) (U : X.Etale),
  Nonempty (coyoneda.obj (op (freeAb U)) ≅
    (sheafSections X.smallEtaleTopology AddCommGrpCat.{u}).obj (op U) ⋙ forget AddCommGrpCat.{u} ⋙ uliftFunctor.{u+1})

def generatorsMod : Prop := ∀ (X : Scheme.{u}) (R : Type u) [CommRing R]
    (F G : ModSheaf X R) (f g : F ⟶ G),
  (∀ (U : X.AffineEtale) (a : free R ((Scheme.AffineEtale.Spec X).obj U) ⟶ F),
    a ≫ f = a ≫ g) → f = g

def generatorsAb : Prop := ∀ (X : Scheme.{u}) (F G : AbSheaf X) (f g : F ⟶ G),
  (∀ (U : X.AffineEtale) (a : freeAb ((Scheme.AffineEtale.Spec X).obj U) ⟶ F),
    a ≫ f = a ≫ g) → f = g
end Specs.GeoVolumeTwo.EtaBasis
