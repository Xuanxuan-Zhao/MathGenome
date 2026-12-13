import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModelDimension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SURA05
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Modification
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PowerSeries

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing
universe u
namespace GeoVolumeTwo

inductive IsSurfaceBase : CommRingCat.{u} → Prop
  | field (k : Type u) [Field k] [IsAlgClosed k] : IsSurfaceBase (surfaceFieldBase k)
  | series (k : Type u) [Field k] [IsAlgClosed k] : IsSurfaceBase (surfaceSeriesBase k)

/-- Allow intermediate affine bases obtained by localization. -/
def SurfacePresentation (X : Scheme.{u}) : Prop :=
  schemeDimension X ≤ 2 ∧ ∃ (R : CommRingCat.{u}), IsSurfaceBase R ∧
    ∃ (A : CommRingCat.{u}) (_ : Algebra R A), Algebra.EssFiniteType R A ∧
      ∃ s : X ⟶ Spec A, LocallyOfFiniteType s

end GeoVolumeTwo

open GeoVolumeTwo
namespace Specs.GeoVolumeTwo.SurfaceModels

def models : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], SurfacePresentation X → HasFiniteSurfaceModels X

def modification : Prop :=
  ∀ {Y X : Scheme.{u}} (f : Y ⟶ X), IsModification f → SurfacePresentation X →
    SurfacePresentation Y ∧ HasFiniteSurfaceModels Y

def localRing : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X], SurfacePresentation X → ∀ x : X,
    SurfacePresentation (Spec (X.presheaf.stalk x)) ∧
    HasFiniteSurfaceModels (Spec (X.presheaf.stalk x))

def affine : Prop :=
  ∀ (R : CommRingCat.{u}), IsSurfaceBase R →
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra R A] [Algebra.EssFiniteType R A],
      ringKrullDim A ≤ 2 → SurfacePresentation (Spec (.of A)) ∧
        HasFiniteSurfaceModels (Spec (.of A))

def localized : Prop :=
  ∀ (R : CommRingCat.{u}), IsSurfaceBase R →
    ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.EssFiniteType R A],
      ringKrullDim A ≤ 2 → ∀ (S : Submonoid A) (B : Type u) [CommRing B] [IsDomain B]
        [Algebra A B] [IsLocalization S B], SurfacePresentation (Spec (.of B)) ∧
          HasFiniteSurfaceModels (Spec (.of B))

def complete : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [IsAlgClosed (ResidueField A)],
    ringKrullDim A = 2 → ringChar (ResidueField A) = ringChar A →
      SurfacePresentation (Spec (.of A)) ∧ HasFiniteSurfaceModels (Spec (.of A))

def algebraic : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (surfaceFieldBase k)) [LocallyOfFiniteType s],
    schemeDimension X ≤ 2 → SurfacePresentation X ∧ HasFiniteSurfaceModels X

def genericSeries : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (surfaceSeriesBase k)) [LocallyOfFiniteType s],
    let Y := Spec (surfaceSeriesBase k)
    letI : IsDomain (MvPowerSeries (Fin 2) k) := NoZeroDivisors.to_isDomain _
    s (genericPoint X) = genericPoint Y →
    letI := (s.stalkMap (genericPoint X)).hom.toAlgebra
    Module.Finite (Y.presheaf.stalk (s (genericPoint X))) X.functionField →
      SurfacePresentation X ∧ HasFiniteSurfaceModels X

end Specs.GeoVolumeTwo.SurfaceModels
