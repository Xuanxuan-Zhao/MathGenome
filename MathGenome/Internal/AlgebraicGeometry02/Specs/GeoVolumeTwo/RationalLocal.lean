import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SurfaceModels

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open GeoVolumeTwo

universe u
namespace GeoVolumeTwo.RationalLocal

def Vanishing (X : Scheme.{u}) : Prop :=
  ∀ (Y : Scheme.{u}) (q : Y ⟶ X), IsNormalModification q →
    IsZero ((higherDirectImage q 1).obj (SheafOfModules.unit.{u} Y.ringCatSheaf))

end GeoVolumeTwo.RationalLocal

namespace Specs.GeoVolumeTwo.RationalLocal
open _root_.GeoVolumeTwo.RationalLocal

def localCriterion : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], isNormal X →
    SurfacePresentation X → Vanishing X →
    ∀ z : X, IsClosed ({z} : Set X) → ringDimension (X.presheaf.stalk z) = 2 →
      HasRationalSurfaceSingularity (X.presheaf.stalk z)

def globalCriterion : Prop :=
  ∀ (X : Scheme.{u}) [IsIntegral X] [IsNoetherian X], isNormal X →
    schemeDimension X = 2 → NormalModificationVanishing X →
    Subsingleton ((cohomology (X := X) ⊤ 2).obj (SheafOfModules.unit.{u} X.ringCatSheaf)) →
    Vanishing X

end Specs.GeoVolumeTwo.RationalLocal
