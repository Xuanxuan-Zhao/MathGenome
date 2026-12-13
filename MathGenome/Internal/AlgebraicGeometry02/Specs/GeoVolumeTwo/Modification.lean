import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization)
open Specs.SchemeFoundations.NormalSchemes (isNormal)

universe u
noncomputable section

namespace GeoVolumeTwo

/-- The dense-open isomorphism is over X, so it agrees with f on its source. -/
def IsModification {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IsIntegral X ∧ IsIntegral Y ∧ IsProper f ∧ Scheme.BirationalOver f (𝟙 X)

def IsNormalModification {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  IsModification f ∧ isNormal Y

/-- The vanishing property alone, also used for local rings after blowing up. -/
def NormalModificationVanishing (X : Scheme.{u}) : Prop :=
  ∀ (Y : Scheme.{u}) (f : Y ⟶ X), IsNormalModification f →
    Subsingleton ((cohomology (X := Y) ⊤ 1).obj (SheafOfModules.unit.{u} Y.ringCatSheaf))

/-- Rationality in the surface argument does not presuppose a resolution. -/
def HasRationalSurfaceSingularity (A : CommRingCat.{u}) : Prop :=
  IsLocalRing A ∧ IsDomain A ∧ IsIntegrallyClosed A ∧ ringDimension A = 2 ∧
    NormalModificationVanishing (Spec A)

/-- The model hypothesis of SUR-A10, separate from the conditions on X itself. -/
def HasFiniteSurfaceModels (X : Scheme.{u}) : Prop :=
  ∀ (Y : Scheme.{u}) [IsIntegral Y] (f : Y ⟶ X), IsModification f →
    schemeDimension Y ≤ 2 ∧ IsFinite (fromNormalization Y)

variable (k : Type u) [Field k]

abbrev surfaceFieldBase [IsAlgClosed k] : CommRingCat.{u} := CommRingCat.of k

abbrev surfaceSeriesBase [IsAlgClosed k] : CommRingCat.{u} :=
  CommRingCat.of (MvPowerSeries (Fin 2) k)

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.Modification

def morphismPredicateType := ∀ {Y X : Scheme.{u}}, (Y ⟶ X) → Prop
def schemePredicateType := Scheme.{u} → Prop
def ringPredicateType := CommRingCat.{u} → Prop
def surfaceBaseType := ∀ (k : Type u) [Field k] [IsAlgClosed k], CommRingCat.{u}

end Specs.GeoVolumeTwo.Modification
