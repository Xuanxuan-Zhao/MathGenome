import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupUniversalProperty
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Globalization of the regular point blowup calculation in SUR-A02 and SUR05. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Specs.SchemeFoundations.RegularSurfacePointBlowupGlobalization

open BlowupOfIdeal ClosedSubschemes
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

def IsRegularScheme (Y : Scheme.{u}) : Prop :=
  ∀ z : Y, IsRegularLocalRing (Y.presheaf.stalk z)

noncomputable abbrev pointIdeal (Y : Scheme.{u}) (p : Y) : Y.IdealSheafData :=
  (Y.fromSpecResidueField p).ker

def LocalSurfaceStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R],
    ringKrullDim R = 2 →
    let Z := (blowup (Spec (CommRingCat.of R))
      (affineIdeal (CommRingCat.of R) (maximalIdeal R))).left
    IsIntegral Z ∧ IsNoetherian Z ∧ IsRegularScheme Z ∧ topologicalKrullDim Z = 2

def PointBlowupGlobalOfLocalStatement : Prop :=
  LocalSurfaceStatement.{u} →
  ∀ (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y], IsRegularScheme Y →
    topologicalKrullDim Y = 2 → ∀ p : Y, IsClosed ({p} : Set Y) →
    ringKrullDim (Y.presheaf.stalk p) = 2 →
    let Z := (blowup Y (pointIdeal Y p)).left
    IsIntegral Z ∧ IsNoetherian Z ∧ IsRegularScheme Z ∧ topologicalKrullDim Z = 2

def HeightOnePointStatement : Prop :=
  ∀ {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y], IsRegularScheme Y →
    ∀ p : Y, IsClosed ({p} : Set Y) →
    ringKrullDim (Y.presheaf.stalk p) = 1 →
    IsEffectiveCartier (pointIdeal Y p) ∧ IsIso (blowup Y (pointIdeal Y p)).hom

end Specs.SchemeFoundations.RegularSurfacePointBlowupGlobalization
