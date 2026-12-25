import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits
open JointGeometry.Spectra.Specs

universe u

namespace JointGeometry.StableExact.Biproducts.Specs

open private zeroSpace_isCGWH from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

/-- The convenient sequential spectrum with a single point in every level. -/
def pointSpectrum : ConvenientSpectrum.{u} :=
  ⟨⟨fun _ => zeroSpace, fun _ => BasedMap.const _ _⟩, fun _ => zeroSpace_isCGWH⟩

/-- The strict map that is constant at the target basepoint in every level. -/
def constantConvenientMap (E F : ConvenientSpectrum.{u}) : E ⟶ F :=
  ⟨{
    level := fun n => BasedMap.const (E.obj.stage n) (F.obj.stage n)
    commute := by
      intro n t x
      change (F.obj.stage (n + 1)).point =
        F.obj.structureMap n (suspMk _ t (F.obj.stage n).point)
      rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
  }⟩

namespace Expected

def constantConvenientMap_type :=
  ∀ E F : ConvenientSpectrum.{u}, E ⟶ F

def localizedPointIsZero : Prop :=
  IsZero (stableLocalization.obj pointSpectrum.{u})

/-- The zero morphisms used in the bicone equations are explicit.
The localized point supplies such an instance via `IsZero.hasZeroMorphisms`. -/
def stableHasFiniteBiproducts : Prop :=
  ∀ z : HasZeroMorphisms (stableCategory.{u}),
    @HasFiniteBiproducts (stableCategory.{u}) _ z

def localizationMap_constant : Prop :=
  ∀ [HasZeroMorphisms (stableCategory.{u})] (E F : ConvenientSpectrum.{u}),
    stableLocalization.map (constantConvenientMap E F) = 0

end Expected
end JointGeometry.StableExact.Biproducts.Specs
