import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SeparatedCohomologyLocalization
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory Opposite
open Specs.SchemeFoundations.SeparatedCohomologyLocalization

universe u
namespace Specs.GeoVolumeTwo.ProperCoh
open _root_.GeoVolumeTwo

def coherentHigherDirectImage : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsLocallyNoetherian S]
    (F : X.Modules), IsCoherent F → ∀ q : ℕ, IsCoherent ((higherDirectImage f q).obj F)

def affineFiniteness : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (F : X.Modules), IsCoherent F → ∀ q : ℕ,
      Module.Finite A ((baseCohomology f ⊤ q).obj F) ∧
      Nonempty ((associatedSheaf A).obj ((baseCohomology f ⊤ q).obj F) ≅
        (higherDirectImage f q).obj F)

/-- The cohomology presheaf has global value H^q(X,F) over A, and its
restriction from the whole base to each D(a) localizes this module at a. -/
def localization : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (F : X.Modules), IsCoherent F → ∀ q : ℕ,
      let P := basePresheaf (localCohomology f F q)
      Nonempty (P.obj (op ⊤) ≅ (baseCohomology f ⊤ q).obj F) ∧
      ∀ a : A, IsLocalizedModule.Away a (P.map (PrimeSpectrum.basicOpen a).leTop.op).hom

end Specs.GeoVolumeTwo.ProperCoh
