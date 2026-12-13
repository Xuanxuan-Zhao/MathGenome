import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ModuleData
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.LineBundleSpecs (unit IsLineBundle)
universe u

namespace Specs.GeoVolumeTwo.ProperConstants

/-- The canonical map of presheaves of rings underlying the structure sheaf map. -/
def universal : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsProper f] [GeometricallyIntegral f] {T : Scheme.{u}} (g : T ⟶ Spec (CommRingCat.of k)),
    IsIso (pullback.snd f g).c

/-- Global sections of L and its dual expressed as O-linear maps O → L and L → O. -/
def triviality : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsProper f] [GeometricallyIntegral f] (L : X.Modules), IsLineBundle L →
    (Nonempty (L ≅ unit X) ↔ Nontrivial (unit X ⟶ L) ∧ Nontrivial (L ⟶ unit X))

end Specs.GeoVolumeTwo.ProperConstants
