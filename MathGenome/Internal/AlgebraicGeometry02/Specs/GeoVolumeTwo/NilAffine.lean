import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory
universe u

namespace Specs.GeoVolumeTwo.NilAffine

def affine_iff : Prop :=
  ∀ {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i],
    IsNilpotent i.ker → (IsAffine X ↔ IsAffine Y)

end Specs.GeoVolumeTwo.NilAffine
