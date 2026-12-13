import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EllipticData
open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Elliptic
universe u
namespace Specs.GeoVolumeTwo.GmOpenSections

def localSections : Prop :=
  Smooth G.{u}.hom → IsAffineHom G.{u}.hom →
  ∀ (D : Stacks.Pair G.{u} U) (t : D.T.left), ∃ O : D.T.left.Opens,
    t ∈ O ∧ ∃ s : Over.mk (O.ι ≫ D.T.hom) ⟶ D.P, s ≫ D.π = Over.homMk O.ι rfl

end Specs.GeoVolumeTwo.GmOpenSections
