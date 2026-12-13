import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatLift
import Mathlib.FieldTheory.IsSepClosed

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open GeoVolumeTwo.EtaFlatLift GeoVolumeTwo.EtaBundleMatrix GeoVolumeTwo.EtaTorsor
universe u

namespace Specs.GeoVolumeTwo.ETAA09

def liftTorsor : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A] [IsSepClosed (ResidueField A)]
    (Y : Over (line (CommRingCat.of A)).left),
    IsFinite Y.hom → LocallyOfFinitePresentation Y.hom →
    ∀ (M : Type u) [Group M] [Finite M]
      (T : (pullback (Y.hom ≫ (line (CommRingCat.of A)).hom)
        (Spec.map (CommRingCat.ofHom (residue A)))).Etale)
      (a : M → (T ⟶ T)), SchemeTorsor T a → Lifts (closedMap A Y) T a

end Specs.GeoVolumeTwo.ETAA09
