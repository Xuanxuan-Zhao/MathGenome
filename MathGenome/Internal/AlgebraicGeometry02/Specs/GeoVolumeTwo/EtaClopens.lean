import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaHenselStages
import Mathlib.Topology.Sets.Closeds

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo.EtaHenselStages
universe u

namespace Specs.GeoVolumeTwo.EtaClopens

/-- Restriction along the projection from the scheme-theoretic closed fibre. -/
def restriction : Prop :=
  ∀ (A : Type u) [CommRing A] [HenselianLocalRing A]
    {Y : Scheme.{u}} (f : Y ⟶ (line A).left) [IsFinite f] [LocallyOfFinitePresentation f],
    Function.Bijective (fun U : TopologicalSpace.Clopens Y =>
      (⟨_, U.isClopen.preimage (pullback.fst (f ≫ (line A).hom) (closed A)).continuous⟩ :
        TopologicalSpace.Clopens (special (D := A) f)))

end Specs.GeoVolumeTwo.EtaClopens
