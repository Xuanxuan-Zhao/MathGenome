import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompact

universe u
namespace GeoVolumeTwo.MotSmashRetraction
open Mot Motivic Pointed CompactGeneration

def Expected.retract : Prop :=
  ∀ {k : Type u} [Field k] {M : Model k} (p : Construction M),
    let t := (localization M).app _ p.pt
    ∀ x : Vertex (Under t), RetractsFrom x (p.sm.app _ (x, p.free.app _ t))

end GeoVolumeTwo.MotSmashRetraction
