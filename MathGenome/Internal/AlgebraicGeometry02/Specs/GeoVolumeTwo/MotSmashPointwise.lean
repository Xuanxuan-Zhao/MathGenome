import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed

universe u
namespace GeoVolumeTwo.MotSmashPointwise
open Mot Motivic Pointed

def Expected.quotient : Prop :=
  ∀ {k : Type u} [Field k] {M : Model k} (p : Construction M)
    (x y : Vertex (Under ((localization M).app _ p.pt))),
    ∃ z, Initial z ∧ Terminal z ∧ QuotientDiagram x y z (p.sm.app _ (x,y))

end GeoVolumeTwo.MotSmashPointwise
