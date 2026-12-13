import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointed

open CategoryTheory SSet.HomotopyCategory
universe u
namespace GeoVolumeTwo.Mot.SmashTerminal.Expected
open Motivic

def represented : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (p : Pointed.Construction M),
    ∃ b : Vertex (B k), Nonempty (mk ((M.j ≫ localization M).app _ b) ≅
      mk ((localization M).app _ p.pt))

end GeoVolumeTwo.Mot.SmashTerminal.Expected
