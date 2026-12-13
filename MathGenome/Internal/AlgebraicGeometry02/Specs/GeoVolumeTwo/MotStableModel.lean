import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT03

universe u
namespace GeoVolumeTwo.MotStableModel
open Mot.Motivic MOT03

def Expected.transfer : Prop :=
  ∀ {k : Type u} [Field k] (A M : Model k) (d : Coordinates k),
    Nisnevich A → Cofiber A d → Nisnevich M ∧ Cofiber M d

end GeoVolumeTwo.MotStableModel
