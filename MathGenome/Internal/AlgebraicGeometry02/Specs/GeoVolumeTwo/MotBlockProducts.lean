import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotBlockRetractions
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotLocal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotKan

open CategoryTheory GeoVolumeTwo.MotYonedaFree
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.Based.Blocks
open Motivic

def Expected.products : Prop :=
  ∀ {k : Type u} [Field k] (M : Model k) (n : ℕ),
    Kan.Trivial ((fullPart (Mapping (Basic n : SSet) (H M))
      (fun v => RightExtension (toBasic n) (Transport.unname v))).ι ≫
      (MonoidalClosed.pre (toBasic n)).app (H M))

end GeoVolumeTwo.Mot.Based.Blocks
