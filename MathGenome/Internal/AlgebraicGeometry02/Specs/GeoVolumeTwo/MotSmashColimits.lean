import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotPointedProducts

open CategoryTheory
universe u
namespace Specs.GeoVolumeTwo.MotSmashColimits
open _root_.GeoVolumeTwo.Mot 
open _root_.GeoVolumeTwo.Mot.Motivic

def colimits : Prop :=
  ∀ {k : Type u} [Field k] (_M : Model k) (t : Vertex (P k)), Based.Terminal t →
    HasSmallColimits.{u+1,u} (Based.Under t) ∧
    ∀ (f : Span ⟶ Based.Under t) (c : Vertex (cocones f)), IsColimit f c →
      ∃ d, Diagram.imageCocone (Based.forget t) f c d ∧ IsColimit _ d

end Specs.GeoVolumeTwo.MotSmashColimits
