import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInversion

open CategoryTheory
universe u
namespace GeoVolumeTwo.Mot.StableLimits.Expected

def presentationLimits : Prop :=
  ∀ {C D : Extension.SM.{u}} {x : Vertex (Extension.base C)}
    {j : Vertex (Extension.strong C D)}, Inversion.Presentation C D x j →
    ∀ J : SSet.{u+1}, Finite J.N → ∀ f : J ⟶ Extension.base D, ∃ c, IsLimit f c

end GeoVolumeTwo.Mot.StableLimits.Expected
