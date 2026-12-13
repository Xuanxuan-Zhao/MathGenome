import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaComponentField

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

namespace GeoVolumeTwo

/-- Union in X of the connected components of the fibres containing the section. -/
def sectionComponents {X S : Scheme.{u}} (f : X ⟶ S) (s : S ⟶ X) : Set X :=
  {x | x ∈ connectedComponentIn (f ⁻¹' {f x}) (s (f x))}

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.EtaSectionComponents
open _root_.GeoVolumeTwo

/-- ETA-A11. Formation commutes with arbitrary change of base, expressed
using any pullback square and the induced section. -/
def components : Prop :=
  ∀ {X S : Scheme.{u}} [IsAffine X] [IsAffine S] (f : X ⟶ S) [Smooth f]
    (s : S ⟶ X), s ≫ f = 𝟙 S →
    ∃ U : X.Opens, (U : Set X) = sectionComponents f s ∧
      GeometricallyConnected (U.ι ≫ f) ∧
      ∀ {Y T : Scheme.{u}} (p : Y ⟶ X) (q : Y ⟶ T) (g : T ⟶ S),
        IsPullback p q f g → ∀ t : T ⟶ Y, t ≫ q = 𝟙 T → t ≫ p = g ≫ s →
          p ⁻¹' (U : Set X) = sectionComponents q t

end Specs.GeoVolumeTwo.EtaSectionComponents
