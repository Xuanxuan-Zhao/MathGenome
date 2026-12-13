import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA11

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Etale
universe u
namespace Specs.GeoVolumeTwo.ETAA12
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

/-- Sections after pullback, simultaneously on every étale object of the base. -/
def splitUnit : Prop :=
  ∀ {c : continuousChange.{u}} (a : Adjoints (Type u) c)
    {U V : Scheme.{u}} (p : U ⟶ V) [GeometricallyConnected p]
    (s : V ⟶ U), s ≫ p = 𝟙 V → ∀ F : SetSheaf V, IsIso ((a p).unit.app F)

/-- Degree-zero smooth base change for sheaves of sets. -/
def comparison : Prop :=
  ∀ {c : continuousChange.{u}} (a : Adjoints (Type u) c)
    {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [Smooth g] (h : IsPullback p q f g)
    (F : SetSheaf X), IsIso ((baseChange (c := c) a h.w).app F)

end Specs.GeoVolumeTwo.ETAA12
