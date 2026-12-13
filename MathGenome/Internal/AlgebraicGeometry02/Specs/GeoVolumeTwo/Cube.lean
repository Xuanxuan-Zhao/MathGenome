import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StructureKunneth
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (unit)
open GeoVolumeTwo GeoVolumeTwo.StructureKunneth
universe u
noncomputable section

namespace GeoVolumeTwo.Cube

def TrivialAlong {Z W : Scheme.{u}} (f : W ⟶ Z) (L : Z.Modules) : Prop :=
  Nonempty ((modulePullback f).obj L ≅ unit W)

end GeoVolumeTwo.Cube

namespace Specs.GeoVolumeTwo.Cube
open _root_.GeoVolumeTwo.Cube

/-- MOD02, first assertion. The first two faces are base changes to T
of the two pointed inclusions into X × Y. -/
def theoremOfCube : Prop :=
  ∀ {k : Type u} [Field k] (X Y T : SchemeOverRing k)
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    [IsProper Y.hom] [GeometricallyIntegral Y.hom]
    [LocallyOfFiniteType T.hom] [QuasiCompact T.hom] [ConnectedSpace T.left]
    (x : point k ⟶ X) (y : point k ⟶ Y) (t : point k ⟶ T)
    (L : LineBundle (pair (pair X Y) T).left),
    TrivialAlong ((baseChange T.hom).map (faceR X Y x)).left L.val →
    TrivialAlong ((baseChange T.hom).map (faceL X Y y)).left L.val →
    TrivialAlong (faceL (pair X Y) T t).left L.val →
    Nonempty (L.val ≅ unit _)

end Specs.GeoVolumeTwo.Cube
