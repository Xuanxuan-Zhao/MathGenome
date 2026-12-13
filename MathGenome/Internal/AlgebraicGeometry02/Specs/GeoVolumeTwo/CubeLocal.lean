import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StructureKunneth

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open CategoryTheory.Limits (pullback)
open SchemeFoundations.LineBundleSpecs (unit)
open GeoVolumeTwo.StructureKunneth
universe u

namespace Specs.GeoVolumeTwo.CubeLocal

def liftLocal : Prop :=
  ∀ {k : Type u} [Field k] (X Y T : SchemeOverRing k)
      [IsProper X.hom] [GeometricallyIntegral X.hom]
      [IsProper Y.hom] [GeometricallyIntegral Y.hom]
      [LocallyOfFiniteType T.hom] [QuasiCompact T.hom]
      (x : point k ⟶ X) (y : point k ⟶ Y) (L : LineBundle (pair (pair X Y) T).left),
      Nonempty ((modulePullback ((baseChange T.hom).map (faceR X Y x)).left).obj L.val ≅ unit _) →
      Nonempty ((modulePullback ((baseChange T.hom).map (faceL X Y y)).left).obj L.val ≅ unit _) →
      let p := pullback.snd (pair X Y).hom T.hom
      ∀ b : T.left, Nonempty ((modulePullback (p.fiberι b)).obj L.val ≅ unit _) →
        ∃ U : T.left.Opens, b ∈ U ∧ Nonempty ((modulePullback (p ⁻¹ᵁ U).ι).obj L.val ≅ unit _)

end Specs.GeoVolumeTwo.CubeLocal
