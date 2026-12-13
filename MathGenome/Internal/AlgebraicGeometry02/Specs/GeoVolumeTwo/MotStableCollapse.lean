import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOT03
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactSmash
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverseSmallExtensions
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotRotation

open AlgebraicGeometry CategoryTheory
open scoped Simplicial AlgebraicGeometry
universe u
namespace GeoVolumeTwo.MotStableCollapse
open Mot Mot.CompactSmash

def Expected.collapse : Prop :=
  ∀ {k : Type u} [Field k] {M : Motivic.Model k} (p : Pointed.Construction M)
    (d : MOT03.Coordinates k) (a : d.T ⟶ d.W) (T G : Vertex (category p)),
    MOT03.Cofiber M d →
    MotSite.arrow a ≫ MotSite.arrow d.puncture ≫ d.affine.hom =
      AffineSpace.homOfVector (MotSite.obj d.T).hom (fun _ : PUnit.{u+1} => 1) →
    Cofiber ((generators p).app _ (nerve.edgeMk d.infinity).edge) T →
    Cofiber ((generators p).app _ (nerve.edgeMk a).edge) G →
    (∃ q : d.U ⟶ d.T, Motivic.Line (nerve.edgeMk q).edge) →
    ∀ z, Rotation.Zero z → ∀ R, Rotation.Suspension z R → Inverse.Same (R.app _ G) T

end GeoVolumeTwo.MotStableCollapse
