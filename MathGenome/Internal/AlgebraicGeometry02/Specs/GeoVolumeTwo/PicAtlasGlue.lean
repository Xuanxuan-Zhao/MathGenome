import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicOpen
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RigidPic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo GeoVolumeTwo.Rigid Specs.GeoVolumeTwo.PicOpen
open SchemeFoundations.LineBundles (pullbackLineBundle)
universe u
namespace Specs.GeoVolumeTwo.PicAtlasGlue

def glue : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : SchemeOverRing k}, Hyp X →
    ∀ (e : Over.mk (𝟙 _) ⟶ X) {I : Type u} (L : I → LineBundle X.left),
      (∀ (K : Type u) [Field K] [Algebra k K],
        let B : SchemeOverRing k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
        ∀ M : LineBundle (space X B), ∃ i, Good (product (lineClass e B M)
          (lineClass e B (pullbackLineBundle (pullback.fst X.hom B.hom) (L i))))) →
      ∃ P : SchemeOverRing k, Nonempty (Representation e P)

end Specs.GeoVolumeTwo.PicAtlasGlue
