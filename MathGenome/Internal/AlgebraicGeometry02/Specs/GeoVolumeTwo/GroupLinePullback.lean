import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.GroupLinePullback

/-- The principal open D(f) is Spec of the localization at f. -/
def fromBase : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (G : SchemeOverRing k)
    [GrpObj G] [Smooth G.hom] [IsProper G.hom] [ConnectedSpace G.left]
    (r : ℕ), 0 < r → schemeDimension G.left = r →
    ∀ (f : MvPolynomial (Fin r) k), f ≠ 0 →
    let v := Spec.map (CommRingCat.ofHom (algebraMap k (Localization.Away f)))
    ∀ M : LineBundle (pullback G.hom v), ∃ L : LineBundle G.left,
      Nonempty ((modulePullback (pullback.fst G.hom v)).obj L.val ≅ M.val)

end Specs.GeoVolumeTwo.GroupLinePullback
