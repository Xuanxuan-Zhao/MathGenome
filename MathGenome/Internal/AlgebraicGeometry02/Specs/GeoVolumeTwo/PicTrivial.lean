import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PicFunctor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Rigid
open SchemeFoundations.LineBundles
universe u

namespace Specs.GeoVolumeTwo.PicTrivial
set_option backward.isDefEq.respectTransparency false

/-- The closed immersion represents frame-preserving triviality on the full slice.
Monicity gives uniqueness of the displayed lift. -/
def representable : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (T : SchemeOverRing k) (N : Pair (groupUnit A) T),
    ∃ (Z : Scheme.{u}) (i : Z ⟶ T.left), IsClosedImmersion i ∧
      ∀ (U : SchemeOverRing k) (f : U ⟶ T),
        (∃ j : U.left ⟶ Z, j ≫ i = f.left) ↔
          ∃ b : (pullPair f N).line.val ≅ unit (space A U),
            (Scheme.Modules.pullback (mark (groupUnit A) U)).map b.hom ≫
              (pullbackUnitIso (mark (groupUnit A) U)).hom = (pullPair f N).frame.hom

end Specs.GeoVolumeTwo.PicTrivial
