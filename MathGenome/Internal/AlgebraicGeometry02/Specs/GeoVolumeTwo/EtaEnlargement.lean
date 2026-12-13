import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Base
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Separated

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.EtaEnlargement

/-- Closed enlargement in the proof of ETA-A04. Finite type is expressed
as quasi-compact and locally of finite type on both bases. -/
def existsModel : Prop :=
  ∀ (R : Type u) [CommRing R] (X : SchemeOverRing R),
    IsSeparated X.hom → QuasiCompact X.hom → LocallyOfFiniteType X.hom →
    ∃ A : Subalgebra ℤ R, A.FG ∧ ∃ Y : SchemeOverRing A,
      IsSeparated Y.hom ∧ QuasiCompact Y.hom ∧ LocallyOfFiniteType Y.hom ∧
      ∃ i : X ⟶ (baseChange (Spec.map (CommRingCat.ofHom A.val.toRingHom))).obj Y,
        IsClosedImmersion i.left

end Specs.GeoVolumeTwo.EtaEnlargement
