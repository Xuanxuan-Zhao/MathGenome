import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Comma.Over.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace Specs.GeoVolumeTwo.EtaIntegralLimits

def integralModel : Prop :=
  ∀ {X S : Scheme.{u}} [IsNoetherian S] (f : X ⟶ S) [IsIntegralHom f],
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I)
      (D : I ⥤ Over S) (t : Cone D), Nonempty (IsLimit t) ∧
        t.pt = Over.mk f ∧ ∀ i, IsFinite (D.obj i).hom

end Specs.GeoVolumeTwo.EtaIntegralLimits
