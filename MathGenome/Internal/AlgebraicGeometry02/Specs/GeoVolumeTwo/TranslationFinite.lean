import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TranslationKernel
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Ample
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.TranslationKernel
open scoped MonObj GrpObj
universe u

namespace Specs.GeoVolumeTwo.TranslationFinite

/-- Applies to the representing kernel and even to any closed subgroup
on which the universal translation class vanishes. Finite flat of finite
presentation is finite locally free, with rank measured on the base. -/
def finiteKernel : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A] (h : IsAbelianVariety A),
    letI := h.1
    letI := QuasiCompact.compactSpace_of_compactSpace A.hom
    ∀ (L : LineBundle A.left), IsAmple L →
      ∀ (K : SchemeOverRing k) [GrpObj K] (i : K ⟶ A), IsClosedImmersion i.left →
        phi A L i = neutral A K →
        IsFinite K.hom ∧ Flat K.hom ∧ LocallyOfFinitePresentation K.hom ∧
          ∃ d : ℕ, 0 < d ∧ ∀ s, K.hom.finrank s = d

end Specs.GeoVolumeTwo.TranslationFinite
