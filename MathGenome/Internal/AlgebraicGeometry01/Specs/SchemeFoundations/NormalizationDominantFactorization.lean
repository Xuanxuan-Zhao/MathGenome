import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralSchemeNormalization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open AlgebraicGeometry CategoryTheory

namespace Specs.SchemeFoundations.NormalizationDominantFactorization

universe u

/-- The dominant factorization property of the normalization in LOC11. -/
def ExistsUniqueFactorization : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X]
    (s : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (Y : Scheme.{u}) [IsIntegral Y],
    Specs.SchemeFoundations.NormalSchemes.isNormal Y →
    ∀ (f : Y ⟶ X) [IsDominant f],
      ∃! g : Y ⟶ Specs.SchemeFoundations.IntegralSchemeNormalization.normalization X,
        g ≫ Specs.SchemeFoundations.IntegralSchemeNormalization.fromNormalization X = f

end Specs.SchemeFoundations.NormalizationDominantFactorization
