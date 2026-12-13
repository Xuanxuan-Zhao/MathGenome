import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteNorm

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.MultFinite

/-- The finite locally free surjection in MOD03, including inseparable cases. -/
def multiplication : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
    IsAbelianVariety A → ∀ n : ℕ, 1 ≤ n →
    FiniteNorm.FiniteFree (intMultiplication A n).left ∧
    Surjective (intMultiplication A n).left

end Specs.GeoVolumeTwo.MultFinite
