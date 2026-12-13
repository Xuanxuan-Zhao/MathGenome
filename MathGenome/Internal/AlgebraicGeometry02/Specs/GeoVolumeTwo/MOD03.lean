import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MultRank
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MOD01

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open SchemeFoundations.LineBundleSpecs (unit)
universe u

namespace Specs.GeoVolumeTwo.MOD03

def multiplication : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
    IsAbelianVariety A → ∀ g : ℕ, schemeDimension A.left = g → ∀ n : ℕ, 1 ≤ n →
    let f := intMultiplication A n
    FiniteNorm.FiniteFree f.left ∧ Surjective f.left ∧
    IsLocallyFreeOfRank ((FiniteNorm.push f.left).obj (unit A.left)) (n ^ (2 * g)) ∧
    (Etale f.left ↔ g = 0 ∨ IsUnit (n : k))

end Specs.GeoVolumeTwo.MOD03
