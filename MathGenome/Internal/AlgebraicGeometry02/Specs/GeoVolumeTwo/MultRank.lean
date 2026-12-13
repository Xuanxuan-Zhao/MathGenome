import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MultFinite

open AlgebraicGeometry CategoryTheory GeoVolumeTwo
open SchemeFoundations.LineBundleSpecs (unit)
universe u

namespace Specs.GeoVolumeTwo.MultRank

/-- Degree as the constant rank of the direct image of the structure sheaf.
For the finite kernel over Spec k this rank is its length over k. -/
def multiplication : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A],
    IsAbelianVariety A → ∀ g : ℕ, schemeDimension A.left = g → ∀ n : ℕ, 1 ≤ n →
    let f := intMultiplication A n
    let K := groupKernel f
    FiniteNorm.FiniteFree f.left ∧ Surjective f.left ∧
    IsLocallyFreeOfRank ((FiniteNorm.push f.left).obj (unit A.left)) (n ^ (2 * g)) ∧
    IsFinite K.hom ∧
    IsLocallyFreeOfRank ((FiniteNorm.push K.hom).obj (unit K.left)) (n ^ (2 * g))

end Specs.GeoVolumeTwo.MultRank
