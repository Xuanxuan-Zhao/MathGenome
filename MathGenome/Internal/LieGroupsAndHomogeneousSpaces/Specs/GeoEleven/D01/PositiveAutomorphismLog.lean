import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CartanData
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricMatrixExponential

/-! The logarithm of a positive Lie algebra automorphism in GEO-11, D01.09. -/

namespace Specs.GeoEleven.D01.PositiveAutomorphismLog

open CartanData SymmetricMatrixExponential

universe u

/-- With the norm and inner product induced by the given Cartan involution, a
positive self-adjoint Lie algebra automorphism has logarithm `ad X` for a
unique element of the negative eigenspace. -/
def PositiveLogEqAd : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (d : Data L) (P : L ≃ₗ⁅ℝ⁆ L),
    letI := normedAddCommGroup d
    letI := innerProductSpace d
    let A := Module.End.toContinuousLinearMap L P.toLinearEquiv.toLinearMap
    ∀ hP : PositiveDefiniteValue A,
      ∃! X : L, X ∈ pValue L d ∧ (positiveLogValue A hP).toLinearMap = LieAlgebra.ad ℝ L X

end Specs.GeoEleven.D01.PositiveAutomorphismLog
