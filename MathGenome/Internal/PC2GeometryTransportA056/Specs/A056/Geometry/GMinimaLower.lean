import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinima

open scoped Pointwise ENNReal
namespace A056.Geometry.GMinimaLowerSpec
open GLattice

def minimaLower : Prop :=
  ∀ {n : ℕ} (K : ConvexBody (E n)) (B : E n ≃ₗ[ℝ] E n),
    -(K : Set (E n)) = (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    ENNReal.ofReal ((2 : ℝ)^n / n.factorial) * covolume B ≤
      euclideanVolume n (K : Set (E n)) *
        ENNReal.ofReal (∏ i, successiveMinimum K (lattice B) i)

end A056.Geometry.GMinimaLowerSpec
