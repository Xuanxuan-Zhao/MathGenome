import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinima

open scoped Pointwise ENNReal
namespace A056.Geometry.C05_04Spec
open GLattice

def minkowskiSecond : Prop :=
  ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)) (B : E n ≃ₗ[ℝ] E n),
    -(K : Set (E n)) = (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    let m := successiveMinimum K (lattice B)
    (∀ i, 0 < m i) ∧ Monotone m ∧
    (∃ u : Fin n → E n, LinearIndependent ℝ u ∧
      ∀ i, u i ∈ lattice B ∧ u i ∈ m i • (K : Set (E n))) ∧
    ENNReal.ofReal ((2 : ℝ)^n / n.factorial) * covolume B ≤
      euclideanVolume n (K : Set (E n)) * ENNReal.ofReal (∏ i, m i) ∧
    euclideanVolume n (K : Set (E n)) * ENNReal.ofReal (∏ i, m i) ≤
      2^n * covolume B

end A056.Geometry.C05_04Spec
