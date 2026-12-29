import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinima

open scoped Pointwise
namespace A056.Geometry.GAttainMinimaSpec

def attainMinima : Prop :=
  ∀ {n : ℕ} (K : ConvexBody (E n)) (L : Submodule ℤ (E n)),
    GLattice.isFull L → -(K : Set (E n)) = (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    (∀ i, 0 < successiveMinimum K L i) ∧ Monotone (successiveMinimum K L) ∧
    ∃ u : Fin n → E n, LinearIndependent ℝ u ∧
      ∀ i, u i ∈ L ∧ u i ∈ successiveMinimum K L i • (K : Set (E n))

def firstMinimum : Prop :=
  ∀ {n : ℕ} [NeZero n] (L : Submodule ℤ (E n)), GLattice.isFull L →
    IsLeast {r : ℝ | ∃ v ∈ L, v ≠ (0 : E n) ∧ ‖v‖ = r} (euclideanMinimum L 0)

end A056.Geometry.GAttainMinimaSpec
