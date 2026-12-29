import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Combination

namespace A056.Geometry.GSimplexSharpSpec

/-- A full simplex, with affine coordinates on the entire ambient affine span.
No proper subset of the vertices carries its centroid. -/
def simplexSharp : Prop :=
  ∀ d : ℕ, ∃ b : AffineBasis (Fin (d + 1)) ℝ (E d),
    affineDim (Set.range b) = d ∧
    (∀ x : E d, ∀ w : Fin (d + 1) → ℝ,
      ((∑ i, w i) = 1 ∧ (∑ i, w i • b i) = x) ↔ w = fun i => b.coord i x) ∧
    (∀ x : E d, x ∈ convexHull ℝ (Set.range b) ↔ ∀ i, 0 ≤ b.coord i x) ∧
    (let c := Finset.univ.centroid ℝ b
     (∀ i, b.coord i c = ((d : ℝ) + 1)⁻¹ ∧ 0 < b.coord i c) ∧
     c ∈ convexHull ℝ (Set.range b) ∧
     ∀ S ⊆ Set.range b, c ∈ convexHull ℝ S → S = Set.range b)

end A056.Geometry.GSimplexSharpSpec
