import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter Topology Metric
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GOffsetBodySpec

def offsetBody : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Finite ι] (u : ι → V) (a : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Bornology.IsBounded (rowPolyhedron u a) → (interior (rowPolyhedron u a)).Nonempty →
    (∃ c : ℝ, 0 < c ∧
      (∃ z : V, ‖z‖ = 1 ∧ IsGreatest (Set.range fun i => ⟪u i, z⟫) c) ∧
      (∀ z : V, ‖z‖ = 1 → ∃ i, c ≤ ⟪u i, z⟫) ∧
      ∀ M : ℝ, 0 ≤ M → ∀ b : ι → ℝ, (∀ i, b i ≤ M) →
        rowPolyhedron u b ⊆ closedBall 0 (M / c)) ∧
    (∃ R : ℝ, ∀ᶠ b in 𝓝 a, rowPolyhedron u b ⊆ closedBall 0 R ∧
      (interior (rowPolyhedron u b)).Nonempty) ∧
    Tendsto (fun b => hausdorffDist (rowPolyhedron u b) (rowPolyhedron u a)) (𝓝 a) (𝓝 0)

end A056.Geometry.GOffsetBodySpec
