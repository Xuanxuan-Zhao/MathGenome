import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open MeasureTheory
open scoped ENNReal RealInnerProductSpace
universe u
namespace A056.Geometry.GAreaMaximizerSpec

def areaMaximizer : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] (u : ι → V) (w : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Submodule.span ℝ (Set.range u) = ⊤ → (∀ i, 0 < w i) → ∑ i, w i • u i = 0 →
    ∃ (a : ι → ℝ) (K : ConvexBody V), (∀ i, 0 < a i) ∧ ∑ i, w i * a i = 1 ∧
      (K : Set V) = rowPolyhedron u a ∧ (0 : V) ∈ interior (K : Set V) ∧
      (∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → ∑ i, w i * b i = 1 →
        volume (rowPolyhedron u b) ≤ volume (K : Set V)) ∧
      κ (Module.finrank ℝ V) / (ENNReal.ofReal (∑ i, w i)) ^ Module.finrank ℝ V ≤
        volume (K : Set V) ∧ ∑ i, w i * bodySupport K (u i) ≤ 1

end A056.Geometry.GAreaMaximizerSpec
