import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfaceVariation
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GAreaMaximizer

open MeasureTheory
universe u
namespace A056.Geometry.GAreaDiscreteSpec

def areaDiscrete : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Fintype ι] {m : ℕ}
    (u : ι → V) (w : ι → ℝ), Module.finrank ℝ V = m + 1 → 1 ≤ m →
    Function.Injective u → ∀ hu : ∀ i, ‖u i‖ = 1,
    Submodule.span ℝ (Set.range u) = ⊤ → (∀ i, 0 < w i) → ∑ i, w i • u i = 0 →
    let μ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac
      (⟨u i, by simpa [Metric.mem_sphere] using hu i⟩ : Metric.sphere (0 : V) 1)
    (∀ (a : ι → ℝ) (K : ConvexBody V), (∀ i, 0 < a i) → ∑ i, w i * a i = 1 →
      (K : Set V) = rowPolyhedron u a → (0 : V) ∈ interior (K : Set V) →
      (∀ b : ι → ℝ, (∀ i, 0 ≤ b i) → ∑ i, w i * b i = 1 →
        volume (rowPolyhedron u b) ≤ volume (K : Set V)) →
      let c := (Module.finrank ℝ V : ℝ) * volume.real (K : Set V)
      facetNormals K = Set.range u ∧ (∀ i, bodySupport K (u i) = a i) ∧
      (mixedAreaMeasure (fun _ : Fin m => K) : Measure (Metric.sphere (0 : V) 1)) =
        ENNReal.ofReal c • μ ∧
      ∃ t : ℝ, 0 < t ∧ t ^ m * c = 1 ∧ IsPolytope ((t • K : ConvexBody V) : Set V) ∧
        (interior ((t • K : ConvexBody V) : Set V)).Nonempty ∧
        (mixedAreaMeasure (fun _ : Fin m => t • K) : Measure (Metric.sphere (0 : V) 1)) = μ) ∧
    ∃ P : ConvexBody V, IsPolytope (P : Set V) ∧ (interior (P : Set V)).Nonempty ∧
      (mixedAreaMeasure (fun _ : Fin m => P) : Measure (Metric.sphere (0 : V) 1)) = μ

end A056.Geometry.GAreaDiscreteSpec
