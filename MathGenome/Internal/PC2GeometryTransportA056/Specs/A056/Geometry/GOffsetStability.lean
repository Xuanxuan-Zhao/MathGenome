import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPolyData

open MeasureTheory
open scoped RealInnerProductSpace
universe u
namespace A056.Geometry.GOffsetStabilitySpec

def continuousAt_offsetArea : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {ι : Type} [Finite ι] (u : ι → V) (a : ι → ℝ),
    2 ≤ Module.finrank ℝ V → Function.Injective u → (∀ i, ‖u i‖ = 1) →
    Bornology.IsBounded (rowPolyhedron u a) → (interior (rowPolyhedron u a)).Nonempty →
    ∀ i, ContinuousAt (fun b => volume.real
      {y : (ℝ ∙ u i)ᗮ | (y : V) + b i • u i ∈ rowPolyhedron u b}) a

end A056.Geometry.GOffsetStabilitySpec
