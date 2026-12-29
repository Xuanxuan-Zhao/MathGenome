import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open MeasureTheory
universe u
namespace A056.Geometry.C04_03Spec

def continuous_body_volume : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V],
    Continuous (fun K : ConvexBody V => volume (K : Set V))

def body_volume_lt : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K L : ConvexBody V),
    K ≤ L → (interior (L : Set V)).Nonempty → K ≠ L → volume (K : Set V) < volume (L : Set V)

end A056.Geometry.C04_03Spec
