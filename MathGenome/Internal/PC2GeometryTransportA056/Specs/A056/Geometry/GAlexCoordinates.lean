import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GFanMultilinear

namespace A056.Geometry.GAlexCoordinatesSpec
open FanVolume

def inequality : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {m : ℕ}, Module.finrank ℝ V = m+2 →
    ∀ K : ConvexBody V, IsSimplePolytope (K : Set V) →
    ∀ B : Form K (m+2), Agrees K B →
    ∀ c : Fin m → Coord K, (∀ j, c j ∈ actualSupportVectors K) →
    ∀ x y : Coord K, y ∈ actualSupportVectors K →
      let b := fun u v : Coord K => B (Fin.cons u (Fin.cons v c))
      b x x * b y y ≤ b x y ^ 2

end A056.Geometry.GAlexCoordinatesSpec
