import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSteiner

universe u
namespace A056.Geometry.GValuationLawSpec

/-- Valuation on compact convex sets, including the empty set. -/
def intrinsicVolumeSet_valuation : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {j : ℕ}, j ≤ Module.finrank ℝ V →
    ∀ K L : Set V, IsCompact K → Convex ℝ K → IsCompact L → Convex ℝ L →
    Convex ℝ (K ∪ L) →
    intrinsicVolumeSet j (K ∪ L) + intrinsicVolumeSet j (K ∩ L) =
      intrinsicVolumeSet j K + intrinsicVolumeSet j L

end A056.Geometry.GValuationLawSpec
