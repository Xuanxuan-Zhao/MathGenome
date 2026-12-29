import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBodies

open MeasureTheory
universe u
namespace A056.Geometry.GVolumeInteriorSpec

def volume_pos_iff_interior_nonempty : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : Set V), IsCompact K → Convex ℝ K →
    (0 < volume K ↔ (interior K).Nonempty)

def interior_nonempty_iff_affineSpan_top : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : Set V), IsCompact K → Convex ℝ K →
    ((interior K).Nonempty ↔ affineSpan ℝ K = ⊤)

def volume_frontier_eq_zero : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : Set V), IsCompact K → Convex ℝ K →
    volume (frontier K) = 0

def volume_lt_of_ssubset : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (K : Set V), IsCompact K → Convex ℝ K →
    ∀ (L : Set V), IsCompact L → Convex ℝ L →
      K ⊂ L → (interior L).Nonempty → volume K < volume L

end A056.Geometry.GVolumeInteriorSpec
