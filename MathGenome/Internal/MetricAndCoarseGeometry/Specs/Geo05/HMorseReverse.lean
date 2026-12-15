import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set unitInterval

namespace Geo05.MorseReverseSpec

universe u

/-- A one-sided bound from the joining segment to the image of a quasigeodesic
gives a bound in the reverse direction, with actual witnesses on the segment. -/
def morse_reverse : Prop :=
  ∀ {X : Type u} [MetricSpace X] {a b lam ε D₀ : ℝ} (hab : a ≤ b)
    (q : Icc a b → X)
    (γ : SegmentSpec.GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩)),
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε q →
    0 ≤ D₀ →
    (∀ s : I, Metric.infDist (γ.val s) (range q) ≤ D₀) →
    ∀ t : Icc a b, ∃ s : I,
      dist (q t) (γ.val s) ≤ lam ^ 2 * (2 * (D₀ + 1) + ε) + ε + D₀ + 1

end Geo05.MorseReverseSpec
