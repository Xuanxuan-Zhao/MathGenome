import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim

open Set unitInterval

namespace Geo05.HMorseSpec

universe u

/-- D01.02: one finite Hausdorff bound works for all quasigeodesics and all
choices of joining segment with the specified slimness and distortion constants. -/
def morse_stability : Prop :=
  ∀ δ lam ε : ℝ, 0 ≤ δ → 1 ≤ lam → 0 ≤ ε →
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ {X : Type u} [MetricSpace X], SegmentSpec.Geodesic X →
        HSlimSpec.UniformlySlim X δ →
        ∀ {a b : ℝ} (hab : a ≤ b) (q : Icc a b → X),
          Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε q →
          ∀ γ : SegmentSpec.GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩),
            Metric.hausdorffEDist (range q) (range (fun s : I => γ.val s)) ≤ ENNReal.ofReal M

end Geo05.HMorseSpec
