import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse

/-! Localization of the distance from a geodesic chord to a quasigeodesic in D01.02. -/

open Set unitInterval

namespace Geo05.HMorseLocalizationSpec

universe u

/-- The greatest distance to the image is attained on the chord. Above the
threshold (2δ+1), the dyadic depth gives an upper bound on this distance. -/
def morseLocalization : Prop :=
  ∀ {X : Type u} [MetricSpace X] {δ L ε a b : ℝ},
    SegmentSpec.Geodesic X → HSlimSpec.UniformlySlim X δ →
    ∀ (hab : a ≤ b) (q : Icc a b → X),
      Specs.Geo05.IsQuasiIsometricEmbeddingWith L ε q →
      ∀ (γ : SegmentSpec.GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩)),
        ∃ D : ℝ,
          IsGreatest (range (fun v : I => Metric.infDist (γ.val v) (range q))) D ∧
          (2 * δ + 1 < D → ∀ k : ℕ,
            L * (6 * D + 2 + ε) ≤ (2 : ℝ) ^ k →
            D ≤ L + ε + ((k : ℝ) + 2) * δ)

end Geo05.HMorseLocalizationSpec
