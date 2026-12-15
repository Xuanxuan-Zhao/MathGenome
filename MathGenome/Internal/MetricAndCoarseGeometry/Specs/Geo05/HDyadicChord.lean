import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim
import Mathlib.Order.Interval.Set.UnorderedInterval

/-! The dyadic chord estimate used for Morse stability. -/

open unitInterval

namespace Geo05.HDyadicChordSpec
universe u

/-- Each point of a chord over a parameter interval of width at most `2 ^ k`
is within `L + ε + k * δ` of a value of the map between the two parameters. -/
def dyadicChord : Prop :=
  ∀ {X : Type u} [MetricSpace X] {δ L ε a b : ℝ},
    SegmentSpec.Geodesic X → HSlimSpec.UniformlySlim X δ → 1 ≤ L → 0 ≤ ε →
    ∀ (q : Set.Icc a b → X),
      (∀ s t : Set.Icc a b, dist (q s) (q t) ≤ L * |(s : ℝ) - (t : ℝ)| + ε) →
      ∀ (k : ℕ) (s t : Set.Icc a b),
        |(s : ℝ) - (t : ℝ)| ≤ (2 : ℝ) ^ k →
        ∀ (γ : SegmentSpec.GeodesicSegment (q s) (q t)) (v : I),
          ∃ r : Set.Icc a b, (r : ℝ) ∈ Set.uIcc (s : ℝ) (t : ℝ) ∧
            dist (γ.val v) (q r) ≤ L + ε + (k : ℝ) * δ

end Geo05.HDyadicChordSpec
