import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereGeometry

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.Restriction

open Specs.AN06.Fourier (Euclidean Schwartz integralFourier)

/-- Above the Tomas–Stein endpoint there is no finite restriction bound on
Schwartz functions. The exponent `p` can equal infinity. -/
def sphereRestrictionSharpnessType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (p : ℝ≥0∞),
    ENNReal.ofReal (2 * ((n : ℝ) + 1) / ((n : ℝ) + 3)) < p →
    ¬ ∃ C : ℝ≥0, ∀ f : Schwartz n,
      eLpNorm (fun ξ : UnitSphere n => integralFourier (f : Euclidean n → ℂ) ξ.val)
          2 (surfaceMeasure n) ≤
        (C : ℝ≥0∞) * eLpNorm (f : Euclidean n → ℂ) p volume

end Specs.AN06.Restriction
