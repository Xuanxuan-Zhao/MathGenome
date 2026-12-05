import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.SphereGeometry

open MeasureTheory
open scoped ENNReal

namespace Specs.AN06.Restriction.SphereBound

open Specs.AN06.Fourier

/-- The bounded range of spherical Fourier restriction on Schwartz functions. -/
def restrictionBoundType : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ p : ℝ≥0∞,
    1 ≤ p → p ≤ ENNReal.ofReal (2 * ((n : ℝ) + 1) / ((n : ℝ) + 3)) →
    ∃ C : ℝ, 0 < C ∧ ∀ F : Schwartz n,
      MemLp (fun ω : UnitSphere n => integralFourier F ω.val) 2 (surfaceMeasure n) ∧
      (eLpNorm (fun ω : UnitSphere n => integralFourier F ω.val) 2
          (surfaceMeasure n)).toReal ≤ C * (eLpNorm F p volume).toReal

end Specs.AN06.Restriction.SphereBound
