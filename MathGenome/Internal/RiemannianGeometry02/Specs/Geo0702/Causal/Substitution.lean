import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set
open scoped ENNReal

namespace Geo0702.Causal.Substitution.Specs

/-- A nondecreasing absolutely continuous function sends derivative-weighted
Lebesgue measure on each closed subinterval to Lebesgue measure on its image. -/
def mapDerivMeasure : Prop :=
  ∀ (s : ℝ → ℝ) (a b u v : ℝ),
    a ≤ u → u ≤ v → v ≤ b →
    AbsolutelyContinuousOnInterval s a b → MonotoneOn s (Icc a b) →
    Measure.map s ((volume.restrict (Icc u v)).withDensity
      (fun t ↦ ENNReal.ofReal (deriv s t))) =
    volume.restrict (Icc (s u) (s v))

/-- Substitution for nonnegative Borel integrands, including infinite integrals. -/
def lintegralCompMulDeriv : Prop :=
  ∀ (s : ℝ → ℝ) (a b u v : ℝ),
    a ≤ u → u ≤ v → v ≤ b →
    AbsolutelyContinuousOnInterval s a b → MonotoneOn s (Icc a b) →
    ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      (∫⁻ t in Icc u v, F (s t) * ENNReal.ofReal (deriv s t)) =
      ∫⁻ y in Icc (s u) (s v), F y

/-- Lebesgue-null sets have derivative-weighted null preimages on each subinterval. -/
def weightedNullPreimage : Prop :=
  ∀ (s : ℝ → ℝ) (a b u v : ℝ),
    a ≤ u → u ≤ v → v ≤ b →
    AbsolutelyContinuousOnInterval s a b → MonotoneOn s (Icc a b) →
    ∀ (N : Set ℝ), volume N = 0 →
      ((volume.restrict (Icc u v)).withDensity
        (fun t ↦ ENNReal.ofReal (deriv s t))) (s ⁻¹' N) = 0

end Geo0702.Causal.Substitution.Specs
