import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.Geo05.MRadialInequality

open Specs.Geo05.MDistortion

/-- Positive radii strictly below the model cutoff. -/
def radialRange (K N : ℝ) : Set ℝ :=
  {r | 0 < r ∧ ENNReal.ofReal r < DValue K N}

/-- The closed-interval inequality for the radial law, including singleton intervals. -/
def IntervalEstimate (ν : Measure ℝ) (K N : ℝ) : Prop :=
  ∀ a b t : ℝ, 0 < a → a ≤ b → ENNReal.ofReal b < DValue K N → 0 < t → t < 1 →
    (⨅ u : Icc a b, tauValue K N t u ^ N) * ν (Icc a b) ≤ ν (Icc (t * a) (t * b))

def singleton_nullType : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (K N : ℝ), 1 < N →
    IntervalEstimate ν K N → ∀ r ∈ radialRange K N, ν {r} = 0

def measure_dilationType : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (K N t : ℝ), 1 < N → 0 < t → t < 1 →
    IntervalEstimate ν K N →
    ∀ E : Set ℝ, MeasurableSet E → E ⊆ radialRange K N →
      (∫⁻ u in E, ENNReal.ofReal (t * wValue K N (t * u) / wValue K N u) ∂ν) ≤
        ν ((fun u => t * u) '' E)

def lintegral_dilationType : Prop :=
  ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (K N t : ℝ), 1 < N → 0 < t → t < 1 →
    IntervalEstimate ν K N →
    ∀ h : ℝ → ℝ≥0∞, Measurable h →
      (∫⁻ u in radialRange K N,
        h (t * u) * ENNReal.ofReal (t * wValue K N (t * u) / wValue K N u) ∂ν) ≤
        ∫⁻ v, h v ∂ν

end Specs.Geo05.MRadialInequality
