import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.Geo05.MRadialRatio

open Specs.Geo05.MDistortion

/-- The radial test inequality implies comparison of the inner mass and the annular mass. -/
def radialRatioType : Prop :=
  ∀ (K N : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν],
    1 < N → ν (Iio 0) = 0 →
    (∀ t : ℝ, t ∈ Ioo 0 1 → ∀ h : ℝ → ℝ, Measurable h → (∀ v, 0 ≤ h v) →
      (∫⁻ u in {u : ℝ | 0 < u ∧ ENNReal.ofReal u < DValue K N},
        ENNReal.ofReal (h (t * u)) * ENNReal.ofReal (t * wValue K N (t * u) / wValue K N u) ∂ν) ≤
        ∫⁻ v, ENNReal.ofReal (h v) ∂ν) →
    ∀ r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < DValue K N →
      VValue K N r * (ν (Ioo r R)).toReal ≤
        (VValue K N R - VValue K N r) * (ν (Ioo 0 r)).toReal

end Specs.Geo05.MRadialRatio
