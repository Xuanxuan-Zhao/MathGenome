import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDistortion
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Specs.Geo05.MScaledTest

open Specs.Geo05.MDistortion

def hType : Type := ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ

/-- The scaled test is extended by zero outside its time and radial support. -/
def hValue : hType := fun K N r R t v =>
  if t ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo 0 r ∧ v / t ∈ Ioo r R then
    (v / t ^ 2) * wValue K N (v / t)
  else 0

def h_measurableType : Prop :=
  ∀ K N r R : ℝ, 1 < N →
    Measurable (fun p : ℝ × ℝ => hValue K N r R p.1 p.2)

def h_nonnegType : Prop :=
  ∀ K N r R : ℝ, 0 < r → r < R → ENNReal.ofReal R < DValue K N →
    ∀ t v : ℝ, 0 ≤ hValue K N r R t v

def lintegral_hType : Prop :=
  ∀ K N r R : ℝ, 1 < N → 0 < r → r < R → ENNReal.ofReal R < DValue K N →
    ∀ v : ℝ,
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (hValue K N r R t v)) =
        if v ∈ Ioo 0 r then ENNReal.ofReal (VValue K N R - VValue K N r) else 0

def lintegral_h_scaledType : Prop :=
  ∀ K N r R : ℝ, 1 < N → 0 < r → r < R → ENNReal.ofReal R < DValue K N →
    ∀ u : ℝ, 0 < u → ENNReal.ofReal u < DValue K N →
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (hValue K N r R t (t * u)) *
        ENNReal.ofReal (t * wValue K N (t * u) / wValue K N u)) =
        if u ∈ Ioo r R then ENNReal.ofReal (VValue K N r) else 0

end Specs.Geo05.MScaledTest
