import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory Set

noncomputable section

namespace A056.Transport

/-- The distribution function for a real probability, using closed lower rays. -/
def cdf (μ : Measure ℝ) (x : ℝ) : ℝ := μ.real (Iic x)

/-- The generalized inverse for probabilities. Only values on (0,1) are prescribed
by the source. The total function permits pushforward from the ambient real line. -/
def quantile (μ : Measure ℝ) (u : ℝ) : ℝ := sInf {x | u ≤ cdf μ x}

/-- Law of the uniform parameter in monotone rearrangement. -/
def uniform01 : Measure ℝ := volume.restrict (Ioo 0 1)

/-- View a law on a closed interval as a real law via inclusion. -/
def intervalLaw {a b : ℝ} (μ : Measure (Icc a b)) : Measure ℝ :=
  μ.map Subtype.val

namespace QuantileSpec

def distributionType := Measure ℝ → ℝ → ℝ
def uniformType := Measure ℝ
def intervalLawType := ∀ {a b : ℝ}, Measure (Icc a b) → Measure ℝ

end QuantileSpec
end A056.Transport
