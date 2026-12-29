import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuantile

open MeasureTheory Set

noncomputable section

namespace A056.Transport

namespace OTQuantile

def cdf := A056.Transport.cdf
def quantile := A056.Transport.quantile
def uniform01 := A056.Transport.uniform01
def intervalLaw {a b : ℝ} (μ : Measure (Icc a b)) : Measure ℝ :=
  A056.Transport.intervalLaw μ

end OTQuantile

theorem uniform01_probability : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01, Real.volume_Ioo]

theorem cdf_intervalLaw {a b : ℝ} (μ : Measure (Icc a b)) (x : ℝ) :
    cdf (intervalLaw μ) x = μ.real {y | (y : ℝ) ≤ x} := by
  unfold cdf intervalLaw Measure.real
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]
  rfl

end A056.Transport
