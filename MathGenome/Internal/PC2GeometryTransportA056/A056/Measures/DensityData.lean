import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DensityData

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace A056
namespace DensityData

-- Keep downstream statements on the canonical objects in Specs.
abbrev densityRatio := @A056.densityRatio
abbrev density := @A056.density
abbrev hasDensity := @A056.hasDensity
abbrev upperDensity := @A056.upperDensity
abbrev setDensityRatio := @A056.setDensityRatio
abbrev setDensity := @A056.setDensity
abbrev hasSetDensity := @A056.hasSetDensity
abbrev setUpperDensity := @A056.setUpperDensity
abbrev η := @A056.η
abbrev blowUp := @A056.blowUp
abbrev tendstoOnCompactTests := @A056.tendstoOnCompactTests

end DensityData

variable {n m : ℕ} {μ : Measure (E n)} {S : Set (E n)} {x : E n} {θ : ℝ≥0∞}

theorem hasDensity.eq (h : hasDensity m μ x θ) : density m μ x = θ :=
  Filter.Tendsto.limUnder_eq h

theorem hasSetDensity.eq (h : hasSetDensity m S x θ) : setDensity m S x = θ :=
  Filter.Tendsto.limUnder_eq h

theorem setDensityRatio_eq_restrict (m : ℕ) (S : Set (E n)) (x : E n) :
    setDensityRatio m S x = densityRatio m ((H m).restrict S) x := by
  funext r
  rw [setDensityRatio, densityRatio, Measure.restrict_apply Metric.isOpen_ball.measurableSet,
    Set.inter_comm]

end A056
