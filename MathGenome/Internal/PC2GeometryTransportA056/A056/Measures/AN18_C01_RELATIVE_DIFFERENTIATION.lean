import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C01_RELATIVE_DIFFERENTIATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RelativeMaximal
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenDifferentiation

open MeasureTheory Metric Filter Set
open scoped Topology MeasureTheory ENNReal

namespace A056

/-- Differentiate the restriction to the complement. A Borel subset of the
complement with the same mass locally suffices for the indicator formula. -/
theorem ae_relative_density {d : ℕ} {μ : Measure (E d)} [IsLocallyFiniteMeasure μ]
    {s : Set (E d)} (hs : NullMeasurableSet s μ) :
    ∀ᵐ x ∂μ, x ∈ s →
      Tendsto (fun r => μ (ball x r \ s) / μ (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨t, hst, ht, he⟩ := hs.exists_measurable_superset_ae_eq
  have hr : μ.restrict tᶜ = μ.restrict sᶜ := Measure.restrict_congr_set he.compl
  filter_upwards [ae_tendsto_ball_rnDeriv (μ.restrict tᶜ) μ,
    Measure.rnDeriv_restrict_self μ ht.compl] with x hx hd
  intro hxs
  rw [hd, indicator_of_notMem (notMem_compl_iff.mpr (hst hxs)), hr] at hx
  simpa only [Measure.restrict_apply measurableSet_ball, sdiff_eq] using hx

theorem relativeDifferentiation :
    RelativeMaximalSpec.measurable_relativeMaximal ∧
    RelativeMaximalSpec.relativeMaximal_weak ∧
    OpenDifferentiationSpec.ae_tendsto_ball_rnDeriv ∧
    OpenDifferentiationSpec.ae_tendsto_ball_average_norm_sub ∧
    RelativeDifferentiationSpec.density :=
  ⟨@measurable_relativeMaximal, relativeMaximal_weak, @ae_tendsto_ball_rnDeriv,
    @ae_tendsto_ball_average_norm_sub, @ae_relative_density⟩

end A056
