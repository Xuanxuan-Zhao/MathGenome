import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PhaseModelBridge
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Separation
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.RoughSeparation

open Filter LocalUniformity

namespace ComplexShiftLimits.Companion.RoughSeparation

open RoughSeparationSpec

theorem lowerBound : lowerBoundStatement := by
  obtain ⟨γ, hγ, _, hsep⟩ := OrdinaryV89.Separation.separation
  refine ⟨2 * (20 * γ), by positivity, ?_⟩
  have hlarge : ∀ᶠ X : ℝ in atTop, ModelSpec.LargeScale X :=
    eventually_ge_atTop (Real.exp 1)
  filter_upwards [hsep, hlarge] with X hX hscale a b ha hb hdiff
  have hbound := (hX a b ha hb).1 hdiff
  rw [PhaseModelBridge.roughPairDistance_eq_two_mul X a b hscale ha hb, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

theorem separation : separationStatement := by
  intro B
  obtain ⟨c, hc, hbound⟩ := lowerBound
  have hlog : Tendsto AnalyticDataSpec.logLog atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hbound, (hlog.const_mul_atTop hc).eventually_ge_atTop B]
    with X hX hB a b ha hb hdiff
  exact hB.trans (hX a b ha hb hdiff)

end ComplexShiftLimits.Companion.RoughSeparation
