import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ResidualModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.NonzeroModel
import Batteries.Tactic.OpenPrivate

open Filter LocalUniformity

namespace ComplexShiftLimits.Companion.ResidualModel

open ResidualModelSpec

open private delta_scale_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.NonzeroModel

theorem bounded_at_scale : boundedAtScaleStatement := by
  intro N f α C hα hf hC j
  exact (delta_scale_le (N j) (hf.1 j) α hα (f j)).trans
    (add_le_add_left (hC j) (4 * α))

theorem nonzero_model : nonzeroModelStatement := by
  intro N f α a hα hf X c g ha hc
  obtain ⟨hξ, ht, _, hw, hg, herror⟩ :=
    ShiftLimits.NonzeroModel.nonzero_model N f α a hα hf ha hc
  refine ⟨hξ, ht, fun j ↦ ShiftLimits.NonzeroModelSpec.retained (f j) (X j) (a j).tau,
    ?_, hw, hg, herror⟩
  intro j p hp
  exact ShiftLimits.Phase.ofPrimeValues_apply_prime _ p hp

theorem negligible_model : negligibleModelStatement := by
  intro f X a c g hc ε hε
  have hsmall := Metric.tendsto_nhds.mp hc ε hε
  filter_upwards [hsmall] with j hj n hn
  have hg : ‖g j n‖ ≤ 1 :=
    (OrdinaryV89.ModelDefs.model_one_bounded _ _ _
      (f j).arithmeticSequence_properties.2.1).1 n hn
  calc
    ‖c j * g j n‖ = ‖c j‖ * ‖g j n‖ := norm_mul _ _
    _ ≤ ‖c j‖ := mul_le_of_le_one_right (norm_nonneg _) hg
    _ < ε := by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg (c j))] using hj

end ComplexShiftLimits.Companion.ResidualModel
