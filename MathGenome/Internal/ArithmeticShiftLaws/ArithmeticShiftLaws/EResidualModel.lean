import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EResidualModel
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ResidualModel
import Batteries.Tactic.OpenPrivate

open Filter

namespace ArithmeticShiftLaws.EResidualModel

open EResidualModelSpec
open ComplexShiftLimits.Companion

open private delta_scale_le from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.NonzeroModel

theorem bounded_at_scale : boundedAtScaleStatement := by
  intro N f α C hα hN hbound j
  exact (delta_scale_le (N j) (hN.1 j) α hα (f j)).trans
    (add_le_add_left (hbound j) (4 * α))

theorem nonzero_model : nonzeroModelStatement := by
  intro select hselect N f α hα hN hprime hbound X a c g hc
  have hrows : ShiftLimits.Phase.RowConditions N f :=
    ⟨hN.1, hN.2, hprime, hbound⟩
  have hX : Tendsto (fun j => (X j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <| tendsto_nat_floor_atTop.comp <|
      (tendsto_const_mul_atTop_of_pos hα).mpr (tendsto_natCast_atTop_atTop.comp hN.2)
  have hchoice : ∀ᶠ j in atTop,
      LocalUniformity.ModelSpec.IsChoice (f j).toArithmeticSequence (X j : ℝ) (a j) :=
    (hX.eventually_ge_atTop (Real.exp 1)).mono (fun j hj => hselect (f j) (X j : ℝ) hj)
  exact ResidualModel.nonzero_model N f α a hα hrows hchoice hc

theorem negligible_model : negligibleModelStatement := by
  intro select f X a c g hc
  exact ResidualModel.negligible_model f X a hc

end ArithmeticShiftLaws.EResidualModel
