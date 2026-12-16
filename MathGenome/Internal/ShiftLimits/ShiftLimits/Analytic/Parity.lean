import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Parity
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ParityExample

open Filter
open scoped Topology

namespace ShiftLimits.Analytic.Parity

noncomputable section

abbrev paritySign : ParitySpec.paritySignType := OrdinaryV89.ParityExample.paritySign

abbrev dyadicTwist : ParitySpec.dyadicTwistType := @OrdinaryV89.ParityExample.dyadicTwist

theorem multiplicative : ParitySpec.multiplicativeStatement :=
  OrdinaryV89.ParityExample.multiplicative

theorem eulerFactor : ParitySpec.eulerFactorStatement :=
  OrdinaryV89.ParityExample.eulerFactor

theorem linearCorrelation : ParitySpec.linearCorrelationStatement :=
  OrdinaryV89.ParityExample.linearCorrelation

theorem linearBias : ParitySpec.linearBiasStatement :=
  OrdinaryV89.ParityExample.linearBias

theorem primitiveVanishing : ParitySpec.primitiveVanishingStatement :=
  OrdinaryV89.ParityExample.primitiveVanishing

theorem principalDetection : ParitySpec.principalDetectionStatement :=
  OrdinaryV89.ParityExample.principalDetection

theorem allTwistsFail : ParitySpec.allTwistsFailStatement :=
  OrdinaryV89.ParityExample.allTwistsFail

theorem primitiveRestrictionFails : ParitySpec.primitiveRestrictionFailsStatement := by
  refine ⟨primitiveVanishing, ?_⟩
  intro j hj h
  have hsmall := h.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨X, hX, hlt⟩ := ((eventually_ge_atTop (2 : ℝ)).and hsmall).exists
  have hpos : 0 < X := by linarith
  have hinv : 1 / X ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hX
  have hbias := linearBias j hj X hpos
  linarith

end

end ShiftLimits.Analytic.Parity
