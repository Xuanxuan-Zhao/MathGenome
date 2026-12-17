import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.FrequencyCancellation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.CombinationSums
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ArithmeticShiftLaws.FrequencyCancellation

open Filter
open scoped Topology

/-- The logarithmic and inverse-power phases cancel uniformly on subintervals
of a fixed progression once their coefficient norm diverges. -/
theorem combinationCancellation : Specs.combinationCancellationProp :=
  ComplexShiftLimits.combinationSumCancellation

/-- Dividing the uniform power saving by the cutoff gives the stated
uniform little-o estimate. -/
theorem derivativeCancellation : Specs.derivativeCancellationProp := by
  intro k C a hk ha ha' η hη
  obtain ⟨δ, K, hδ, _, bound⟩ :=
    ComplexShiftLimits.monotoneDerivativeCancellation k (max 1 C) a hk (le_max_left _ _) ha ha'
  have hlim : Tendsto (fun N : ℝ => K * N ^ (-δ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hδ).const_mul K
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 η hη)
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N lam I F hMN hlo hhi hI hlen hF hmono _ hb s hs hmem
  have hN : 0 < N := zero_lt_one.trans_le ((le_max_left _ _).trans hMN)
  have hbound := bound N lam I F hN hlo hhi hI hlen hF hmono (fun x hx =>
    have h := hb x hx
    ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans
      (by positivity : 0 ≤ N ^ (-(k : ℝ) + a)) hlo))⟩) s hs hmem
  calc
    _ ≤ K * N ^ (1 - δ) / N := div_le_div_of_nonneg_right hbound hN.le
    _ = K * N ^ (-δ) := by
      rw [mul_div_assoc, ← Real.rpow_sub_one hN.ne', show 1 - δ - 1 = -δ by ring]
    _ < η := hM N ((le_max_right _ _).trans hMN)

end ArithmeticShiftLaws.FrequencyCancellation
