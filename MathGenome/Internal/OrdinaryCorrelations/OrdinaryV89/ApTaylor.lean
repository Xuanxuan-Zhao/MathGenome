import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApTaylor

namespace OrdinaryV89.ApTaylor

/-- Taylor's formula for a function of class (C^m) near a real line segment. -/
theorem taylorAlongSegment :
    Specs.OrdinaryV89.ApTaylor.taylorAlongSegmentType := by
  intro E F _ _ _ _ _ f x h m hm hf
  cases m with
  | zero => exact (Nat.not_succ_le_zero _ hm).elim
  | succ n =>
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) hf
    rw [← intervalIntegral.integral_smul] at ht
    simpa only [Nat.succ_sub_one, smul_smul, ← div_eq_inv_mul] using ht

end OrdinaryV89.ApTaylor
