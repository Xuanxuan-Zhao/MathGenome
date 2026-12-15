import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCToE
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineFixedOrder
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFixedOrder
namespace OrdinaryV89.AffineCToE

/-- Specialize the fixed-order cancellation to the constant weight one. -/
theorem cToE_conditional (fixedOrder : AffineFixedOrderSpec.fixedOrderStatement) :
    AffineCToESpec.cToEStatement := by
  intro b _ _ hC k hk F
  have hkTest : C_s k (F.factors ⟨0, Nat.zero_lt_of_lt hk⟩) := by
    rw [F.first_factor]
    exact hC k hk
  have hone : BoundedPeriodic (fun _ => (1 : ℂ)) :=
    ⟨⟨1, zero_le_one, fun _ _ => by simp⟩, ⟨1, Nat.one_pos, fun _ _ => rfl⟩⟩
  have hlimit :=
    fixedOrder k hk F.factors F.oneBounded (fun i => (F.multiplicative i).2)
      hkTest F.forms F.distinct_ratios (fun _ => 1) hone
  have hprefix (X : ℝ) :
      positiveAffinePrefixAverage X F.forms F.factors (fun _ => 1) =
        prefixAverage X (fun n => affineProduct F.forms F.factors n) := by
    simpa only [one_mul] using
      (positiveAffinePrefixAverage_eq X F.forms F.factors (fun _ => 1))
  simpa only [hprefix] using hlimit

end OrdinaryV89.AffineCToE

theorem _root_.«OrdinaryV89».«AffineCToE».«cToE» : _root_.«OrdinaryV89».«AffineCToESpec».«cToEStatement» :=
  @_root_.«OrdinaryV89».«AffineCToE».«cToE_conditional» (@_root_.«OrdinaryV89».«AffineFixedOrder».«fixedOrder»)
