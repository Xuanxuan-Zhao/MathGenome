import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Fixed
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFixedOrder

open Filter OrdinaryV89
open scoped BigOperators Topology

namespace ShiftLimits

theorem fixedOrder : FixedSpec.fixedOrderStatement := by
  classical
  intro k hk b hb hm hC L hL ψ hψ
  have h := AffineFixedOrder.fixedOrder k hk b hb hm hC L hL ψ hψ
  have hNat := h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, positiveAffinePrefixAverage, prefixIndices,
    LocalUniformity.initialSegment, Nat.floor_natCast, Complex.ofReal_natCast] using hNat

theorem cToE : FixedSpec.cToEStatement := by
  classical
  intro b hC k hk f hfirst hf hm L hL
  have hCk : C_s k (f ⟨0, Nat.zero_lt_of_lt hk⟩) := hfirst.symm ▸ hC k hk
  have hone : BoundedPeriodic (fun _ => (1 : ℂ)) :=
    ⟨⟨1, zero_le_one, fun _ _ => by simp⟩, ⟨1, Nat.one_pos, fun _ _ => rfl⟩⟩
  have hp (X : ℝ) :
      positiveAffinePrefixAverage X L f (fun _ => 1) =
        prefixAverage X (fun n => affineProduct L f (n : ℤ)) := by
    simpa only [one_mul] using
      (positiveAffinePrefixAverage_eq X L f (fun _ => 1))
  have hEq (N : ℕ) :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ i, 0 < (L i).eval (n : ℤ)),
        (1 : ℂ) * ∏ i, f i ((L i).eval (n : ℤ)).toNat) / (N : ℂ) =
      (∑ n ∈ Finset.Icc 1 N, affineProduct L f (n : ℤ)) / (N : ℂ) := by
    simpa only [positiveAffinePrefixAverage, prefixAverage, prefixIndices,
      LocalUniformity.initialSegment, Nat.floor_natCast, Complex.ofReal_natCast] using hp (N : ℝ)
  simpa only [hEq] using (fixedOrder k hk f hf hm hCk L hL (fun _ => 1) hone)

end ShiftLimits
