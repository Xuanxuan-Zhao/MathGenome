import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Truncation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineTruncate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCToE

open OrdinaryV89

namespace ShiftLimits.Coding.Truncation

theorem phaseExpansion : Specs.phaseExpansion :=
  OrdinaryV89.affine_phase_expansion

theorem coefficientPeriodic : Specs.coefficientPeriodic :=
  OrdinaryV89.truncatedAffineCoefficient_periodic

theorem truncationError : Specs.truncationError :=
  OrdinaryV89.affine_truncation_error

theorem weightedTruncation : Specs.weightedTruncation :=
  @OrdinaryV89.weighted_affine_truncation

theorem cToE : Specs.cToE :=
  OrdinaryV89.AffineCToE.cToE

theorem cToEWithZeroFactors : Specs.cToEWithZeroFactors := by
  intro k hk b hb hm hC L hL
  classical
  by_cases hz : ∃ i, ZeroOnPositive (b i)
  · obtain ⟨i, hi⟩ := hz
    have hp (n : ℤ) : affineProduct L b n = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zeroExtend_of_zeroOnPositive (b i) hi _)
    simp only [hp, prefixAverage, Finset.sum_const_zero, zero_div, tendsto_const_nhds]
  · let i₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
    have hmul (i : Fin k) : Multiplicative (b i) :=
      ((multiplicative_dichotomy (b i)).mp (hm i)).resolve_right (fun hi => hz ⟨i, hi⟩)
    let F : MixedAffineFamily (b i₀) k := ⟨i₀.isLt, L, b, rfl, hb, hmul, hL⟩
    exact (prefixAverage_tendsto_iff_nat _).mp (cToE (b i₀) (hb i₀) (hm i₀) hC k hk F)

end ShiftLimits.Coding.Truncation
