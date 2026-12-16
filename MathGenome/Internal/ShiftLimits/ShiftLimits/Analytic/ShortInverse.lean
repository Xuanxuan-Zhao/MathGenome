import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.ShortInverse
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ShortInverse

open LocalUniformity (zeroExtend)
open LocalUniformity.AtomSpec (localCorrelation localUniformity)

namespace ShiftLimits.Analytic.ShortInverse

/-- Short inversion at integer lengths at most the logarithm of the scale. -/
theorem shortInverse.{u, v} : ShortInverseSpec.shortInverseStatement.{u, v} := by
  intro N k d M B F hF η hη
  obtain ⟨A, C, X₀, H₀, hA, hC, hinverse⟩ :=
    OrdinaryV89.ShortInverse.shortInverse.{u, v} B F hF η hη
  refine ⟨A, C, max X₀ 1, max H₀ 1, hA, hC, ?_⟩
  intro X H f hX hH hshort hf hmult hbias
  rcases hmult with hmult | hzero
  · exact hinverse X H f ((le_max_left _ _).trans hX) ((le_max_left _ _).trans hH)
      hshort hf hmult hbias
  · have hzeroExtend (n : ℤ) : zeroExtend f n = 0 := by
      by_cases hn : 0 < n
      · have hnat : 0 < n.toNat := by omega
        simpa [zeroExtend, hn] using hzero n.toNat hnat
      · simp [zeroExtend, hn]
    have hU : localUniformity F f X (H : ℝ) = 0 := by
      simp [localUniformity, localCorrelation, hzeroExtend]
    rw [hU] at hbias
    have hXpos : 0 < X := zero_lt_one.trans_le ((le_max_right _ _).trans hX)
    have hHpos : 0 < (H : ℝ) := by
      exact_mod_cast (show 1 ≤ H from (le_max_right _ _).trans hH)
    exact False.elim ((not_le_of_gt (mul_pos (mul_pos hη hXpos) hHpos)) hbias)

end ShiftLimits.Analytic.ShortInverse
