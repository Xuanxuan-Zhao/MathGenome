import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.Nonstationary
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.NonstationaryBound
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.RapidNonstationary

namespace AN06.Oscillation

open Asymptotics Filter

/-- The finite-regularity and rapid-decay estimates for nonstationary phase. -/
theorem nonstationaryPhase : Specs.AN06.Oscillation.nonstationaryPhase_type := by
  constructor
  · intro a b φ u μ freq hab hφ hu hμ hgrad hfreq
    exact ⟨nonstationary_bound a b φ u μ freq hab hφ hu hμ hgrad hfreq,
      nonstationary_bound_le_of_monotone a b φ u μ freq hab hφ hu hμ hgrad hfreq⟩
  · intro a b φ u hab hφ hu hc hs N hN
    obtain ⟨C, _, hC⟩ := rapidNonstationary a b hab φ u hφ hu hc hs N hN
    apply IsBigO.of_bound C
    apply eventually_comap.mpr
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr freq hfreq
    have hnz : freq ≠ 0 := abs_pos.mp (by rwa [hfreq])
    simpa only [Complex.ofReal_mul, ← mul_rotate Complex.I (freq : ℂ),
      Real.norm_eq_abs, abs_inv, abs_pow, abs_abs, div_eq_mul_inv] using hC freq hnz

end AN06.Oscillation
