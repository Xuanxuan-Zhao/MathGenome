import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_08

namespace FourVolumes.EQ01.C04_08
open P201Specs.Wave

theorem wavePropagator : Spec.wavePropagator := by
  intro n hn c hc
  refine ⟨?_, ?_, P201.Wave.Cauchy.energyWaveCauchy n hn c hc⟩
  · intro ζ
    rw [frequency, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    ring
  · intro t
    simp [frequency, sineSymbol]

end FourVolumes.EQ01.C04_08
