import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbelInterior
import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter
open scoped Topology

-- The term at k = 0 vanishes. The limit at infinity ignores n = 0.
namespace FourVolumes.AN01

theorem realTauberAveraged (a : ℕ → ℝ) (S : ℝ) (h : RealAbelHasSum a S)
    (havg : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (k : ℝ) * a k) / (n : ℝ))
      atTop (𝓝 0)) :
    Tendsto (realPartialSum a) atTop (𝓝 S) := by
  obtain ⟨A, hA, hlim⟩ := h
  exact (realSeriesHasSum_iff a S).mp (real_tauber_averaged a S
    ((realSequenceConverges_iff _ _).mpr havg)
    ((realAbelHasSum_iff_tendsto_tsum a A hA S).mp ⟨A, hA, hlim⟩))

theorem complexTauberAveraged (a : ℕ → ℂ) (S : ℂ) (h : ComplexAbelHasSum a S)
    (havg : Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n + 1), (k : ℂ) * a k) / (n : ℂ))
      atTop (𝓝 0)) :
    Tendsto (complexPartialSum a) atTop (𝓝 S) := by
  obtain ⟨A, hA, hlim⟩ := h
  exact (complexSeriesHasSum_iff a S).mp (complex_tauber_averaged a S
    ((complexSequenceConverges_iff _ _).mpr havg)
    ((complexAbelHasSum_iff_tendsto_tsum a A hA S).mp ⟨A, hA, hlim⟩))

end FourVolumes.AN01
