import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AbelInterior
import MathGenome.SingleVariableAnalysis.PowerSeries

open SingleVariableAnalysis Filter
open scoped Topology

namespace FourVolumes.AN01

theorem realTauber (a : ℕ → ℝ) (S : ℝ) (hS : RealAbelHasSum a S)
    (h : Tendsto (fun n : ℕ => (n : ℝ) * a n) atTop (𝓝 0)) :
    Tendsto (realPartialSum a) atTop (𝓝 S) := by
  obtain ⟨A, hA, hlim⟩ := hS
  apply (realSeriesHasSum_iff a S).mp
  exact real_tauber a S ((realSequenceConverges_iff _ _).mpr h)
    ((realAbelHasSum_iff_tendsto_tsum a A hA S).mp ⟨A, hA, hlim⟩)

theorem complexTauber (a : ℕ → ℂ) (S : ℂ) (hS : ComplexAbelHasSum a S)
    (h : Tendsto (fun n : ℕ => (n : ℂ) * a n) atTop (𝓝 0)) :
    Tendsto (complexPartialSum a) atTop (𝓝 S) := by
  obtain ⟨A, hA, hlim⟩ := hS
  apply (complexSeriesHasSum_iff a S).mp
  exact complex_tauber a S ((complexSequenceConverges_iff _ _).mpr h)
    ((complexAbelHasSum_iff_tendsto_tsum a A hA S).mp ⟨A, hA, hlim⟩)

end FourVolumes.AN01
