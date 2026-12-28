import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.UnitInterval

open Filter
open scoped Topology ENNReal

namespace Specs.FourVolumeAnalysis.AN17

/-- The positive index j is n + 1. -/
noncomputable def reciprocalWell (n : ℕ) (x : unitInterval) : ℝ≥0∞ :=
  if (x : ℝ) = 1 / ((n : ℝ) + 1) then 0 else 1

noncomputable def reciprocalWellLimit (x : unitInterval) : ℝ≥0∞ :=
  if (x : ℝ) = 0 then 0 else 1

def reciprocalWellExample : Prop :=
  (∀ n, LowerSemicontinuous (reciprocalWell n)) ∧
  (∀ x, Tendsto (fun n => reciprocalWell n x) atTop (𝓝 1)) ∧
  GammaConverges reciprocalWell reciprocalWellLimit

end Specs.FourVolumeAnalysis.AN17
