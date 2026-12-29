import MathGenome.Internal.RealAnalysis.Specs.D11.Ch12.BvOneSided
import Mathlib.Analysis.Normed.Group.Real

namespace NotesR057.D11.U163

/-- R057-D11-163. Modify the zero function at the origin alone. -/
noncomputable def spike (x : ℝ) : ℝ := if x = 0 then 1 else 0

def spikeStatement : Prop :=
  Specs.D11.Ch12.globalVariation_value spike = 2 ∧
    ¬ ContinuousWithinAt spike (Set.Ioi 0) 0

end NotesR057.D11.U163
