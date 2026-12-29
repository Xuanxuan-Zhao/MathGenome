import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.CanonicalGreen
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.PunctureIrregularity

open Metric Set D12Complex D12Complex.PunctureIrregularity

namespace Specs.NotesR057.D12.U163

/-- R057-D12-163. The extension is a positive competitor on the entire disk. -/
def punctured_extension_type : Prop :=
  ∀ a ∈ puncturedDisk, ∃ v : ℂ → ℝ, IsPositiveGreen (ball 0 1) a v ∧
    EqOn v (canonicalGreen puncturedDisk a) (puncturedDisk \ {a}) ∧ 0 < v 0

end Specs.NotesR057.D12.U163
