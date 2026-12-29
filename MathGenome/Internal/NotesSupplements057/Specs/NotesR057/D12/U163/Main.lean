import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U163.Extension

open Metric Set Filter D12Complex D12Complex.PunctureIrregularity
open scoped Topology

namespace Specs.NotesR057.D12.U163

/-- R057-D12-163. Equality off the two excluded points and the positive limit at zero. -/
def punctured_green_type : Prop :=
  ∀ a ∈ puncturedDisk,
    EqOn (canonicalGreen puncturedDisk a) (canonicalGreen (ball 0 1) a)
      (puncturedDisk \ {a}) ∧
    Tendsto (canonicalGreen puncturedDisk a) (𝓝[puncturedDisk] 0)
      (𝓝 (canonicalGreen (ball 0 1) a 0)) ∧
    0 < canonicalGreen (ball 0 1) a 0

end Specs.NotesR057.D12.U163
