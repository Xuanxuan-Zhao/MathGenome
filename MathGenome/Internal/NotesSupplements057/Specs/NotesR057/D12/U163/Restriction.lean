import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.CanonicalGreen
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.PunctureIrregularity

/-! R057-D12-163. Restriction, first comparison and local boundedness. -/
open Metric D12Complex D12Complex.PunctureIrregularity

namespace Specs.NotesR057.D12.U163

def disk_competitor_type : Prop :=
  ∀ a ∈ puncturedDisk, IsPositiveGreen puncturedDisk a (canonicalGreen (ball 0 1) a)

def punctured_comparison_type : Prop :=
  ∀ a ∈ puncturedDisk, ∀ z ∈ puncturedDisk \ {a},
    0 < canonicalGreen puncturedDisk a z ∧
    canonicalGreen puncturedDisk a z ≤ canonicalGreen (ball 0 1) a z

def punctured_bound_type : Prop :=
  ∀ a ∈ puncturedDisk, ∃ r : ℝ, 0 < r ∧
    ball 0 r \ {0} ⊆ puncturedDisk \ {a} ∧
    ∃ M : ℝ, ∀ z ∈ ball 0 r \ {0}, |canonicalGreen puncturedDisk a z| ≤ M

end Specs.NotesR057.D12.U163
