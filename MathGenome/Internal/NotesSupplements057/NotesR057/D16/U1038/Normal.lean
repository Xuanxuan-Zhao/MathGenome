import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.Normal

open TopologicalSpace ExpandedFA.Distributions

namespace NotesR057.D16.U1038

/-- R057-D16-1038. A measurable geometric outward unit normal for a C¹ boundary,
with component bounds taken almost everywhere for the trace surface measure. -/
def IsC1OutwardNormal {d : ℕ} (Ω : Opens (Domain d)) (ν : Fin d → Domain d → ℝ) : Prop :=
  Specs.NotesR057.D16.U1038.NormalValue Ω ν

end NotesR057.D16.U1038
