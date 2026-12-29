import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.Normal

open TopologicalSpace ExpandedFA.Distributions ExpandedFA.Sobolev.C1Extension

namespace Specs.NotesR057.D16.U1038

/-- R057-D16-1038. Existence on bounded C¹ domains in every dimension. -/
def ExistenceType : Prop :=
  ∀ {d : ℕ} (Ω : Opens (Domain d)), Bornology.IsBounded (Ω : Set (Domain d)) →
    IsC1Domain Ω → ∃ ν, NormalValue Ω ν

end Specs.NotesR057.D16.U1038
