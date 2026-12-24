import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntries
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

namespace Specs.YeChenExp.LSourceSet

/-- A positive-area compact set of initial points with the orbit and uniform
estimates used for first entries in §23.1. -/
def exists_compact_first_entry_source_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∃ E : Set ℂ, IsCompact E ∧ LEntries.FirstEntrySource c Γ μ E

end Specs.YeChenExp.LSourceSet
