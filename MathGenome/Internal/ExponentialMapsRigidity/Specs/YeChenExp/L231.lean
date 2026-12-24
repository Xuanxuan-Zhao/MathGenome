import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

namespace Specs.YeChenExp.L231

open LEntries Limits Scales MSingularSet MeasureTheory

/-- Lemma 23.1 and the ensuing avoidance of the singular candidate set
and of each fixed positive cutoff. -/
def entrySupport_subset_closedSingularSet_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    FirstEntrySource c Γ μ E → IsScale U r → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    entrySupport ν ⊆ closedSingularSet c U r ∧
    entrySupport ν ⊆ closedSingularSet c U r \ singularCandidateSet c U r ∧
    ∀ δ : ℝ, 0 < δ → Disjoint (entrySupport ν) (cutoffSingularSet c U r δ)

end Specs.YeChenExp.L231
