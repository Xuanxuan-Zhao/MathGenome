import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRowData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Filter MeasureTheory Set

namespace Specs.YeChenExp.LChooseRow

open LEntries Limits LRowData Scales

/-- At fixed accuracy, every support point has a selected first-entry history
and a single return row satisfying the chart and common-branch estimates
along the inner ultrafilter. Its later return times grow along that filter. -/
def chooseRecordRow_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m h : ℕ), 1 ≤ h → ∀ w ∈ entrySupport ν,
      ∃ (x : ℕ → ℂ) (s : ℝ) (ξ : ℂ) (β : ℝ) (p T : ℕ → ℕ)
        (ρ : ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℂ → ℂ),
        IsRecordRow c U r α E ν w h s ξ β p T Γ m x ρ g ∧
        Tendsto T (freeFilter U) atTop

end Specs.YeChenExp.LChooseRow
