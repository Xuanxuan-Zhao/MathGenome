import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.LInfimum

open CWidthDef LEntries Limits LMarkedBranches Scales

/-- The width assertions of Lemma 23.2 for a marked first-entry history,
at any fixed base depth. Extended-real limits allow infinite individual
width limits. The lag constraints are eventual along the inner ultrafilter. -/
def markedWidthInfimum_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      let l := freeFilter U
      let Q n := orbitFirstEntryTime c r α n (x n)
      let W n i := relativeWidth c Γ (x n) (Q n) m i
      let I := {i ∈ effectiveTimes c U r | ∀ᶠ n in l, 1 ≤ i n ∧ i n ≤ Q n}
      let L (i : ℕ → ℕ) := limUnder l (fun n => (W n (i n) : EReal))
      Tendsto (fun n => W n (Q n)) l (𝓝 0) ∧
      (∀ i ∈ I, 0 < L i ∧ Tendsto (fun n => (W n (i n) : EReal)) l (𝓝 (L i))) ∧
      (⨅ i : I, L i) = 0 ∧
      ∀ i ∈ effectiveTimes c U r, ∀ᶠ n in l, i n < Q n

end Specs.YeChenExp.LInfimum
