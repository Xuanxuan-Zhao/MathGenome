import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L231
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L232
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBranchBounds
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LLiftImage

open Filter Function MeasureTheory Set
open scoped Asymptotics Topology

namespace Specs.YeChenExp.LSecondWidth

open CPuzzleDef CWidthDef LEntries Limits LMarkedBranches Scales

/-- In the iterated limit of Appendix F.5, the terminal width of the second
history is negligible on the width scale of the effective marked lag. -/
def secondHistoryWidth_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (T : ℕ × ℕ → ℕ),
        let l := freeFilter U
        let L := jointFilter (freeFilter V) l
        let Q n := orbitFirstEntryTime c r α n (x n)
        let e p := relativeWidth c Γ (x p.2) (Q p.2) m (T p)
        (∀ h, (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q n) →
        Tendsto e L (𝓝 0) →
        ∀ (q : ℕ × ℕ → ℕ) (x' : ℕ × ℕ → ℂ) (d : ℝ),
          (∀ p, x' p ∈ E) → 0 < d →
          let a' p := rescaledLagPoint c (x' p) (r p.2) (q p) 0
          (fun p => a' p - w) =o[L] e →
          (∀ᶠ p in L, ∀ i ≤ q p, d * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖) →
          Tendsto q L atTop ∧
          (∀ᶠ p in L, PuzzleAdmissible c Γ (x' p) (q p) m) ∧
          (fun p => relativeWidth c Γ (x' p) (q p) m (q p)) =o[L] e

end Specs.YeChenExp.LSecondWidth
