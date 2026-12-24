import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallReturns
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRescale

open Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.LThreshold

open CPuzzleDef CWidthDef LEntries Limits LMarkedBranches Scales

/-- The threshold and width estimates in the proof of Lemma 23.3.
The row limits of the width are taken in the extended reals. -/
def closestReturnThreshold_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (V : FreeUltrafilter) (l : ℕ × ℕ → ℕ) (u : ℕ × ℕ → ℝ),
      let F := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let W n := relativeWidth c Γ (x n) (Q n) m
      let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - rescaledFirstEntry c r α n (x n)‖
      let e (p : ℕ × ℕ) := W p.2 (l p)
      let eStar h := limUnder (freeFilter U) (fun n => (e (h, n) : EReal))
      (∀ h, (fun n => l (h, n)) ∈ effectiveTimes c U r ∧
        ∀ᶠ n in freeFilter U, 1 ≤ l (h, n) ∧ l (h, n) ≤ Q n ∧
          ∀ j, 1 ≤ j → j < l (h, n) → Δ n (l (h, n)) < Δ n j) →
      Tendsto (fun p => Δ p.2 (l p)) F (𝓝 0) →
      (∀ᶠ p in F, 0 < u p ∧ Δ p.2 (l p) ≤ u p ∧
        ∀ j, 1 ≤ j → j < l p → u p ≤ Δ p.2 j) →
      (∀ i ∈ effectiveTimes c U r, ∀ᶠ p in F, i p.2 < l p) ∧
      Tendsto (fun p => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) ∧
      Tendsto e F (𝓝 0) ∧
      (∀ h, 0 < eStar h ∧
        Tendsto (fun n => (e (h, n) : EReal)) (freeFilter U) (𝓝 (eStar h))) ∧
      (∀ᶠ h in freeFilter V, eStar h < ⊤) ∧
      Tendsto (fun p => W p.2 (Q p.2) / e p) F (𝓝 0) ∧
      Tendsto u F (𝓝 0) ∧ Tendsto (fun p => u p / e p) F (𝓝 0)

end Specs.YeChenExp.LThreshold
