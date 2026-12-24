import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSmallCrossing

open Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.LSmallReturns

open Base CWidthDef LEntries Limits LMarkedBranches Scales

/-- Small returns at a marked first entry, with the inner scale sequence held
fixed on every outer row. The inverse is the branch marked by the actual
backward orbit at the selected return time. -/
def smallReturns_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (V : FreeUltrafilter) (η : ℕ → ℝ), (∀ h, 0 < η h) →
        Antitone η → Tendsto η atTop (𝓝 0) →
      let L := jointFilter (freeFilter V) (freeFilter U)
      let Q n := orbitFirstEntryTime c r α n (x n)
      let a n := rescaledFirstEntry c r α n (x n)
      let W n := relativeWidth c Γ (x n) (Q n) m
      ∃ (i D : ℕ → ℕ → ℕ) (γ : ℕ × ℕ → ℂ → ℂ) (d : ℝ), 0 < d ∧
        (∀ h, i h ∈ effectiveTimes c U r ∧ D h ∈ effectiveTimes c U r ∧
          ∀ᶠ n in freeFilter U, 1 ≤ D h n ∧ D h n ≤ i h n ∧ i h n ≤ Q n ∧
            W n (i h n) < η h) ∧
        (∀ᶠ p in L,
          let S := disk (a p.2) (d * η p.1)
          UnivalentOn S (γ p) ∧
          γ p (a p.2) = rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (D p.1 p.2) ∧
          Set.EqOn (rescaledIterate c r (D p.1) p.2 ∘ γ p) id S) ∧
        TendstoLocallyUniformlyOn
          (fun p z => (γ p (a p.2 + (η p.1 : ℂ) * z) - a p.2) / (η p.1 : ℂ))
          id L (disk 0 d) ∧
        TendstoLocallyUniformlyOn
          (fun p z =>
            (rescaledIterate c r (D p.1) p.2 (a p.2 + (η p.1 : ℂ) * z) - a p.2) /
              (η p.1 : ℂ))
          id L (disk 0 d) ∧
        ∀ j ∈ effectiveTimes c U r, ∀ᶠ p in L, j p.2 < D p.1 p.2

end Specs.YeChenExp.LSmallReturns
