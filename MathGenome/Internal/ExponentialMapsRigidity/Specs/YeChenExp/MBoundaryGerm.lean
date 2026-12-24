import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MarkedLog

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MBoundaryGerm

open Base CPuzzleDef Exp Limits MarkedLog MRegime MRescale MSingularSet Scales

/-- The first positive visit to a closed disk by the orbit up to the cutoff.
The branch is written in the original coordinates, so its target piece is
`V_{m+j}` and its domain is the fixed limit disk multiplied by the scale. -/
def boundaryGerm_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (m : ℕ)
    (U : FreeUltrafilter) (r : ℕ → ℝ) (δ : PositiveRational) (w : ℂ) (R : ℝ),
    MRegime c μ → PuzzleBoundary c Γ → IsScale U r → 0 < R →
    (0 : ℂ) ∉ Metric.closedBall w R →
    (Metric.ball w R ∩ cutoffSingularSet c U r (δ.val : ℝ)).Nonempty →
    Disjoint (Metric.sphere w R) (cutoffSingularSet c U r (δ.val : ℝ)) →
    ∃ (j : ℕ → ℕ) (p : ℂ),
      p ∈ Metric.ball w R ∩ cutoffSingularSet c U r (δ.val : ℝ) ∧
      (∀ᶠ n in freeFilter U,
        1 ≤ j n ∧ j n ≤ cutoffTime c r (δ.val : ℝ) n ∧
        rescaledOrbit c r j n ∈ Metric.closedBall w R ∧
        ∀ k : ℕ, 1 ≤ k → k < j n →
          rescaledOrbit c r (fun _ => k) n ∉ Metric.closedBall w R) ∧
      Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 p) ∧
      Asymp (freeFilter U) (fun n => (b c (j n)).toReal) r ∧
      ∃ s : ℝ, 0 < s ∧ Metric.ball p s ⊆ Metric.ball w R ∧
        (∀ᶠ n in freeFilter U,
          let V := Metric.ball ((r n : ℂ) * p) (r n * s)
          ∃ g : ℂ → ℂ, IsMarkedInverseBranch c V (j n) (a c (j n)) 0 g ∧
            MapsTo g V (centralPiece c Γ (m + j n))) ∧
      ∃ ρ L C : ℝ, 0 < ρ ∧ 0 < L ∧ 0 < C ∧
        (∀ᶠ n in freeFilter U,
          UnivalentOn (Metric.ball 0 ρ) (rescaledIterate c r j n) ∧
          L ≤ ‖deriv (rescaledIterate c r j n) 0‖ ∧
          ‖deriv (rescaledIterate c r j n) 0‖ ≤ C) ∧
        ∃ H : ℂ → ℂ, UnivalentOn (Metric.ball 0 ρ) H ∧ H 0 = p ∧
          HolomorphicConvergesOn (freeFilter U) (fun _ => Metric.ball 0 ρ)
            (Metric.ball 0 ρ) (rescaledIterate c r j) H ∧
          MapsTo H (Metric.ball 0 ρ ∩ singularCandidateSet c U r)
            (singularCandidateSet c U r)

end Specs.YeChenExp.MBoundaryGerm
