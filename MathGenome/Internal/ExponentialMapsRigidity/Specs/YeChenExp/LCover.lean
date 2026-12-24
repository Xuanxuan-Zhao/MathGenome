import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCompetition
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Filter Function MeasureTheory Set

namespace Specs.YeChenExp.LCover

open LCompetition LEntries Limits Scales

/-- The fixed-accuracy finite cover and its source estimates in §25.1,
equations (25.1) and (25.2). The family and the support neighborhood are
chosen before the inner index varies. -/
def competitionCover_type : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m h : ℕ), 1 ≤ h →
      ∃ (F : CompetitionFamily c U r α E ν h Γ m) (δ : ℝ),
        (∀ i, F.w i ∈ entrySupport ν ∧ Tendsto (F.T i) (freeFilter U) atTop) ∧
        0 < competitionMinScale F ∧
        competitionMaxTime F ∈ effectiveTimes c U r ∧
        0 < δ ∧
        (∀ n, MeasurableSet (competitionSource F δ n)) ∧
        ∀ᶠ n in freeFilter U,
          Base.planeArea E / 2 ≤ Base.planeArea (competitionSource F δ n) ∧
          ∀ x ∈ competitionSource F δ n,
            rescaledFirstEntry c r α n x ∈ ⋃ i, competitionBall F i ∧
            ∀ k ≤ orbitFirstEntryTime c r α n x + competitionMaxTime F n,
              α - competitionMinScale F / (h : ℝ) ≤ ‖(Exp.f c)^[k] x‖ / r n

end Specs.YeChenExp.LCover
