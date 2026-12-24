import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LEntryBounds

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LEntrySupport

open LEntries Limits Scales

/-- The laws of the rescaled first entries have a weak limit along the inner ultrafilter. -/
def entryDistributionLimitExists_spec : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ}, FirstEntrySource c Γ μ E →
    IsScale U r → IsEntryRadius c U r α →
    ∃! ν : ProbabilityMeasure ℂ, IsEntryDistributionLimit c U r α E ν

/-- Portmanteau's lower bound expressed in terms of the planar area of the sources. -/
def entryOpenProportion_spec : Prop :=
  ∀ {c : ℂ} {E : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ}
    {ν : ProbabilityMeasure ℂ}, MeasurableSet E →
    IsEntryDistributionLimit c U r α E ν →
    ∀ O : Set ℂ, IsOpen O →
      (ν : Measure ℂ) O ≤ (freeFilter U).liminf
        (fun n => Base.planeArea {x ∈ E | rescaledFirstEntry c r α n x ∈ O} /
          Base.planeArea E)

/-- The limiting support is a nonempty compact subset of the entry circle with full mass. -/
def entrySupportCircle_spec : Prop :=
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    c ≠ 0 → FirstEntrySource c Γ μ E → IsScale U r → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    (entrySupport ν).Nonempty ∧ IsCompact (entrySupport ν) ∧
      (ν : Measure ℂ) (entrySupport ν) = 1 ∧ entrySupport ν ⊆ {z | ‖z‖ = α}

/-- Each support point has a positive lower proportion in every open neighborhood
and is approached by rescaled first entries of a sequence of sources. -/
def entrySupportApproximation_spec : Prop :=
  ∀ {c : ℂ} {E : Set ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ}
    {ν : ProbabilityMeasure ℂ}, MeasurableSet E →
    IsEntryDistributionLimit c U r α E ν →
    ∀ w ∈ entrySupport ν,
      (∀ O : Set ℂ, IsOpen O → w ∈ O →
        0 < (ν : Measure ℂ) O ∧ (ν : Measure ℂ) O ≤ (freeFilter U).liminf
          (fun n => Base.planeArea {x ∈ E | rescaledFirstEntry c r α n x ∈ O} /
            Base.planeArea E)) ∧
      ∃ x : ℕ → ℂ, (∀ n, x n ∈ E) ∧
        Tendsto (fun n => rescaledFirstEntry c r α n (x n)) (freeFilter U) (𝓝 w)

end Specs.YeChenExp.LEntrySupport
