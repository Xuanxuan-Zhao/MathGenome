import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Approximable

namespace JointAnalysis.AN08

variable (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- AP on all norm-compact subsets of X. -/
def HasApproximationProperty : Prop :=
  ExpandedFA.Compactness.HasApproximationProperty 𝕜 X

/-- The admissibility condition on the fixed bound is included in the predicate. -/
def HasLambdaBAP (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ K : Set X, IsCompact K → ∀ η : ℝ, 0 < η →
    ∃ F ∈ finiteRank 𝕜 X X, ‖F‖ ≤ L ∧ sSup ((fun x : X => ‖F x - x‖) '' K) < η

/-- BAP with one bound for every compact set and tolerance. -/
def HasBoundedApproximationProperty : Prop := ∃ L : ℝ, HasLambdaBAP 𝕜 X L

/-- MAP requires contractive approximants. -/
def HasMetricApproximationProperty : Prop := HasLambdaBAP 𝕜 X 1

theorem boundedApproximationProperty_iff_expandedFA :
    HasBoundedApproximationProperty 𝕜 X ↔
      ExpandedFA.Compactness.HasBoundedApproximationProperty 𝕜 X := by
  constructor
  · rintro ⟨L, hL, h⟩
    exact ⟨L, zero_le_one.trans hL, h⟩
  · rintro ⟨M, _, h⟩
    refine ⟨max 1 M, le_max_left _ _, ?_⟩
    intro K hK η hη
    obtain ⟨F, hF, hnorm, herr⟩ := h K hK η hη
    exact ⟨F, hF, hnorm.trans (le_max_right _ _), herr⟩

end JointAnalysis.AN08
