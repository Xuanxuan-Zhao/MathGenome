import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BoundedSets
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.BalancedBounded

open ExpandedFA.P1

namespace JointAnalysis.AN07.BoundedSets

/-- First compare positive dilations with arbitrary real dilations using
balanced neighborhoods, then change scalars along ℝ → 𝕜. -/
theorem bounded_iff_isVonNBounded : BoundedSetsSpec.BoundedIff := by
  intro 𝕜 E _ _ _ _ _ _ _ _ _ B
  let : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact (ExpandedFA.P1.bounded_iff_isVonNBounded B).trans
    ⟨fun h => h.extend_scalars 𝕜, fun h => h.restrict_scalars ℝ⟩

theorem bounded_empty : BoundedSetsSpec.Empty := by
  intro E _ _ _ U _
  exact ⟨1, zero_lt_one, fun _ _ => Set.empty_subset _⟩

theorem convergent_sequence_bounded : BoundedSetsSpec.Sequence :=
  ExpandedFA.P1.convergent_sequence_bounded

theorem continuous_linear_image_bounded : BoundedSetsSpec.Image :=
  ExpandedFA.P1.continuous_linear_image_bounded

end JointAnalysis.AN07.BoundedSets
