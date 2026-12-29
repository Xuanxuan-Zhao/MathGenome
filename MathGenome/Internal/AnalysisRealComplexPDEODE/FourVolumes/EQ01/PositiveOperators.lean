import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PositiveOperators

noncomputable section
open ExpandedFA ExpandedFA.Unbounded ExpandedFA.Semigroups
open scoped NNReal Classical
namespace FourVolumes.EQ01.PositiveOperators

abbrev NonnegativeSelfAdjoint := @Expected.NonnegativeSelfAdjointValue
abbrev enlargedGraph := @Expected.enlargedGraphValue
abbrev IsNonnegativeSelfAdjointGraph := @Expected.IsNonnegativeSelfAdjointGraphValue
abbrev projection := @Expected.projectionValue
abbrev projectedResolvent := @Expected.projectedResolventValue
abbrev IsHeatSemigroup := @Expected.IsHeatSemigroupValue
abbrev heat := @Expected.heatValue
abbrev projectedHeat := @Expected.projectedHeatValue
abbrev StrongConvergence := @Expected.StrongConvergenceValue
abbrev StrongUniformOn := @Expected.StrongUniformOnValue
abbrev StrongAwayFromZero := @Expected.StrongAwayFromZeroValue
abbrev StrongDownToZero := @Expected.StrongDownToZeroValue

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] [CompleteSpace H]

theorem heat_realization (A : Operator 𝕜 H H) (h : ∃ T, IsHeatSemigroup A T) :
    ∃ T, IsHeatSemigroup A T ∧ heat A = T.operators := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold heat Expected.heatValue
  exact dif_pos h

theorem heat_zero (A : Operator 𝕜 H H) :
    heat A 0 = ContinuousLinearMap.id 𝕜 H := by
  unfold heat Expected.heatValue
  split
  · exact C0Semigroup.at_zero _
  · rfl

theorem projectedHeat_zero (K : ClosedSubmodule 𝕜 H) (A : Operator 𝕜 K K) :
    projectedHeat K A 0 = projection K := by
  change K.toSubmodule.subtypeL ∘L heat (H := K) A 0 ∘L
    K.toSubmodule.orthogonalProjectionOnto = projection K
  rw [heat_zero]
  rfl

end FourVolumes.EQ01.PositiveOperators
