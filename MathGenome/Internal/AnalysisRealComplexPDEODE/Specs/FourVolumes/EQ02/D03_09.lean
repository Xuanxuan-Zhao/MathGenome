import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.InclusionLimit

open Set Metric FourVolumes.EQ02
open scoped NNReal
noncomputable section
namespace Specs.FourVolumes.EQ02.D03_09
universe u

def relativeLimit : Prop := InclusionLimit.polygonLimitType.{u}

def solutionInBall : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ {ξ : E} {ρ T : ℝ} {M : ℝ≥0},
    closedBall ξ ρ ⊆ K → (∀ y ∈ closedBall ξ ρ, ∀ v ∈ F y, ‖v‖ ≤ M) →
    0 < T → T < ρ / (M + 1 : ℝ) →
    ∃ x : ℝ → E, x 0 = ξ ∧ MapsTo x (Icc 0 T) (closedBall ξ ρ) ∧
      LipschitzOnWith M x (Icc 0 T) ∧ InclusionPath K F (Icc 0 T) x

def localForward : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {F : E → Set E}, IsOpen K → CompactValuesOn K F → ConvexValuesOn K F →
    InclusionUSCOn K F → ∀ ξ ∈ K, ∃ T : ℝ, 0 < T ∧
      ∃ x : ℝ → E, x 0 = ξ ∧ InclusionPath K F (Icc 0 T) x

end Specs.FourVolumes.EQ02.D03_09
