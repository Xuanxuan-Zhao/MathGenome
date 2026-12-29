import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
namespace FourVolumes.EQ02.GrowthClockTypes
universe u

def growthClock_le : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}
    {g : ℝ → ℝ} {s t : ℝ},
    ClassicalSolution U f I x → s ∈ I → t ∈ I →
    ContinuousOn g (Ici 0) → (∀ r ≥ 0, 0 < g r) →
    (∀ r ∈ uIcc s t, ‖f r (x r)‖ ≤ g ‖x r‖) →
    |(∫ v in (0 : ℝ)..‖x t‖, 1 / g v) - (∫ v in (0 : ℝ)..‖x s‖, 1 / g v)| ≤ |t - s|

end FourVolumes.EQ02.GrowthClockTypes
