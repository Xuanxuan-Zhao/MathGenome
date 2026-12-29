import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
namespace FourVolumes.EQ02.OverlapTypes
universe u

def LocalStateLipschitzOnTime.twoSidedLocalUniqueness : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E},
    IsOpen U → ContinuousOn (Function.uncurry f) U → LocalStateLipschitzOnTime univ U f →
    TwoSidedLocalUniqueness U f

def TwoSidedLocalUniqueness.eqOn_overlap : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    TwoSidedLocalUniqueness U f →
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J)

def LocalStateLipschitzOnTime.eqOn_overlap : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ},
    IsOpen U → ContinuousOn (Function.uncurry f) U → LocalStateLipschitzOnTime univ U f →
    ClassicalSolution U f I x → ClassicalSolution U f J y →
    s ∈ I ∩ J → x s = y s → EqOn x y (I ∩ J)

end FourVolumes.EQ02.OverlapTypes
