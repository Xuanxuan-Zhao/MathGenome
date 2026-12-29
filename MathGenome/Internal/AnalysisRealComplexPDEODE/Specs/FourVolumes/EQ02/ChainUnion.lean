import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

namespace FourVolumes.EQ02.ChainUnionSpec
universe u

def exists_maximal_extension : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E},
    IntegralSolution U f I x →
      ∃ J y, MaximalIntegralSolution U f J y ∧ ExtendsCurve I x J y

end FourVolumes.EQ02.ChainUnionSpec
