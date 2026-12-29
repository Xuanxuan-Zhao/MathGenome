import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Caratheodory

open Set
namespace FourVolumes.EQ02.D02_04
universe u

def localExistenceType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E},
    LocalCaratheodory U f → ∀ s ξ, (s, ξ) ∈ U →
      ∃ a b : ℝ, a < s ∧ s < b ∧ ∃ x : ℝ → E, ACIVP U f (Icc a b) x s ξ

end FourVolumes.EQ02.D02_04
