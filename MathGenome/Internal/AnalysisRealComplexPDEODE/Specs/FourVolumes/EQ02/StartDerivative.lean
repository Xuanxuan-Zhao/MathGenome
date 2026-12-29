import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival

open Set Filter D13Unified FourVolumes.EQ02
open scoped Topology
namespace Specs.FourVolumes.EQ02
universe u v

def startDerivativeType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E),
    ContinuousOn D F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (fun y => F.eval z.1.1 y z.2) (D z) z.1.2) →
    ∀ (t s : ℝ) (ξ : E) (p : P), (t, ((s, ξ), p)) ∈ solutionDomain F →
      HasDerivAt (fun r => solutionValue F t r ξ p)
        (-(fderiv ℝ (timeMap F t s p) ξ (F.eval s ξ p))) s

end Specs.FourVolumes.EQ02
