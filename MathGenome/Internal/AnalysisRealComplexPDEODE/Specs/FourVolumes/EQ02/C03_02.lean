import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Filter D13Unified FourVolumes.EQ02
open scoped Topology
namespace Specs.FourVolumes.EQ02
universe u v

def stateVariationType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E),
    ContinuousOn D F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (fun y => F.eval z.1.1 y z.2) (D z) z.1.2) →
    let Y := fun (t s : ℝ) (ξ : E) (p : P) => fderiv ℝ (timeMap F t s p) ξ
    ContinuousOn (fun z : ℝ × ((ℝ × E) × P) => Y z.1 z.2.1.1 z.2.1.2 z.2.2)
      (solutionDomain F) ∧
    ∀ (s : ℝ) (ξ : E) (p : P), ((s,ξ),p) ∈ F.domain →
      Y s s ξ p = ContinuousLinearMap.id ℝ E ∧
      ∀ t ∈ lifespan F s ξ p,
        HasFDerivAt (timeMap F t s p) (Y t s ξ p) ξ ∧
        HasDerivAt (fun r => Y r s ξ p)
          ((D ((t,F.solutionCurve s ξ p t),p)).comp (Y t s ξ p)) t

end Specs.FourVolumes.EQ02
