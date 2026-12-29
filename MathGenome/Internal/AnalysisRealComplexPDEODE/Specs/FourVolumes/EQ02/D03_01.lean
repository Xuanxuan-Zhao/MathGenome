import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Canonical
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Clock

open Set D13Unified Filter
open scoped Topology
namespace FourVolumes.EQ02.Process
universe u

def withClock : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E),
    TwoSidedLocalUniqueness F.domain F.eval → (s, ξ) ∈ F.domain →
    let I := (F.maximalInterval s ξ).carrier
    let x := F.solutionCurve s ξ
    let A := fun (_ : ℝ) (q : ℝ × E) => ((1 : ℝ), F.eval q.1 q.2)
    let D := univ ×ˢ F.domain
    let z := fun h => (s + h, x (s + h))
    MaximalClassicalSolution D A (Clock.elapsed s I) z ∧
    BasedAt (Clock.elapsed s I) z 0 (s, ξ) ∧
    (∀ J w, MaximalClassicalSolution D A J w → BasedAt J w 0 (s, ξ) →
      SameCurve (Clock.elapsed s I) z J w) ∧
    ∀ r ∈ I, (F.maximalInterval r (x r)).carrier = I ∧
      ∀ t ∈ I, F.solutionCurve r (x r) t = x t

def ordered : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E),
    (∀ I x J y, ClassicalSolution F.domain F.eval I x → ClassicalSolution F.domain F.eval J y →
      ∀ a ∈ I ∩ J, x a = y a → x =ᶠ[𝓝[(I ∩ J) ∩ Ici a] a] y) →
    ∀ (s : ℝ) (ξ : E), (s, ξ) ∈ F.domain →
    (∃ I x, MaximalClassicalSolution F.domain F.eval I x ∧ BasedAt I x s ξ) ∧
    ∀ I x, ClassicalIVP F.domain F.eval I x s ξ →
      ∀ r ∈ I, ∀ t ∈ I, s ≤ r → r ≤ t →
      ∀ J y, MaximalClassicalSolution F.domain F.eval J y → BasedAt J y r (x r) →
        t ∈ J ∧ y t = x t

end FourVolumes.EQ02.Process
