import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival
import Mathlib.Analysis.SpecialFunctions.Exp

open Set Filter D13Unified FourVolumes.EQ02
open scoped Topology
namespace Specs.FourVolumes.EQ02
universe u v

/-- Uniform state increment and first-order remainder on a compact time interval.
The last estimate uses the epsilon definition of uniform little-o. -/
def stateErrorType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P) (D : (ℝ × E) × P → E →L[ℝ] E),
    ContinuousOn D F.domain →
    (∀ z ∈ F.domain, HasFDerivAt (fun y => F.eval z.1.1 y z.2) (D z) z.1.2) →
    ∀ (s : ℝ) (ξ : E) (p : P), ((s,ξ),p) ∈ F.domain →
    ∀ a b : ℝ, a < b → s ∈ Icc a b → Icc a b ⊆ lifespan F s ξ p →
    let x := F.solutionCurve s ξ p
    let Δ := fun (h : E) (t : ℝ) => F.solutionCurve s (ξ + h) p t - x t
    ∃ (K : Set ((ℝ × E) × P)) (r L : ℝ), IsCompact K ∧ K ⊆ F.domain ∧
      0 < r ∧ 0 ≤ L ∧ (∀ z ∈ K, ‖D z‖ ≤ L) ∧ UniformContinuousOn D K ∧
      (∀ t ∈ Icc a b, Metric.closedBall ((t,x t),p) r ⊆ K) ∧
      (∀ᶠ q in 𝓝 ((s,ξ),p), q ∈ F.domain ∧ Icc a b ⊆ lifespan F q.1.1 q.1.2 q.2 ∧
        ∀ t ∈ Icc a b, ((t,F.solutionCurve q.1.1 q.1.2 q.2 t),q.2) ∈ K) ∧
      (∀ᶠ h in 𝓝 (0 : E), ∀ t ∈ Icc a b,
        ‖Δ h t‖ ≤ Real.exp (L * (b-a)) * ‖h‖) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝 (0 : E), ∀ t ∈ Icc a b,
        ‖deriv (Δ h) t - D ((t,x t),p) (Δ h t)‖ ≤ ε * ‖h‖

end Specs.FourVolumes.EQ02
